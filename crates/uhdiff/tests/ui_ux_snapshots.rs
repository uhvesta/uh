//! Hermetic native Rust UI/UX snapshot runner and test suite for `uhdiff`.
//!
//! Captures 1440x920 (2x DPR) PNG screenshots and verifies DOM assertions for all 16
//! screens and UX flows across `uhdiff queue`, `uhdiff review`, and `uhdiff explore`,
//! backed by `//tools/chrome:chrome_headless_shell` and `//crates/uhdiff:uhdiff`.

#![forbid(unsafe_code)]
#![expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::too_many_lines,
    reason = "Integration test and snapshot generator with explicit bounds checks"
)]

extern crate alloc;

use alloc::collections::BTreeMap;
use core::fmt::Write as _;
use core::time::Duration;
use std::env;
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{self, Child, Command, ExitCode, Stdio};
use std::thread;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};

/// Minimum valid PNG size in bytes to guard against blank or truncated captures.
const MIN_PNG_BYTES: usize = 10_000;
/// Standard 8-byte PNG file signature.
const PNG_MAGIC: &[u8; 8] = b"\x89PNG\r\n\x1a\n";
/// Ordered list of the 16 expected UI/UX snapshot filenames.
const EXPECTED_SHOTS: [&str; 16] = [
    "01_queue_home_2col.png",
    "02_queue_overview_tab.png",
    "03_diff_flow_reader_dark_split.png",
    "04_diff_flow_reader_light_unified.png",
    "05_diff_inline_peek_and_comment.png",
    "06_diff_ast_diff_mode.png",
    "07_diff_moved_symbol_provenance.png",
    "08_diff_structure_lens.png",
    "09_diff_files_lens.png",
    "10_diff_graph_canvas_drawer.png",
    "11_diff_command_palette.png",
    "12_diff_settings_modal.png",
    "13_explore_graph_canvas.png",
    "14_simple_files.png",
    "15_simple_symbols.png",
    "16_simple_file_graph.png",
];

/// String-erased result type used throughout the snapshot harness.
type DynResult<T> = Result<T, String>;

/// Guard that removes a temporary directory when dropped.
struct TempDirGuard {
    /// Absolute path to the managed temporary directory.
    path: PathBuf,
}

impl TempDirGuard {
    /// Create a unique temporary directory with the given prefix.
    fn create(prefix: &str) -> DynResult<Self> {
        let base = env::var_os("TEST_TMPDIR").map_or_else(env::temp_dir, PathBuf::from);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |dur| dur.as_nanos());
        let path = base.join(format!("{prefix}{}_{nanos}", process::id()));
        fs::create_dir_all(&path)
            .map_err(|err| format!("failed to create temp dir {}: {err}", path.display()))?;
        Ok(Self { path })
    }

    /// Return the path to the managed temporary directory.
    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _res = fs::remove_dir_all(&self.path);
    }
}

/// Guard that terminates a spawned server process when dropped.
struct ServerProcess {
    /// Spawned `uhdiff` child process.
    child: Child,
    /// Local HTTP URL reported by the server on stdout.
    url: String,
}

impl ServerProcess {
    /// Start a `uhdiff` HTTP server and wait for it to print its listening URL.
    fn start(uhdiff_bin: &Path, args: &[String], env_vars: &[(String, String)]) -> DynResult<Self> {
        let mut cmd = Command::new(uhdiff_bin);
        let _cmd = cmd
            .args(args)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .envs(
                env_vars
                    .iter()
                    .map(|(key, val)| (key.as_str(), val.as_str())),
            );

        let mut child = cmd
            .spawn()
            .map_err(|err| format!("failed to spawn {}: {err}", uhdiff_bin.display()))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "missing stdout pipe for uhdiff server".to_owned())?;
        let mut reader = BufReader::new(stdout);
        let deadline = Instant::now() + Duration::from_secs(15);

        let mut line = String::new();
        while Instant::now() < deadline {
            line.clear();
            let n = reader
                .read_line(&mut line)
                .map_err(|err| format!("failed reading uhdiff server stdout: {err}"))?;
            if n == 0 {
                if let Some(status) = child
                    .try_wait()
                    .map_err(|err| format!("failed polling uhdiff server: {err}"))?
                {
                    let mut stderr_text = String::new();
                    if let Some(mut stderr) = child.stderr.take() {
                        let _read = stderr.read_to_string(&mut stderr_text);
                    }
                    return Err(format!(
                        "uhdiff server exited early ({status}): {stderr_text}"
                    ));
                }
                thread::sleep(Duration::from_millis(20));
                continue;
            }
            if let Some(url) = extract_local_http_url(&line) {
                return Ok(Self { child, url });
            }
        }

        let _kill = child.kill();
        let _wait = child.wait();
        Err("timed out waiting for uhdiff server listening URL".to_owned())
    }

    /// Return the server's local HTTP URL.
    fn url(&self) -> &str {
        &self.url
    }
}

impl Drop for ServerProcess {
    fn drop(&mut self) {
        let _kill = self.child.kill();
        let _wait = self.child.wait();
    }
}

/// Extract the first `http://127.0.0.1:<port>` substring from a log line.
fn extract_local_http_url(line: &str) -> Option<String> {
    let prefix = "http://127.0.0.1:";
    let (_, after) = line.split_once(prefix)?;
    let port: String = after.chars().take_while(char::is_ascii_digit).collect();
    if port.is_empty() {
        return None;
    }
    Some(format!("{prefix}{port}"))
}

/// Minimal RFC 6455 WebSocket client over `std::net::TcpStream` (text frames).
struct WebSocketClient {
    /// Underlying TCP connection to Chrome `DevTools`.
    stream: TcpStream,
    /// Leftover bytes read past the HTTP upgrade header.
    extra: Vec<u8>,
    /// Current read cursor into `extra`.
    extra_pos: usize,
    /// PRNG state for RFC 6455 client masking keys.
    mask_state: u32,
}

impl WebSocketClient {
    /// Perform an RFC 6455 WebSocket handshake with the given endpoint.
    fn connect(host: &str, port: u16, path: &str) -> DynResult<Self> {
        let mut stream = TcpStream::connect((host, port))
            .map_err(|err| format!("WebSocket TCP connect to {host}:{port} failed: {err}"))?;
        let timeout = Some(Duration::from_secs(30));
        stream
            .set_read_timeout(timeout)
            .map_err(|err| format!("failed setting read timeout: {err}"))?;
        stream
            .set_write_timeout(timeout)
            .map_err(|err| format!("failed setting write timeout: {err}"))?;

        let req = format!(
            "GET {path} HTTP/1.1\r\n\
             Host: {host}:{port}\r\n\
             Upgrade: websocket\r\n\
             Connection: Upgrade\r\n\
             Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n\
             Sec-WebSocket-Version: 13\r\n\r\n"
        );
        stream
            .write_all(req.as_bytes())
            .map_err(|err| format!("WebSocket handshake write failed: {err}"))?;

        let mut buf = Vec::new();
        let mut chunk = [0_u8; 4096];
        let header_end = loop {
            if let Some(pos) = find_subslice(&buf, b"\r\n\r\n") {
                break pos + 4;
            }
            let n = stream
                .read(&mut chunk)
                .map_err(|err| format!("WebSocket handshake read failed: {err}"))?;
            if n == 0 {
                return Err("WebSocket handshake closed unexpectedly".to_owned());
            }
            buf.extend_from_slice(&chunk[..n]);
        };

        let headers = String::from_utf8_lossy(&buf[..header_end]);
        if !headers.contains(" 101 ") {
            return Err(format!(
                "Unexpected WebSocket handshake response: {headers}"
            ));
        }

        let extra = buf[header_end..].to_vec();
        Ok(Self {
            stream,
            extra,
            extra_pos: 0,
            mask_state: 0x1357_9BDF,
        })
    }

    /// Generate the next 4-byte RFC 6455 masking key.
    #[expect(
        clippy::little_endian_bytes,
        reason = "RFC 6455 client masking key only needs 4 pseudo-random bytes"
    )]
    const fn next_mask(&mut self) -> [u8; 4] {
        // Simple xorshift32 for client frame masking.
        let mut state = self.mask_state;
        state ^= state << 13_u32;
        state ^= state >> 17_u32;
        state ^= state << 5_u32;
        self.mask_state = state;
        state.to_le_bytes()
    }

    /// Read exactly `count` bytes, draining any buffered upgrade tail first.
    fn read_exact_buffered(&mut self, count: usize) -> DynResult<Vec<u8>> {
        let mut out = Vec::with_capacity(count);
        let avail = self.extra.len() - self.extra_pos;
        if avail > 0 {
            let take = avail.min(count);
            out.extend_from_slice(&self.extra[self.extra_pos..self.extra_pos + take]);
            self.extra_pos += take;
            if self.extra_pos == self.extra.len() {
                self.extra.clear();
                self.extra_pos = 0;
            }
        }
        if out.len() < count {
            let rem = count - out.len();
            let old_len = out.len();
            out.resize(count, 0);
            self.stream
                .read_exact(&mut out[old_len..old_len + rem])
                .map_err(|err| format!("WebSocket closed while reading frame: {err}"))?;
        }
        Ok(out)
    }

    /// Send a masked RFC 6455 frame with the given leading opcode byte.
    #[expect(
        clippy::big_endian_bytes,
        reason = "RFC 6455 WebSocket wire format encodes extended payload lengths in big-endian"
    )]
    fn send_frame(&mut self, first_byte: u8, payload: &[u8]) -> DynResult<()> {
        let mask = self.next_mask();
        let len = payload.len();
        let mut frame = Vec::with_capacity(14 + len);
        frame.push(first_byte);
        if let Ok(short_len) = u8::try_from(len)
            && short_len < 126
        {
            frame.push(0x80 | short_len);
        } else if let Ok(med_len) = u16::try_from(len) {
            frame.push(0x80 | 0x7E);
            frame.extend_from_slice(&med_len.to_be_bytes());
        } else {
            let long_len =
                u64::try_from(len).map_err(|err| format!("WebSocket frame too large: {err}"))?;
            frame.push(0x80 | 0x7F);
            frame.extend_from_slice(&long_len.to_be_bytes());
        }
        frame.extend_from_slice(&mask);
        for (idx, &byte) in payload.iter().enumerate() {
            frame.push(byte ^ mask[idx & 3]);
        }
        self.stream
            .write_all(&frame)
            .map_err(|err| format!("WebSocket write failed: {err}"))
    }

    /// Send a UTF-8 text WebSocket frame.
    fn send_text(&mut self, text: &str) -> DynResult<()> {
        self.send_frame(0x81, text.as_bytes())
    }

    /// Receive a complete (possibly fragmented) UTF-8 text WebSocket message.
    #[expect(
        clippy::big_endian_bytes,
        reason = "RFC 6455 WebSocket wire format encodes extended payload lengths in big-endian"
    )]
    fn recv_message(&mut self) -> DynResult<String> {
        let mut fragments = Vec::new();
        loop {
            let hdr = self.read_exact_buffered(2)?;
            let b1 = hdr[0];
            let b2 = hdr[1];
            let fin = (b1 & 0x80) != 0;
            let opcode = b1 & 0x0F;
            let masked = (b2 & 0x80) != 0;
            let len_code = b2 & 0x7F;
            let length: usize = match len_code {
                126 => {
                    let bytes = self.read_exact_buffered(2)?;
                    usize::from(u16::from_be_bytes([bytes[0], bytes[1]]))
                }
                127 => {
                    let bytes = self.read_exact_buffered(8)?;
                    let raw = u64::from_be_bytes([
                        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6],
                        bytes[7],
                    ]);
                    usize::try_from(raw)
                        .map_err(|err| format!("WebSocket frame too large ({raw}): {err}"))?
                }
                other => usize::from(other),
            };

            let mask_key = if masked {
                let bytes = self.read_exact_buffered(4)?;
                Some([bytes[0], bytes[1], bytes[2], bytes[3]])
            } else {
                None
            };
            let mut data = self.read_exact_buffered(length)?;
            if let Some(key) = mask_key {
                for (idx, byte) in data.iter_mut().enumerate() {
                    *byte ^= key[idx & 3];
                }
            }

            match opcode {
                0x8 => return Err("WebSocket received close frame".to_owned()),
                0x9 => {
                    let pong_len = data.len().min(125);
                    self.send_frame(0x8A, &data[..pong_len])?;
                }
                0xA => {}
                _ => {
                    fragments.extend_from_slice(&data);
                    if fin {
                        return String::from_utf8(fragments)
                            .map_err(|err| format!("WebSocket message invalid UTF-8: {err}"));
                    }
                }
            }
        }
    }
}

/// Return the byte index of the first occurrence of `needle` inside `haystack`.
fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack
        .windows(needle.len())
        .position(|window| window == needle)
}

/// Minimal HTTP/1.1 GET helper for querying Chrome `DevTools` `/json/list`.
fn http_get_json(host: &str, port: u16, path: &str) -> DynResult<Value> {
    let mut stream = TcpStream::connect((host, port))
        .map_err(|err| format!("HTTP GET connect to {host}:{port}{path} failed: {err}"))?;
    let timeout = Some(Duration::from_secs(10));
    stream
        .set_read_timeout(timeout)
        .map_err(|err| format!("failed setting HTTP read timeout: {err}"))?;
    let req = format!("GET {path} HTTP/1.1\r\nHost: {host}:{port}\r\nConnection: close\r\n\r\n");
    stream
        .write_all(req.as_bytes())
        .map_err(|err| format!("HTTP GET write failed: {err}"))?;

    let mut resp = Vec::new();
    let mut chunk = [0_u8; 4096];
    let header_end = loop {
        if let Some(pos) = find_subslice(&resp, b"\r\n\r\n") {
            break pos + 4;
        }
        let count = stream
            .read(&mut chunk)
            .map_err(|err| format!("HTTP GET header read failed: {err}"))?;
        if count == 0 {
            let preview = String::from_utf8_lossy(&resp);
            return Err(format!(
                "malformed HTTP response from Chrome DevTools ({} bytes): {preview:?}",
                resp.len()
            ));
        }
        resp.extend_from_slice(&chunk[..count]);
    };

    let headers_str = String::from_utf8_lossy(&resp[..header_end]);
    let content_length = headers_str.lines().find_map(|line| {
        let (name, val) = line.split_once(':')?;
        if name.trim().eq_ignore_ascii_case("content-length") {
            val.trim().parse::<usize>().ok()
        } else {
            None
        }
    });

    if let Some(expected_len) = content_length {
        let total_needed = header_end + expected_len;
        while resp.len() < total_needed {
            let count = stream
                .read(&mut chunk)
                .map_err(|err| format!("HTTP GET body read failed: {err}"))?;
            if count == 0 {
                break;
            }
            resp.extend_from_slice(&chunk[..count]);
        }
        let body_end = total_needed.min(resp.len());
        serde_json::from_slice(&resp[header_end..body_end])
            .map_err(|err| format!("invalid JSON from Chrome DevTools {path}: {err}"))
    } else {
        let _read = stream
            .read_to_end(&mut resp)
            .map_err(|err| format!("HTTP GET body EOF read failed: {err}"))?;
        serde_json::from_slice(&resp[header_end..])
            .map_err(|err| format!("invalid JSON from Chrome DevTools {path}: {err}"))
    }
}

/// Standard base64 decoder for `Page.captureScreenshot` PNG payloads.
fn decode_base64(input: &str) -> DynResult<Vec<u8>> {
    let mut out = Vec::with_capacity((input.len() >> 2_u32) * 3);
    let mut buf = [0_u8; 4];
    let mut count = 0_usize;
    let mut padding = 0_usize;

    for byte in input.bytes() {
        if byte.is_ascii_whitespace() {
            continue;
        }
        let val = match byte {
            b'A'..=b'Z' => byte - b'A',
            b'a'..=b'z' => byte - b'a' + 26,
            b'0'..=b'9' => byte - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            b'=' => {
                padding += 1;
                0
            }
            other => {
                return Err(format!("invalid base64 byte: {other}"));
            }
        };
        buf[count] = val;
        count += 1;
        if count == 4 {
            out.push((buf[0] << 2_u8) | (buf[1] >> 4_u8));
            if padding < 2 {
                out.push((buf[1] << 4_u8) | (buf[2] >> 2_u8));
            }
            if padding == 0 {
                out.push((buf[2] << 6_u8) | buf[3]);
            }
            count = 0;
            padding = 0;
        }
    }
    if count != 0 {
        return Err("truncated base64 input".to_owned());
    }
    Ok(out)
}

/// Parse `ws://host:port/path` into `(host, port, path)`.
fn parse_ws_url(ws_url: &str) -> DynResult<(String, u16, String)> {
    let rest = ws_url
        .strip_prefix("ws://")
        .ok_or_else(|| format!("unexpected WebSocket URL: {ws_url}"))?;
    let (host_port, rest_path) = rest
        .split_once('/')
        .ok_or_else(|| format!("missing path in WebSocket URL: {ws_url}"))?;
    let path = format!("/{rest_path}");
    let (host, port_str) = host_port
        .rsplit_once(':')
        .ok_or_else(|| format!("missing port in WebSocket URL: {ws_url}"))?;
    let port: u16 = port_str
        .parse()
        .map_err(|err| format!("invalid port in WebSocket URL {ws_url}: {err}"))?;
    Ok((host.to_owned(), port, path))
}

/// Manages one `chrome-headless-shell` instance and CDP evaluation helpers.
struct HeadlessBrowser {
    /// Spawned `chrome-headless-shell` child process.
    child: Child,
    /// Local TCP port for the Chrome `DevTools` Protocol HTTP/WS endpoint.
    debug_port: u16,
    /// Active WebSocket connection to the current page target.
    ws: Option<WebSocketClient>,
    /// Monotonically increasing CDP JSON-RPC message ID.
    msg_id: u64,
}

impl HeadlessBrowser {
    /// Launch `chrome-headless-shell` with an isolated user data directory.
    fn launch(chrome_bin: &Path, user_data_dir: &Path) -> DynResult<Self> {
        fs::create_dir_all(user_data_dir).map_err(|err| {
            format!(
                "failed creating chrome profile dir {}: {err}",
                user_data_dir.display()
            )
        })?;
        let mut cmd = Command::new(chrome_bin);
        let _cmd = cmd
            .args([
                "--no-sandbox",
                "--disable-gpu",
                "--no-first-run",
                "--no-default-browser-check",
                "--disable-background-networking",
                "--disable-sync",
                "--remote-debugging-port=0",
                &format!("--user-data-dir={}", user_data_dir.display()),
                "--window-size=1440,920",
                "about:blank",
            ])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());

        let mut child = cmd
            .spawn()
            .map_err(|err| format!("failed to launch {}: {err}", chrome_bin.display()))?;

        let port_file = user_data_dir.join("DevToolsActivePort");
        let deadline = Instant::now() + Duration::from_secs(15);
        let debug_port = loop {
            if let Ok(content) = fs::read_to_string(&port_file)
                && let Some(first_line) = content.lines().next().map(str::trim)
                && let Ok(port) = first_line.parse::<u16>()
            {
                break port;
            }
            if let Some(status) = child
                .try_wait()
                .map_err(|err| format!("failed polling chrome process: {err}"))?
            {
                let mut stderr_text = String::new();
                if let Some(mut stderr) = child.stderr.take() {
                    let _read = stderr.read_to_string(&mut stderr_text);
                }
                return Err(format!(
                    "chrome-headless-shell exited early ({status}): {stderr_text}"
                ));
            }
            if Instant::now() >= deadline {
                let _kill = child.kill();
                let _wait = child.wait();
                let mut stderr_text = String::new();
                if let Some(mut stderr) = child.stderr.take() {
                    let _read = stderr.read_to_string(&mut stderr_text);
                }
                return Err(format!(
                    "chrome-headless-shell failed to create DevToolsActivePort: {stderr_text}"
                ));
            }
            thread::sleep(Duration::from_millis(50));
        };

        Ok(Self {
            child,
            debug_port,
            ws: None,
            msg_id: 0,
        })
    }

    /// Attach CDP to the page target, configure 1440x920@2x viewport, and navigate to `url`.
    fn connect_page(&mut self, url: &str) -> DynResult<()> {
        self.ws = None;
        let targets = http_get_json("127.0.0.1", self.debug_port, "/json/list")?;
        let ws_url = targets
            .as_array()
            .and_then(|arr| {
                arr.iter().find_map(|entry| {
                    let is_page = entry.get("type").and_then(Value::as_str) == Some("page");
                    if is_page {
                        entry
                            .get("webSocketDebuggerUrl")
                            .and_then(Value::as_str)
                            .map(str::to_owned)
                    } else {
                        None
                    }
                })
            })
            .ok_or_else(|| format!("no page target found in {targets}"))?;

        let (host, port, path) = parse_ws_url(&ws_url)?;
        self.ws = Some(WebSocketClient::connect(&host, port, &path)?);

        let _p = self.call("Page.enable", &json!({}))?;
        let _r = self.call("Runtime.enable", &json!({}))?;
        let _m = self.call(
            "Emulation.setDeviceMetricsOverride",
            &json!({
                "width": 1_440_i32,
                "height": 920_i32,
                "deviceScaleFactor": 2_i32,
                "mobile": false,
            }),
        )?;
        let _e = self.call(
            "Emulation.setEmulatedMedia",
            &json!({
                "features": [{"name": "prefers-color-scheme", "value": "light"}],
            }),
        )?;
        let _n = self.call("Page.navigate", &json!({ "url": url }))?;
        self.wait_for("document.readyState === 'complete' && !!window.__UHDIFF_APP")?;
        Ok(())
    }

    /// Send a CDP command and wait for the matching JSON-RPC response.
    fn call(&mut self, method: &str, params: &Value) -> DynResult<Value> {
        let ws = self
            .ws
            .as_mut()
            .ok_or_else(|| "CDP WebSocket is not connected".to_owned())?;
        self.msg_id += 1;
        let req_id = self.msg_id;
        let payload = json!({
            "id": req_id,
            "method": method,
            "params": params,
        });
        ws.send_text(&payload.to_string())?;
        loop {
            let raw = ws.recv_message()?;
            let msg: Value = serde_json::from_str(&raw)
                .map_err(|err| format!("invalid CDP JSON response: {err}"))?;
            if msg.get("id").and_then(Value::as_u64) == Some(req_id) {
                if let Some(err_obj) = msg.get("error") {
                    return Err(format!("CDP {method} failed: {err_obj}"));
                }
                return Ok(msg.get("result").cloned().unwrap_or_else(|| json!({})));
            }
        }
    }

    /// Evaluate a JavaScript function body in the page context and return its JSON value.
    fn eval(&mut self, js: &str) -> DynResult<Value> {
        let res = self.call(
            "Runtime.evaluate",
            &json!({
                "expression": format!("(() => {{ {js} }})()"),
                "returnByValue": true,
                "awaitPromise": true,
            }),
        )?;
        if let Some(exc) = res.get("exceptionDetails") {
            return Err(format!("JS exception: {exc}"));
        }
        Ok(res
            .get("result")
            .and_then(|res_obj| res_obj.get("value"))
            .cloned()
            .unwrap_or(Value::Null))
    }

    /// Poll a JavaScript boolean expression until it returns `true` or times out.
    fn wait_for(&mut self, cond_js: &str) -> DynResult<()> {
        let deadline = Instant::now() + Duration::from_secs(15);
        let script = format!("return Boolean({cond_js});");
        while Instant::now() < deadline {
            if self.eval(&script)?.as_bool() == Some(true) {
                return Ok(());
            }
            thread::sleep(Duration::from_millis(50));
        }
        Err(format!("timed out waiting for condition: {cond_js}"))
    }

    /// Click the first DOM element matching `selector`.
    fn click(&mut self, selector: &str) -> DynResult<()> {
        let sel_json = serde_json::to_string(selector)
            .map_err(|err| format!("failed serializing selector {selector}: {err}"))?;
        let script = format!(
            "const el = document.querySelector({sel_json}); \
             if (!el) return false; \
             if (typeof el.click === 'function') el.click(); \
             else el.dispatchEvent(new MouseEvent('click', {{ bubbles: true }})); \
             return true;"
        );
        if self.eval(&script)?.as_bool() != Some(true) {
            return Err(format!("element not found for click: {selector}"));
        }
        Ok(())
    }

    /// Wait two animation frames plus a short settle delay for layout and transitions.
    fn settle(&mut self) -> DynResult<()> {
        let _raf = self.eval(
            "return new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)));",
        )?;
        thread::sleep(Duration::from_millis(150));
        Ok(())
    }

    /// Capture a PNG screenshot, validate its header and size, and write it to `dest_path`.
    fn screenshot(&mut self, dest_path: &Path) -> DynResult<usize> {
        self.settle()?;
        if let Some(parent) = dest_path.parent() {
            fs::create_dir_all(parent).map_err(|err| {
                format!("failed creating screenshot dir {}: {err}", parent.display())
            })?;
        }
        let res = self.call("Page.captureScreenshot", &json!({ "format": "png" }))?;
        let b64 = res
            .get("data")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("missing base64 data in screenshot result: {res}"))?;
        let data = decode_base64(b64)?;
        fs::write(dest_path, &data)
            .map_err(|err| format!("failed writing {}: {err}", dest_path.display()))?;
        let size = data.len();
        if size <= MIN_PNG_BYTES {
            return Err(format!(
                "screenshot {} is unexpectedly small ({size} bytes)",
                dest_path.display()
            ));
        }
        if data.len() < PNG_MAGIC.len() || &data[..8] != PNG_MAGIC {
            return Err(format!(
                "screenshot {} is not a valid PNG",
                dest_path.display()
            ));
        }
        Ok(size)
    }
}

impl Drop for HeadlessBrowser {
    fn drop(&mut self) {
        self.ws = None;
        let _kill = self.child.kill();
        let _wait = self.child.wait();
    }
}

/// Write a UTF-8 file relative to `repo_dir`, creating parent directories as needed.
fn write_repo_file(repo_dir: &Path, rel: &str, content: &str) -> DynResult<()> {
    let target = repo_dir.join(rel);
    if let Some(parent) = target.parent() {
        fs::create_dir_all(parent)
            .map_err(|err| format!("failed creating dir {}: {err}", parent.display()))?;
    }
    fs::write(&target, content).map_err(|err| format!("failed writing {}: {err}", target.display()))
}

/// Run a `git` command in `repo_dir` with deterministic synthetic author metadata.
fn run_git(repo_dir: &Path, args: &[&str]) -> DynResult<()> {
    let output = Command::new("git")
        .arg("-C")
        .arg(repo_dir)
        .args(args)
        .env("GIT_AUTHOR_NAME", "Acme Engineer")
        .env("GIT_AUTHOR_EMAIL", "eng@acme.example")
        .env("GIT_COMMITTER_NAME", "Acme Engineer")
        .env("GIT_COMMITTER_EMAIL", "eng@acme.example")
        .output()
        .map_err(|err| format!("failed running git {args:?}: {err}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("git {args:?} failed ({}): {stderr}", output.status));
    }
    Ok(())
}

/// Create a synthetic multi-language git repository (`acme-billing`) with 3 feature branches.
fn create_synthetic_repo(repo_dir: &Path) -> DynResult<()> {
    fs::create_dir_all(repo_dir)
        .map_err(|err| format!("failed creating repo dir {}: {err}", repo_dir.display()))?;

    run_git(repo_dir, &["init", "-b", "main"])?;
    write_repo_file(
        repo_dir,
        "go.mod",
        "module example.com/acme-billing\n\ngo 1.22\n",
    )?;

    let mut unchanged_pad = String::new();
    for idx in 1..36_u32 {
        let _fmt = writeln!(unchanged_pad, "// billing audit context line {idx:02}");
    }

    // --- Base commit on `main` ---
    write_repo_file(
        repo_dir,
        "src/engine.rs",
        &format!(
            "pub struct EngineConfig {{\n\
             \x20   pub timeout_ms: u64,\n\
             }}\n\
             \n\
             pub struct Engine {{\n\
             \x20   pub config: EngineConfig,\n\
             }}\n\
             \n\
             pub fn compute_fee(amount_cents: i32) -> i32 {{\n\
             \x20   let base = amount_cents + 1;\n\
             \x20   let tier1 = base * 2;\n\
             \x20   let tier2 = tier1 + 3;\n\
             \x20   let tier3 = tier2 + 4;\n\
             \x20   let tier4 = tier3 + 5;\n\
             \x20   let capped = if tier4 > 1000 {{ 1000 }} else {{ tier4 }};\n\
             \x20   capped\n\
             }}\n\
             \n\
             pub fn unchanged_bridge(amount_cents: i32) -> i32 {{\n\
             \x20   compute_fee(amount_cents)\n\
             }}\n\
             \n\
             pub fn route_invoice(amount_cents: i32) -> i32 {{\n\
             \x20   compute_fee(amount_cents + 1)\n\
             }}\n\
             \n\
             pub fn route_refund(amount_cents: i32) -> i32 {{\n\
             \x20   compute_fee(amount_cents + 2)\n\
             }}\n\
             \n\
             pub fn entry_pipeline(amount_cents: i32) -> i32 {{\n\
             \x20   route_invoice(amount_cents) + route_refund(amount_cents) + unchanged_bridge(amount_cents)\n\
             }}\n\
             \n\
             {unchanged_pad}\
             pub fn audit_counter() -> usize {{\n\
             \x20   1\n\
             }}\n"
        ),
    )?;

    write_repo_file(
        repo_dir,
        "pkg/ledger/legacy.go",
        "package ledger\n\
         \n\
         import \"fmt\"\n\
         \n\
         func FormatCurrency(cents int64) string {\n\
         \tnegative := cents < 0\n\
         \tabsCents := cents\n\
         \tif negative {\n\
         \t\tabsCents = -absCents\n\
         \t}\n\
         \tdollars := absCents / 100\n\
         \trem := absCents % 100\n\
         \tif negative {\n\
         \t\treturn fmt.Sprintf(\"-$%d.%02d\", dollars, rem)\n\
         \t}\n\
         \treturn fmt.Sprintf(\"$%d.%02d\", dollars, rem)\n\
         }\n\
         \n\
         func NormalizeTaxRate(bps int) int {\n\
         \tminRate := 0\n\
         \tmaxRate := 2500\n\
         \tif bps < minRate {\n\
         \t\treturn minRate\n\
         \t}\n\
         \tif bps > maxRate {\n\
         \t\treturn maxRate\n\
         \t}\n\
         \treturn bps\n\
         }\n\
         \n\
         func LegacyBanner() string {\n\
         \treturn \"acme-billing-v1\"\n\
         }\n",
    )?;

    write_repo_file(
        repo_dir,
        "pkg/ledger/store.go",
        "package ledger\n\
         \n\
         type LedgerStore interface {\n\
         \tLoad(accountID string) int\n\
         }\n\
         \n\
         type SqlLedgerStore struct{}\n\
         \n\
         func (SqlLedgerStore) Load(accountID string) int { return 100 }\n\
         \n\
         type CacheLedgerStore struct{}\n\
         \n\
         func (CacheLedgerStore) Load(accountID string) int { return 200 }\n\
         \n\
         func RunLedgerDispatch(s LedgerStore) int {\n\
         \treturn s.Load(\"acct-001\")\n\
         }\n",
    )?;

    write_repo_file(
        repo_dir,
        "py/packet_parser.py",
        "class PacketHeader:\n\
         \x20   def __init__(self, version: int, length: int):\n\
         \x20       self.version = version\n\
         \x20       self.length = length\n\
         \n\
         \n\
         class PacketParser:\n\
         \x20   def verify_checksum(self, payload: bytes) -> int:\n\
         \x20       return sum(payload) % 256\n\
         \n\
         \x20   def parse_frame(self, payload: bytes) -> int:\n\
         \x20       return self.verify_checksum(payload)\n",
    )?;

    write_repo_file(
        repo_dir,
        "java/OrderValidator.java",
        "package com.acme.billing;\n\
         \n\
         interface Validator {\n\
         \x20   boolean validateOrder(int amountCents);\n\
         }\n\
         \n\
         public class OrderValidator implements Validator {\n\
         \x20   public boolean checkAmount(int amountCents) {\n\
         \x20       return amountCents > 0;\n\
         \x20   }\n\
         \n\
         \x20   @Override\n\
         \x20   public boolean validateOrder(int amountCents) {\n\
         \x20       return checkAmount(amountCents);\n\
         \x20   }\n\
         }\n",
    )?;

    run_git(repo_dir, &["add", "."])?;
    run_git(
        repo_dir,
        &["commit", "-m", "chore: initial acme-billing baseline"],
    )?;

    // --- Branch 1: `feat/billing-pipeline` ---
    run_git(repo_dir, &["checkout", "-b", "feat/billing-pipeline"])?;

    write_repo_file(
        repo_dir,
        "src/engine.rs",
        &format!(
            "pub struct EngineConfig {{\n\
             \x20   pub timeout_ms: u64,\n\
             \x20   pub max_retries: u8,\n\
             \x20   pub enable_backoff: bool,\n\
             }}\n\
             \n\
             pub struct Engine {{\n\
             \x20   pub config: EngineConfig,\n\
             }}\n\
             \n\
             pub struct OrderService {{\n\
             \x20   pub engine: Engine,\n\
             \x20   pub region: String,\n\
             }}\n\
             \n\
             pub fn compute_fee(amount_cents: i32) -> i32 {{\n\
             \x20   let base = amount_cents + 15;\n\
             \x20   let tier1 = base * 2;\n\
             \x20   let tier2 = tier1 + 3;\n\
             \x20   let tier3 = tier2 + 4;\n\
             \x20   let tier4 = tier3 + 5;\n\
             \x20   let capped = if tier4 > 1000 {{ 950 }} else {{ tier4 }};\n\
             \x20   capped\n\
             }}\n\
             \n\
             pub fn unchanged_bridge(amount_cents: i32) -> i32 {{\n\
             \x20   compute_fee(amount_cents)\n\
             }}\n\
             \n\
             pub fn route_invoice(amount_cents: i32) -> i32 {{\n\
             \x20   compute_fee(amount_cents + 10)\n\
             }}\n\
             \n\
             pub fn route_refund(amount_cents: i32) -> i32 {{\n\
             \x20   compute_fee(amount_cents + 20)\n\
             }}\n\
             \n\
             pub fn entry_pipeline(amount_cents: i32) -> i32 {{\n\
             \x20   reconcile_ping(amount_cents)\n\
             \x20       + route_invoice(amount_cents)\n\
             \x20       + route_refund(amount_cents)\n\
             \x20       + unchanged_bridge(amount_cents)\n\
             }}\n\
             \n\
             pub fn reconcile_ping(steps: i32) -> i32 {{\n\
             \x20   if steps <= 0 {{ 0 }} else {{ reconcile_pong(steps - 1) }}\n\
             }}\n\
             \n\
             pub fn reconcile_pong(steps: i32) -> i32 {{\n\
             \x20   if steps <= 0 {{ 1 }} else {{ reconcile_ping(steps - 1) }}\n\
             }}\n\
             \n\
             {unchanged_pad}\
             pub fn audit_counter() -> usize {{\n\
             \x20   2\n\
             }}\n"
        ),
    )?;

    write_repo_file(
        repo_dir,
        "pkg/ledger/legacy.go",
        "package ledger\n\
         \n\
         func LegacyBanner() string {\n\
         \treturn \"acme-billing-v2\"\n\
         }\n",
    )?;

    write_repo_file(
        repo_dir,
        "pkg/ledger/format.go",
        "package ledger\n\
         \n\
         import \"fmt\"\n\
         \n\
         func FormatCurrency(cents int64) string {\n\
         \tnegative := cents < 0\n\
         \tabsCents := cents\n\
         \tif negative {\n\
         \t\tabsCents = -absCents\n\
         \t}\n\
         \tdollars := absCents / 100\n\
         \trem := absCents % 100\n\
         \tif negative {\n\
         \t\treturn fmt.Sprintf(\"-$%d.%02d\", dollars, rem)\n\
         \t}\n\
         \treturn fmt.Sprintf(\"$%d.%02d\", dollars, rem)\n\
         }\n\
         \n\
         func NormalizeTaxRate(bps int) int {\n\
         \tminRate := 50\n\
         \tmaxRate := 3000\n\
         \tif bps < minRate {\n\
         \t\treturn minRate\n\
         \t}\n\
         \tif bps > maxRate {\n\
         \t\treturn maxRate\n\
         \t}\n\
         \treturn bps\n\
         }\n",
    )?;

    write_repo_file(
        repo_dir,
        "tests/engine_test.rs",
        "#[test]\n\
         fn test_entry_pipeline() {\n\
         \x20   let total = crate::entry_pipeline(42);\n\
         \x20   assert!(total > 0);\n\
         }\n",
    )?;

    write_repo_file(
        repo_dir,
        "pkg/ledger/store.go",
        "package ledger\n\
         \n\
         type LedgerStore interface {\n\
         \tLoad(accountID string) int\n\
         }\n\
         \n\
         type SqlLedgerStore struct {\n\
         \tMaxConns int\n\
         }\n\
         \n\
         func (SqlLedgerStore) Load(accountID string) int { return 120 }\n\
         \n\
         type CacheLedgerStore struct {\n\
         \tCapacity int\n\
         }\n\
         \n\
         func (CacheLedgerStore) Load(accountID string) int { return 240 }\n\
         \n\
         func makeLedgerStore() LedgerStore { return nil }\n\
         \n\
         func RunLedgerDispatch(s LedgerStore) int {\n\
         \treturn makeLedgerStore().Load(\"acct-001\")\n\
         }\n",
    )?;

    write_repo_file(
        repo_dir,
        "pkg/ledger/store_test.go",
        "package ledger\n\
         \n\
         import \"testing\"\n\
         \n\
         func TestRunLedgerDispatch(t *testing.T) {\n\
         \t_ = RunLedgerDispatch(SqlLedgerStore{MaxConns: 4})\n\
         }\n",
    )?;

    write_repo_file(
        repo_dir,
        "py/packet_parser.py",
        "class PacketHeader:\n\
         \x20   def __init__(self, version: int, length: int, flags: int = 0):\n\
         \x20       self.version = version\n\
         \x20       self.length = length\n\
         \x20       self.flags = flags\n\
         \n\
         \n\
         class PacketParser:\n\
         \x20   def verify_checksum(self, payload: bytes) -> int:\n\
         \x20       return (sum(payload) + len(payload)) % 256\n\
         \n\
         \x20   def decode_payload(self, payload: bytes) -> int:\n\
         \x20       return self.verify_checksum(payload) * 2\n\
         \n\
         \x20   def parse_frame(self, payload: bytes) -> int:\n\
         \x20       return self.decode_payload(payload)\n",
    )?;

    write_repo_file(
        repo_dir,
        "java/OrderValidator.java",
        "package com.acme.billing;\n\
         \n\
         interface Validator {\n\
         \x20   boolean validateOrder(int amountCents);\n\
         }\n\
         \n\
         public class OrderValidator implements Validator {\n\
         \x20   public boolean checkAmount(int amountCents) {\n\
         \x20       return amountCents >= 100 && amountCents <= 500000;\n\
         \x20   }\n\
         \n\
         \x20   @Override\n\
         \x20   public boolean validateOrder(int amountCents) {\n\
         \x20       return checkAmount(amountCents);\n\
         \x20   }\n\
         }\n",
    )?;

    run_git(repo_dir, &["add", "."])?;
    run_git(
        repo_dir,
        &[
            "commit",
            "-m",
            "feat: billing pipeline retries, dynamic dispatch, and utility moves",
        ],
    )?;

    // --- Branch 2: `feat/packet-parser` ---
    run_git(repo_dir, &["checkout", "-b", "feat/packet-parser", "main"])?;
    write_repo_file(
        repo_dir,
        "py/packet_parser.py",
        "class PacketHeader:\n\
         \x20   def __init__(self, version: int, length: int, crc: int = 0):\n\
         \x20       self.version = version\n\
         \x20       self.length = length\n\
         \x20       self.crc = crc\n\
         \n\
         \n\
         class PacketParser:\n\
         \x20   def verify_checksum(self, payload: bytes) -> int:\n\
         \x20       return (sum(payload) ^ 0x5A) % 256\n\
         \n\
         \x20   def parse_frame(self, payload: bytes) -> int:\n\
         \x20       if not payload:\n\
         \x20           return 0\n\
         \x20       return self.verify_checksum(payload)\n",
    )?;
    run_git(repo_dir, &["add", "."])?;
    run_git(
        repo_dir,
        &[
            "commit",
            "-m",
            "feat: strengthen PacketParser frame checksum",
        ],
    )?;

    // --- Branch 3: `chore/order-cleanup` ---
    run_git(repo_dir, &["checkout", "-b", "chore/order-cleanup", "main"])?;
    write_repo_file(
        repo_dir,
        "java/OrderValidator.java",
        "package com.acme.billing;\n\
         \n\
         interface Validator {\n\
         \x20   boolean validateOrder(int amountCents);\n\
         }\n\
         \n\
         public class OrderValidator implements Validator {\n\
         \x20   public boolean checkAmount(int amountCents) {\n\
         \x20       return amountCents >= 50;\n\
         \x20   }\n\
         \n\
         \x20   @Override\n\
         \x20   public boolean validateOrder(int amountCents) {\n\
         \x20       return checkAmount(amountCents);\n\
         \x20   }\n\
         }\n",
    )?;
    run_git(repo_dir, &["add", "."])?;
    run_git(
        repo_dir,
        &["commit", "-m", "chore: tighten minimum order amount check"],
    )?;

    run_git(repo_dir, &["checkout", "feat/billing-pipeline"])?;
    Ok(())
}

/// Construct isolated `HOME`, `XDG_DATA_HOME`, and `XDG_CONFIG_HOME` environment overrides.
fn isolated_env(tmp_root: &Path) -> DynResult<Vec<(String, String)>> {
    let home_dir = tmp_root.join("home");
    let xdg_data = tmp_root.join("xdg_data");
    let xdg_config = tmp_root.join("xdg_config");
    for dir in [&home_dir, &xdg_data, &xdg_config] {
        fs::create_dir_all(dir)
            .map_err(|err| format!("failed creating isolated dir {}: {err}", dir.display()))?;
    }
    Ok(vec![
        ("HOME".to_owned(), home_dir.display().to_string()),
        ("XDG_DATA_HOME".to_owned(), xdg_data.display().to_string()),
        (
            "XDG_CONFIG_HOME".to_owned(),
            xdg_config.display().to_string(),
        ),
    ])
}

/// Run a one-shot `uhdiff` CLI command under the isolated environment.
fn run_uhdiff_cmd(
    uhdiff_bin: &Path,
    args: &[String],
    env_vars: &[(String, String)],
) -> DynResult<()> {
    let output = Command::new(uhdiff_bin)
        .args(args)
        .envs(
            env_vars
                .iter()
                .map(|(key, val)| (key.as_str(), val.as_str())),
        )
        .output()
        .map_err(|err| format!("failed running {} {args:?}: {err}", uhdiff_bin.display()))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "uhdiff {args:?} failed ({}): {stderr}",
            output.status
        ));
    }
    Ok(())
}

/// Seed the isolated queue file with three local diffs from the synthetic repository.
fn populate_isolated_queue(
    uhdiff_bin: &Path,
    repo_dir: &Path,
    queue_file: &Path,
    settings_file: &Path,
    env_vars: &[(String, String)],
) -> DynResult<()> {
    let billing_md = "## Summary\n\
        \n\
        Refactors the **Acme Billing** execution pipeline to support configurable retry backoff, dynamic `LedgerStore` dispatch, and cleaner utility module boundaries.\n\
        \n\
        ### Key Changes\n\
        - **Control Flow**: Added mutual reconciliation loop (`reconcile_ping` <-> `reconcile_pong`) and updated fee clamping in `compute_fee`.\n\
        - **Moved Symbols**: Relocated `FormatCurrency` (unchanged body) and `NormalizeTaxRate` (updated bounds) from `pkg/ledger/legacy.go` to `pkg/ledger/format.go`.\n\
        - **Types & Dispatch**: Added `OrderService`, extended `EngineConfig`, and routed `RunLedgerDispatch` through `LedgerStore`.\n\
        \n\
        ### Verification\n\
        - Unit tests added in `tests/engine_test.rs` and `pkg/ledger/store_test.go`.\n";

    let repo_s = repo_dir.display().to_string();
    let queue_s = queue_file.display().to_string();
    let settings_s = settings_file.display().to_string();

    run_uhdiff_cmd(
        uhdiff_bin,
        &[
            "queue".to_owned(),
            "add".to_owned(),
            repo_s.clone(),
            "--target".to_owned(),
            "main".to_owned(),
            "--head".to_owned(),
            "feat/billing-pipeline".to_owned(),
            "--title".to_owned(),
            "Billing pipeline retries, dynamic dispatch & utility moves".to_owned(),
            "--body".to_owned(),
            billing_md.to_owned(),
            "--queue-file".to_owned(),
            queue_s.clone(),
            "--settings-path".to_owned(),
            settings_s.clone(),
        ],
        env_vars,
    )?;

    run_uhdiff_cmd(
        uhdiff_bin,
        &[
            "queue".to_owned(),
            "add".to_owned(),
            repo_s.clone(),
            "--target".to_owned(),
            "main".to_owned(),
            "--head".to_owned(),
            "feat/packet-parser".to_owned(),
            "--title".to_owned(),
            "PacketParser frame checksum & header CRC validation".to_owned(),
            "--body".to_owned(),
            "Strengthens `PacketParser.verify_checksum` with XOR mixing and guards empty frames."
                .to_owned(),
            "--queue-file".to_owned(),
            queue_s.clone(),
            "--settings-path".to_owned(),
            settings_s.clone(),
        ],
        env_vars,
    )?;

    run_uhdiff_cmd(
        uhdiff_bin,
        &[
            "queue".to_owned(),
            "add".to_owned(),
            repo_s,
            "--target".to_owned(),
            "main".to_owned(),
            "--head".to_owned(),
            "chore/order-cleanup".to_owned(),
            "--title".to_owned(),
            "OrderValidator minimum threshold cleanup".to_owned(),
            "--ephemeral".to_owned(),
            "--queue-file".to_owned(),
            queue_s,
            "--settings-path".to_owned(),
            settings_s,
        ],
        env_vars,
    )?;

    Ok(())
}

/// Assert that `val[key]` is JSON boolean `true`.
fn require_bool(val: &Value, key: &str, ctx: &str) -> DynResult<()> {
    if val.get(key).and_then(Value::as_bool) != Some(true) {
        return Err(format!("{ctx}: expected {key} === true, got {val}"));
    }
    Ok(())
}

/// Assert that `val[key]` equals the expected string.
fn require_str_eq(val: &Value, key: &str, expected: &str, ctx: &str) -> DynResult<()> {
    let actual = val.get(key).and_then(Value::as_str);
    if actual != Some(expected) {
        return Err(format!("{ctx}: expected {key} == {expected:?}, got {val}"));
    }
    Ok(())
}

/// Assert that `val[key]` is an unsigned integer greater than or equal to `min`.
fn require_u64_ge(val: &Value, key: &str, min: u64, ctx: &str) -> DynResult<()> {
    let actual = val.get(key).and_then(Value::as_u64).unwrap_or(0);
    if actual < min {
        return Err(format!("{ctx}: expected {key} >= {min}, got {val}"));
    }
    Ok(())
}

/// Record a captured screenshot's byte size and assertion snapshot in `results`.
fn record_shot(
    results: &mut BTreeMap<String, Value>,
    name: &str,
    bytes: usize,
    assertions: Value,
) -> DynResult<()> {
    let mut entry = serde_json::Map::new();
    let _b = entry.insert("bytes".to_owned(), Value::from(bytes));
    let _a = entry.insert("assertions".to_owned(), assertions);
    let prev = results.insert(name.to_owned(), Value::Object(entry));
    if prev.is_some() {
        return Err(format!("duplicate screenshot recorded: {name}"));
    }
    Ok(())
}

/// Execute Queue Home and Overview tab flows (screenshots 01 and 02).
fn run_queue_flows(
    browser: &mut HeadlessBrowser,
    queue_url: &str,
    screenshots_dir: &Path,
    results: &mut BTreeMap<String, Value>,
) -> DynResult<()> {
    browser.connect_page(queue_url)?;

    browser.wait_for(
        "!document.getElementById('home-stage').classList.contains('is-hidden') \
         && document.querySelectorAll('#home-stage .queue-row').length >= 3",
    )?;

    // 2. Open Overview tab on `feat/billing-pipeline` item
    let opened_billing = browser.eval(
        "const rows = Array.from(document.querySelectorAll('#home-stage .queue-row'));\n\
         const row = rows.find(r => r.textContent.includes('Billing pipeline'));\n\
         const btn = row ? row.querySelector('[data-open-mode=\"overview\"]') : null;\n\
         if (!btn) return false;\n\
         btn.click();\n\
         return true;",
    )?;
    if opened_billing.as_bool() != Some(true) {
        return Err("could not find Overview button for Billing pipeline queue row".to_owned());
    }
    browser.wait_for(
        "!document.getElementById('overview-stage').classList.contains('is-hidden') \
         && document.getElementById('overview-stage').textContent.includes('Acme Billing')",
    )?;
    let overview_snap = browser.eval(
        "const ov = document.getElementById('overview-stage');\n\
         const hasMarkdownHeading = ov.querySelectorAll('h1, h2, h3').length >= 2;\n\
         const hasBullets = ov.querySelectorAll('li').length >= 3;\n\
         const hasReviewCta = Array.from(ov.querySelectorAll('button')).some(b => /Review/i.test(b.textContent));\n\
         const modeBtnActive = document.getElementById('mode-overview')?.classList.contains('is-active') || false;\n\
         return {\n\
           visible: !ov.classList.contains('is-hidden'),\n\
           hasMarkdownHeading,\n\
           hasBullets,\n\
           hasReviewCta,\n\
           modeBtnActive,\n\
           textLen: ov.textContent.trim().length,\n\
         };",
    )?;
    require_bool(&overview_snap, "visible", "02_queue_overview_tab")?;
    require_bool(
        &overview_snap,
        "hasMarkdownHeading",
        "02_queue_overview_tab",
    )?;
    require_bool(&overview_snap, "hasBullets", "02_queue_overview_tab")?;
    require_bool(&overview_snap, "hasReviewCta", "02_queue_overview_tab")?;
    let size_02 = browser.screenshot(&screenshots_dir.join("02_queue_overview_tab.png"))?;
    record_shot(results, "02_queue_overview_tab.png", size_02, overview_snap)?;

    // 1. Return to Queue Home (2-column layout with populated diff stats & moved-symbol pill)
    browser.click("#home-btn")?;
    browser.wait_for(
        "!document.getElementById('home-stage').classList.contains('is-hidden') \
         && document.querySelectorAll('#home-stage .queue-row').length >= 3",
    )?;
    let home_snap = browser.eval(
        "const stage = document.getElementById('home-stage');\n\
         const cols = Array.from(stage.querySelectorAll('.home-col-title, h2, h3')).map(e => e.textContent.trim());\n\
         const rows = stage.querySelectorAll('.queue-row').length;\n\
         const movedPills = Array.from(stage.querySelectorAll('.queue-stat-moved')).map(e => e.textContent.trim());\n\
         const ephPills = stage.querySelectorAll('.ephemeral-pill').length;\n\
         return {\n\
           visible: !stage.classList.contains('is-hidden'),\n\
           cols,\n\
           rows,\n\
           movedPills,\n\
           ephPills,\n\
         };",
    )?;
    require_bool(&home_snap, "visible", "01_queue_home_2col")?;
    if home_snap.get("rows").and_then(Value::as_u64) != Some(3) {
        return Err(format!("expected 3 local queue rows, got {home_snap}"));
    }
    let cols = home_snap
        .get("cols")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("missing cols array in {home_snap}"))?;
    let has_prs = cols
        .iter()
        .filter_map(Value::as_str)
        .any(|col| col.contains("Pull Requests"));
    let has_local = cols
        .iter()
        .filter_map(Value::as_str)
        .any(|col| col.contains("Local Diffs"));
    if !has_prs {
        return Err(format!("expected Pull Requests column, got {home_snap}"));
    }
    if !has_local {
        return Err(format!("expected Local Diffs column, got {home_snap}"));
    }
    let moved_pills_len = home_snap
        .get("movedPills")
        .and_then(Value::as_array)
        .map_or(0, Vec::len);
    if moved_pills_len < 1 {
        return Err(format!(
            "expected moved-symbol pill on Queue Home, got {home_snap}"
        ));
    }
    require_u64_ge(&home_snap, "ephPills", 1, "01_queue_home_2col")?;
    let size_01 = browser.screenshot(&screenshots_dir.join("01_queue_home_2col.png"))?;
    record_shot(results, "01_queue_home_2col.png", size_01, home_snap)?;
    Ok(())
}

/// Execute Review UI flows across all lenses, modes, and modals (screenshots 03 through 12).
fn run_review_flows(
    browser: &mut HeadlessBrowser,
    review_url: &str,
    screenshots_dir: &Path,
    results: &mut BTreeMap<String, Value>,
) -> DynResult<()> {
    browser.connect_page(review_url)?;
    browser.wait_for("document.querySelectorAll('#rail-list .rail-row').length > 0")?;

    // Ensure caller/callee breadcrumb bar (`#place-strip`) is enabled via Settings
    if browser
        .eval("return !window.__UHDIFF_APP.state.showPlaceStrip;")?
        .as_bool()
        == Some(true)
    {
        browser.click("#settings-btn")?;
        browser.wait_for("!!document.getElementById('set-show-place-strip')")?;
        browser.click("#set-show-place-strip")?;
        browser.click("#settings-close-btn")?;
    }

    // Select `src/engine.rs::entry_pipeline` for rich call-flow + jump links
    browser.click("[data-select-node=\"src/engine.rs::entry_pipeline\"]")?;
    browser.wait_for("document.querySelectorAll('#diff-viewport .jump-link').length > 0")?;

    // 3. Control Flow Reader in Dark Mode + Split View
    let cur_theme = browser.eval("return document.documentElement.getAttribute('data-theme');")?;
    if cur_theme.as_str() != Some("dark") {
        browser.click("#theme-toggle-btn")?;
    }
    browser.wait_for("document.documentElement.getAttribute('data-theme') === 'dark'")?;
    browser.click("[data-diff-mode=\"split\"]")?;
    browser.wait_for("document.querySelectorAll('#diff-viewport .split-row').length > 0")?;
    let dark_split_snap = browser.eval(
        "return {\n\
           theme: document.documentElement.getAttribute('data-theme'),\n\
           lens: window.__UHDIFF_APP.state.lens,\n\
           splitRows: document.querySelectorAll('#diff-viewport .split-row').length,\n\
           jumpLinks: document.querySelectorAll('#diff-viewport .jump-link').length,\n\
           placeStripVisible: !document.getElementById('place-strip').classList.contains('is-hidden'),\n\
           placeChips: document.querySelectorAll('#place-strip .place-chip').length,\n\
           railRows: document.querySelectorAll('#rail-list .rail-row').length,\n\
         };",
    )?;
    require_str_eq(
        &dark_split_snap,
        "theme",
        "dark",
        "03_diff_flow_reader_dark_split",
    )?;
    require_str_eq(
        &dark_split_snap,
        "lens",
        "flow",
        "03_diff_flow_reader_dark_split",
    )?;
    require_u64_ge(
        &dark_split_snap,
        "splitRows",
        1,
        "03_diff_flow_reader_dark_split",
    )?;
    require_u64_ge(
        &dark_split_snap,
        "jumpLinks",
        1,
        "03_diff_flow_reader_dark_split",
    )?;
    require_bool(
        &dark_split_snap,
        "placeStripVisible",
        "03_diff_flow_reader_dark_split",
    )?;
    require_u64_ge(
        &dark_split_snap,
        "placeChips",
        1,
        "03_diff_flow_reader_dark_split",
    )?;
    let size_03 =
        browser.screenshot(&screenshots_dir.join("03_diff_flow_reader_dark_split.png"))?;
    record_shot(
        results,
        "03_diff_flow_reader_dark_split.png",
        size_03,
        dark_split_snap,
    )?;

    // 4. Control Flow Reader in Light Mode + Unified View
    browser.click("#theme-toggle-btn")?;
    browser.wait_for("document.documentElement.getAttribute('data-theme') === 'light'")?;
    browser.click("[data-diff-mode=\"unified\"]")?;
    browser.wait_for("document.querySelectorAll('#diff-viewport .diff-line').length > 0")?;
    let light_unified_snap = browser.eval(
        "return {\n\
           theme: document.documentElement.getAttribute('data-theme'),\n\
           lens: window.__UHDIFF_APP.state.lens,\n\
           diffLines: document.querySelectorAll('#diff-viewport .diff-line').length,\n\
           jumpLinks: document.querySelectorAll('#diff-viewport .jump-link').length,\n\
         };",
    )?;
    require_str_eq(
        &light_unified_snap,
        "theme",
        "light",
        "04_diff_flow_reader_light_unified",
    )?;
    require_u64_ge(
        &light_unified_snap,
        "diffLines",
        1,
        "04_diff_flow_reader_light_unified",
    )?;
    require_u64_ge(
        &light_unified_snap,
        "jumpLinks",
        1,
        "04_diff_flow_reader_light_unified",
    )?;
    let size_04 =
        browser.screenshot(&screenshots_dir.join("04_diff_flow_reader_light_unified.png"))?;
    record_shot(
        results,
        "04_diff_flow_reader_light_unified.png",
        size_04,
        light_unified_snap,
    )?;

    // 5. Inline Peek Card + Draft Comment
    browser.click("#diff-viewport .line-comment-btn")?;
    browser.wait_for("!!document.getElementById('inline-comment-textarea')")?;
    let _submit = browser.eval(
        "const ta = document.getElementById('inline-comment-textarea');\n\
         ta.value = 'Verify reconcile_ping termination bound when amount_cents is large.';\n\
         ta.dispatchEvent(new Event('input', { bubbles: true }));\n\
         document.getElementById('inline-comment-form').dispatchEvent(\n\
           new Event('submit', { bubbles: true, cancelable: true })\n\
         );",
    )?;
    browser.wait_for("document.querySelectorAll('.inline-comment-card').length >= 1")?;

    browser.click("#diff-viewport .jump-link")?;
    let _pop = browser.eval(
        "const pop = document.getElementById('link-popover');\n\
         if (pop && !pop.classList.contains('is-hidden')) {\n\
           const first = pop.querySelector('[data-popover-peek]');\n\
           if (first) first.click();\n\
         }",
    )?;
    browser.wait_for("!!document.querySelector('.inline-peek-card')")?;

    if browser
        .eval("return !!document.querySelector('.inline-peek-card .line-comment-btn');")?
        .as_bool()
        == Some(true)
    {
        browser.click(".inline-peek-card .line-comment-btn")?;
        browser.wait_for("!!document.getElementById('inline-comment-textarea')")?;
        let _draft = browser.eval(
            "const ta = document.getElementById('inline-comment-textarea');\n\
             ta.value = 'Should we guard against negative steps here as well?';\n\
             ta.dispatchEvent(new Event('input', { bubbles: true }));",
        )?;
    }

    let peek_comment_snap = browser.eval(
        "const card = document.querySelector('.inline-peek-card');\n\
         return {\n\
           peekOpen: !!card,\n\
           peekTitle: card ? card.querySelector('.inline-peek-title')?.textContent.replace(/\\s+/g, ' ').trim() : '',\n\
           peekLines: card ? card.querySelectorAll('.diff-line').length : 0,\n\
           savedComments: document.querySelectorAll('.inline-comment-card').length,\n\
           composerOpen: !!document.getElementById('inline-comment-form'),\n\
           commentsBtnText: document.getElementById('comments-btn')?.textContent.trim() || '',\n\
         };",
    )?;
    require_bool(
        &peek_comment_snap,
        "peekOpen",
        "05_diff_inline_peek_and_comment",
    )?;
    require_u64_ge(
        &peek_comment_snap,
        "peekLines",
        1,
        "05_diff_inline_peek_and_comment",
    )?;
    require_u64_ge(
        &peek_comment_snap,
        "savedComments",
        1,
        "05_diff_inline_peek_and_comment",
    )?;
    let comments_text = peek_comment_snap
        .get("commentsBtnText")
        .and_then(Value::as_str)
        .unwrap_or("");
    if !comments_text.contains("Comments (1)") {
        return Err(format!(
            "expected Comments (1) in commentsBtnText, got {peek_comment_snap}"
        ));
    }
    let size_05 =
        browser.screenshot(&screenshots_dir.join("05_diff_inline_peek_and_comment.png"))?;
    record_shot(
        results,
        "05_diff_inline_peek_and_comment.png",
        size_05,
        peek_comment_snap,
    )?;

    if browser
        .eval("return !!document.getElementById('inline-comment-cancel');")?
        .as_bool()
        == Some(true)
    {
        browser.click("#inline-comment-cancel")?;
    }

    // 6. AST Diff Mode
    browser.click("[data-select-node=\"src/engine.rs::compute_fee\"]")?;
    browser.wait_for("!!document.getElementById('toggle-ast-diff-btn')")?;
    browser.click("#toggle-ast-diff-btn")?;
    browser.wait_for(
        "document.getElementById('toggle-ast-diff-btn')?.getAttribute('aria-pressed') === 'true' \
         && document.querySelectorAll('#diff-viewport .ast-tok-ctx').length > 0",
    )?;
    let ast_snap = browser.eval(
        "const btn = document.getElementById('toggle-ast-diff-btn');\n\
         return {\n\
           astActive: btn ? btn.getAttribute('aria-pressed') === 'true' : false,\n\
           astCtxSpans: document.querySelectorAll('#diff-viewport .ast-tok-ctx').length,\n\
           diffLines: document.querySelectorAll('#diff-viewport .diff-line').length,\n\
         };",
    )?;
    require_bool(&ast_snap, "astActive", "06_diff_ast_diff_mode")?;
    require_u64_ge(&ast_snap, "astCtxSpans", 1, "06_diff_ast_diff_mode")?;
    let size_06 = browser.screenshot(&screenshots_dir.join("06_diff_ast_diff_mode.png"))?;
    record_shot(results, "06_diff_ast_diff_mode.png", size_06, ast_snap)?;
    browser.click("#toggle-ast-diff-btn")?;

    // 7. Moved Symbol Provenance Header (Split View)
    let _expand = browser.eval(
        "const movedToggle = document.querySelector('[data-toggle-section=\"moved\"]');\n\
         if (movedToggle && movedToggle.getAttribute('aria-expanded') === 'false') {\n\
           movedToggle.click();\n\
         }",
    )?;
    browser.wait_for(
        "!!document.querySelector('[data-select-node=\"pkg/ledger/format.go::ledger.FormatCurrency\"]')",
    )?;
    browser.click("[data-select-node=\"pkg/ledger/format.go::ledger.FormatCurrency\"]")?;
    browser.click("[data-diff-mode=\"split\"]")?;
    browser.wait_for("!!document.querySelector('#diff-viewport .split-move-header')")?;
    let move_snap = browser.eval(
        "const hdr = document.querySelector('#diff-viewport .split-move-header');\n\
         const text = hdr ? hdr.textContent.replace(/\\s+/g, ' ').trim() : '';\n\
         return {\n\
           hasHeader: !!hdr,\n\
           text,\n\
           hasBase: text.includes('Base'),\n\
           hasOldFile: text.includes('pkg/ledger/legacy.go'),\n\
           hasHead: text.includes('Head'),\n\
           hasNewFile: text.includes('pkg/ledger/format.go'),\n\
           hasMovedFile: text.includes('Moved file'),\n\
           hasUnchangedBody: text.includes('Unchanged body'),\n\
         };",
    )?;
    for key in [
        "hasHeader",
        "hasBase",
        "hasOldFile",
        "hasHead",
        "hasNewFile",
        "hasMovedFile",
        "hasUnchangedBody",
    ] {
        require_bool(&move_snap, key, "07_diff_moved_symbol_provenance")?;
    }
    let size_07 =
        browser.screenshot(&screenshots_dir.join("07_diff_moved_symbol_provenance.png"))?;
    record_shot(
        results,
        "07_diff_moved_symbol_provenance.png",
        size_07,
        move_snap,
    )?;

    browser.click("[data-diff-mode=\"unified\"]")?;

    // 8. Structure (Types) Lens
    browser.click("#tab-structure")?;
    browser.wait_for(
        "document.getElementById('tab-structure').classList.contains('is-active') \
         && document.querySelectorAll('#rail-list .rail-row').length > 0",
    )?;
    let _sel_struct = browser.eval(
        "const preferred = document.querySelector('[data-select-node*=\"EngineConfig\"]')\n\
           || document.querySelector('[data-select-node*=\"OrderService\"]')\n\
           || document.querySelector('#rail-list .rail-row');\n\
         if (preferred) preferred.click();",
    )?;
    browser.wait_for("document.querySelectorAll('#diff-viewport .diff-line').length > 0")?;
    let struct_snap = browser.eval(
        "return {\n\
           lens: window.__UHDIFF_APP.state.lens,\n\
           railRows: document.querySelectorAll('#rail-list .rail-row').length,\n\
           selected: window.__UHDIFF_APP.state.selectedNodeId.structure,\n\
           diffLines: document.querySelectorAll('#diff-viewport .diff-line').length,\n\
         };",
    )?;
    require_str_eq(&struct_snap, "lens", "structure", "08_diff_structure_lens")?;
    require_u64_ge(&struct_snap, "railRows", 3, "08_diff_structure_lens")?;
    require_u64_ge(&struct_snap, "diffLines", 1, "08_diff_structure_lens")?;
    let size_08 = browser.screenshot(&screenshots_dir.join("08_diff_structure_lens.png"))?;
    record_shot(results, "08_diff_structure_lens.png", size_08, struct_snap)?;

    // 9. Files Lens
    browser.click("#tab-files")?;
    browser.wait_for("document.querySelectorAll('[data-select-file]').length >= 5")?;
    browser.click("[data-toggle-file-expand=\"src/engine.rs\"]")?;
    browser.wait_for(
        "document.querySelectorAll('.file-inline-symbols [data-select-file-symbol]').length >= 3",
    )?;
    browser.click("[data-select-file-symbol=\"src/engine.rs|src/engine.rs::compute_fee\"]")?;
    let files_snap = browser.eval(
        "return {\n\
           lens: window.__UHDIFF_APP.state.lens,\n\
           filesCount: document.querySelectorAll('[data-select-file]').length,\n\
           inlineSymbols: document.querySelectorAll('.file-inline-symbols [data-select-file-symbol]').length,\n\
           highlightedLines: document.querySelectorAll('#diff-viewport .diff-line.is-symbol-highlight').length,\n\
         };",
    )?;
    require_str_eq(&files_snap, "lens", "files", "09_diff_files_lens")?;
    require_u64_ge(&files_snap, "filesCount", 5, "09_diff_files_lens")?;
    require_u64_ge(&files_snap, "inlineSymbols", 3, "09_diff_files_lens")?;
    require_u64_ge(&files_snap, "highlightedLines", 5, "09_diff_files_lens")?;
    let size_09 = browser.screenshot(&screenshots_dir.join("09_diff_files_lens.png"))?;
    record_shot(results, "09_diff_files_lens.png", size_09, files_snap)?;

    // 10. Interactive Graph Canvas + Side Drawer
    browser.click("#tab-flow")?;
    browser.click("#mode-graph")?;
    browser.wait_for(
        "!document.getElementById('graph-stage').classList.contains('is-hidden') \
         && document.querySelectorAll('#graph-svg [data-canvas-node]').length >= 6",
    )?;
    browser.click("#graph-svg [data-canvas-node=\"src/engine.rs::compute_fee\"]")?;
    browser.wait_for(
        "!document.getElementById('graph-inspector-drawer').classList.contains('is-hidden')",
    )?;
    browser.click("#graph-fit-btn")?;
    let graph_snap = browser.eval(
        "const drawer = document.getElementById('graph-inspector-drawer');\n\
         return {\n\
           nodes: document.querySelectorAll('#graph-svg [data-canvas-node]').length,\n\
           edges: document.querySelectorAll('#graph-svg .graph-edge').length,\n\
           drawerOpen: !drawer.classList.contains('is-hidden'),\n\
           drawerTitle: drawer.querySelector('.drawer-title')?.textContent.trim() || '',\n\
           drawerDiffLines: drawer.querySelectorAll('.diff-line').length,\n\
         };",
    )?;
    require_u64_ge(&graph_snap, "nodes", 6, "10_diff_graph_canvas_drawer")?;
    require_u64_ge(&graph_snap, "edges", 4, "10_diff_graph_canvas_drawer")?;
    require_bool(&graph_snap, "drawerOpen", "10_diff_graph_canvas_drawer")?;
    let drawer_title = graph_snap
        .get("drawerTitle")
        .and_then(Value::as_str)
        .unwrap_or("");
    if !drawer_title.contains("compute_fee") {
        return Err(format!(
            "expected compute_fee in drawerTitle, got {graph_snap}"
        ));
    }
    require_u64_ge(
        &graph_snap,
        "drawerDiffLines",
        4,
        "10_diff_graph_canvas_drawer",
    )?;
    let size_10 = browser.screenshot(&screenshots_dir.join("10_diff_graph_canvas_drawer.png"))?;
    record_shot(
        results,
        "10_diff_graph_canvas_drawer.png",
        size_10,
        graph_snap,
    )?;

    browser.click("#mode-reader")?;
    browser.wait_for("document.getElementById('graph-stage').classList.contains('is-hidden')")?;

    // 11. Quick Jump Command Palette (Cmd+K)
    browser.click("#cmdk-btn")?;
    browser
        .wait_for("!document.getElementById('cmdk-backdrop').classList.contains('is-hidden')")?;
    let _type_q = browser.eval(
        "const inp = document.getElementById('cmdk-input');\n\
         inp.value = 'Ledger';\n\
         inp.dispatchEvent(new Event('input', { bubbles: true }));",
    )?;
    browser.wait_for("document.querySelectorAll('#cmdk-results .cmdk-item').length >= 2")?;
    let cmdk_snap = browser.eval(
        "return {\n\
           open: !document.getElementById('cmdk-backdrop').classList.contains('is-hidden'),\n\
           query: document.getElementById('cmdk-input').value,\n\
           resultCount: document.querySelectorAll('#cmdk-results .cmdk-item').length,\n\
         };",
    )?;
    require_bool(&cmdk_snap, "open", "11_diff_command_palette")?;
    require_u64_ge(&cmdk_snap, "resultCount", 2, "11_diff_command_palette")?;
    let size_11 = browser.screenshot(&screenshots_dir.join("11_diff_command_palette.png"))?;
    record_shot(results, "11_diff_command_palette.png", size_11, cmdk_snap)?;
    let _esc = browser.eval(
        "document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Escape', bubbles: true }));",
    )?;
    browser.wait_for("document.getElementById('cmdk-backdrop').classList.contains('is-hidden')")?;

    // 12. Settings Modal
    browser.click("#settings-btn")?;
    browser.wait_for(
        "!document.getElementById('settings-backdrop').classList.contains('is-hidden') \
         && document.getElementById('settings-body').textContent.trim().length > 0",
    )?;
    let settings_snap = browser.eval(
        "const body = document.getElementById('settings-body');\n\
         return {\n\
           open: !document.getElementById('settings-backdrop').classList.contains('is-hidden'),\n\
           title: document.getElementById('settings-title')?.textContent.trim() || '',\n\
           bodyLen: body ? body.textContent.trim().length : 0,\n\
         };",
    )?;
    require_bool(&settings_snap, "open", "12_diff_settings_modal")?;
    require_u64_ge(&settings_snap, "bodyLen", 21, "12_diff_settings_modal")?;
    let size_12 = browser.screenshot(&screenshots_dir.join("12_diff_settings_modal.png"))?;
    record_shot(
        results,
        "12_diff_settings_modal.png",
        size_12,
        settings_snap,
    )?;
    browser.click("#settings-close-btn")?;

    Ok(())
}

/// Execute the simple review screen flows: the Files picker, the Symbols picker and one
/// file's graph (screenshots 14 through 16).
fn run_simple_flows(
    browser: &mut HeadlessBrowser,
    review_url: &str,
    screenshots_dir: &Path,
    results: &mut BTreeMap<String, Value>,
) -> DynResult<()> {
    browser.connect_page(review_url)?;
    browser.wait_for("document.querySelectorAll('#sr-main .sr-file').length > 0")?;
    if browser
        .eval("return document.documentElement.getAttribute('data-theme');")?
        .as_str()
        != Some("dark")
    {
        browser.click("[data-sr-theme]")?;
    }
    browser.wait_for("document.documentElement.getAttribute('data-theme') === 'dark'")?;

    // 14. Files picker beside the stacked diff
    let files_snap = browser.eval(
        "const bar = document.getElementById('sr-bar');\n\
         return {\n\
           mode: window.__UHDIFF_APP.state.displayMode,\n\
           oldTopBarHidden: getComputedStyle(document.getElementById('top-bar')).display === 'none',\n\
           tab: document.querySelector('.sr-tab.is-active')?.dataset.srTab || '',\n\
           fileRows: document.querySelectorAll('#sr-list button[data-sr-pick-file]').length,\n\
           fileCards: document.querySelectorAll('#sr-main .sr-file').length,\n\
           diffLines: document.querySelectorAll('#sr-main .diff-line').length,\n\
           namesBothRefs: bar.textContent.includes('main') && bar.textContent.includes('feat/billing-pipeline'),\n\
         };",
    )?;
    require_str_eq(&files_snap, "mode", "simple", "14_simple_files")?;
    require_bool(&files_snap, "oldTopBarHidden", "14_simple_files")?;
    require_str_eq(&files_snap, "tab", "files", "14_simple_files")?;
    require_u64_ge(&files_snap, "fileRows", 2, "14_simple_files")?;
    require_u64_ge(&files_snap, "fileCards", 2, "14_simple_files")?;
    require_u64_ge(&files_snap, "diffLines", 1, "14_simple_files")?;
    require_bool(&files_snap, "namesBothRefs", "14_simple_files")?;
    let size_14 = browser.screenshot(&screenshots_dir.join("14_simple_files.png"))?;
    record_shot(results, "14_simple_files.png", size_14, files_snap)?;

    // 15. Symbols picker: a click jumps to that symbol's change
    browser.click("[data-sr-tab=\"symbols\"]")?;
    browser.wait_for("document.querySelectorAll('#sr-list [data-sr-symbol]').length > 0")?;
    let picked = browser.eval(
        "const rows = Array.from(document.querySelectorAll('#sr-list [data-sr-symbol]'));\n\
         const row = rows.find(r => r.textContent.includes('entry_pipeline'));\n\
         if (!row) return false;\n\
         row.click();\n\
         return true;",
    )?;
    if picked.as_bool() != Some(true) {
        return Err("could not find entry_pipeline in the Symbols picker".to_owned());
    }
    browser.wait_for("!!document.querySelector('#sr-list [data-sr-symbol].is-current')")?;
    let symbols_snap = browser.eval(
        "const current = document.querySelector('#sr-list [data-sr-symbol].is-current');\n\
         return {\n\
           tab: document.querySelector('.sr-tab.is-active')?.dataset.srTab || '',\n\
           symbolRows: document.querySelectorAll('#sr-list [data-sr-symbol]').length,\n\
           currentSymbol: current ? current.textContent.replace(/\\s+/g, ' ').trim() : '',\n\
           currentFile: window.__UHDIFF_APP.simple.current || '',\n\
         };",
    )?;
    require_str_eq(&symbols_snap, "tab", "symbols", "15_simple_symbols")?;
    require_u64_ge(&symbols_snap, "symbolRows", 2, "15_simple_symbols")?;
    require_str_eq(
        &symbols_snap,
        "currentFile",
        "src/engine.rs",
        "15_simple_symbols",
    )?;
    let size_15 = browser.screenshot(&screenshots_dir.join("15_simple_symbols.png"))?;
    record_shot(results, "15_simple_symbols.png", size_15, symbols_snap)?;

    // 16. One file's graph, opened on demand and fitted to its pane
    browser.click("[data-sr-graph=\"src/engine.rs\"]")?;
    browser.wait_for("document.querySelectorAll('.sr-graph .sr-gnode').length > 0")?;
    let graph_snap = browser.eval(
        "const graph = document.querySelector('.sr-graph');\n\
         const scroll = graph.querySelector('.sr-graph-scroll');\n\
         graph.closest('.sr-file').scrollIntoView();\n\
         const changed = graph.querySelectorAll('.sr-gnode.sr-g-added, .sr-gnode.sr-g-modified, .sr-gnode.sr-g-removed').length;\n\
         return {\n\
           file: graph.dataset.srGraphOf,\n\
           nodes: graph.querySelectorAll('.sr-gnode').length,\n\
           edges: graph.querySelectorAll('.sr-gedge').length,\n\
           changedNodes: changed,\n\
           fitsWidth: scroll.scrollWidth <= scroll.clientWidth + 1,\n\
           fitsHeight: scroll.getBoundingClientRect().height <= window.innerHeight * 0.4 + 2,\n\
         };",
    )?;
    require_str_eq(&graph_snap, "file", "src/engine.rs", "16_simple_file_graph")?;
    require_u64_ge(&graph_snap, "nodes", 2, "16_simple_file_graph")?;
    require_u64_ge(&graph_snap, "edges", 1, "16_simple_file_graph")?;
    require_u64_ge(&graph_snap, "changedNodes", 1, "16_simple_file_graph")?;
    require_bool(&graph_snap, "fitsWidth", "16_simple_file_graph")?;
    require_bool(&graph_snap, "fitsHeight", "16_simple_file_graph")?;
    let size_16 = browser.screenshot(&screenshots_dir.join("16_simple_file_graph.png"))?;
    record_shot(results, "16_simple_file_graph.png", size_16, graph_snap)?;

    Ok(())
}

/// Execute whole-repo Explore UI graph canvas flow (screenshot 13).
fn run_explore_flows(
    browser: &mut HeadlessBrowser,
    explore_url: &str,
    screenshots_dir: &Path,
    results: &mut BTreeMap<String, Value>,
) -> DynResult<()> {
    browser.connect_page(explore_url)?;
    browser.wait_for("document.querySelectorAll('#rail-list .rail-row').length > 0")?;
    browser.click("#mode-graph")?;
    browser.wait_for(
        "!document.getElementById('graph-stage').classList.contains('is-hidden') \
         && document.querySelectorAll('#graph-svg [data-canvas-node]').length >= 8",
    )?;
    let explore_snap = browser.eval(
        "return {\n\
           subtitle: document.getElementById('source-subtitle')?.textContent.trim() || '',\n\
           progressHidden: document.getElementById('progress-badge').classList.contains('is-hidden'),\n\
           railRows: document.querySelectorAll('#rail-list .rail-row').length,\n\
           graphNodes: document.querySelectorAll('#graph-svg [data-canvas-node]').length,\n\
           graphEdges: document.querySelectorAll('#graph-svg .graph-edge').length,\n\
         };",
    )?;
    let subtitle = explore_snap
        .get("subtitle")
        .and_then(Value::as_str)
        .unwrap_or("");
    if !subtitle.contains("Explore") {
        return Err(format!("expected Explore in subtitle, got {explore_snap}"));
    }
    require_bool(&explore_snap, "progressHidden", "13_explore_graph_canvas")?;
    require_u64_ge(&explore_snap, "railRows", 8, "13_explore_graph_canvas")?;
    require_u64_ge(&explore_snap, "graphNodes", 8, "13_explore_graph_canvas")?;
    let size_13 = browser.screenshot(&screenshots_dir.join("13_explore_graph_canvas.png"))?;
    record_shot(
        results,
        "13_explore_graph_canvas.png",
        size_13,
        explore_snap,
    )?;
    Ok(())
}

/// Resolve a binary path from environment variable `var_name`, making relative paths absolute.
fn resolve_env_bin(var_name: &str) -> DynResult<PathBuf> {
    let raw = env::var_os(var_name)
        .ok_or_else(|| format!("missing required environment variable {var_name}"))?;
    let path = PathBuf::from(raw);
    let resolved = if path.is_absolute() {
        path
    } else {
        env::current_dir()
            .map_err(|err| format!("failed getting cwd: {err}"))?
            .join(path)
    };
    if !resolved.exists() {
        return Err(format!(
            "binary from {var_name} not found at {}",
            resolved.display()
        ));
    }
    Ok(resolved)
}

/// Run all 16 UI/UX snapshot flows against an isolated synthetic repo and write PNGs to `screenshots_dir`.
fn run_all_snapshots(screenshots_dir: &Path) -> DynResult<BTreeMap<String, Value>> {
    let uhdiff_bin = resolve_env_bin("UHDIFF_BIN")?;
    let chrome_bin = resolve_env_bin("CHROME_BIN")?;
    fs::create_dir_all(screenshots_dir).map_err(|err| {
        format!(
            "failed creating screenshots dir {}: {err}",
            screenshots_dir.display()
        )
    })?;

    let tmp = TempDirGuard::create("uhdiff_ui_ux_snapshots_")?;
    let repo_dir = tmp.path().join("acme-billing");
    let chrome_dir = tmp.path().join("chrome_profile");
    let queue_file = tmp.path().join("xdg_data/uhdiff/queue.json");
    let settings_file = tmp.path().join("xdg_config/uhdiff/settings.json");
    let env_vars = isolated_env(tmp.path())?;

    create_synthetic_repo(&repo_dir)?;
    populate_isolated_queue(
        &uhdiff_bin,
        &repo_dir,
        &queue_file,
        &settings_file,
        &env_vars,
    )?;

    let mut browser = HeadlessBrowser::launch(&chrome_bin, &chrome_dir)?;
    let mut results = BTreeMap::new();

    // Phase A: Queue Home + Overview tab
    {
        let queue_srv = ServerProcess::start(
            &uhdiff_bin,
            &[
                "queue".to_owned(),
                "open".to_owned(),
                "--port".to_owned(),
                "0".to_owned(),
                "--queue-file".to_owned(),
                queue_file.display().to_string(),
                "--settings-path".to_owned(),
                settings_file.display().to_string(),
            ],
            &env_vars,
        )?;
        run_queue_flows(&mut browser, queue_srv.url(), screenshots_dir, &mut results)?;
    }

    // Phase B: Review UI
    {
        let review_srv = ServerProcess::start(
            &uhdiff_bin,
            &[
                "review".to_owned(),
                repo_dir.display().to_string(),
                "main..feat/billing-pipeline".to_owned(),
                "--advanced".to_owned(),
                "--port".to_owned(),
                "0".to_owned(),
                "--settings-path".to_owned(),
                settings_file.display().to_string(),
            ],
            &env_vars,
        )?;
        run_review_flows(
            &mut browser,
            review_srv.url(),
            screenshots_dir,
            &mut results,
        )?;
    }

    // Phase B2: the simple review screen, which `uh review` opens by default
    {
        let simple_srv = ServerProcess::start(
            &uhdiff_bin,
            &[
                "review".to_owned(),
                repo_dir.display().to_string(),
                "main..feat/billing-pipeline".to_owned(),
                "--port".to_owned(),
                "0".to_owned(),
                "--settings-path".to_owned(),
                settings_file.display().to_string(),
            ],
            &env_vars,
        )?;
        run_simple_flows(
            &mut browser,
            simple_srv.url(),
            screenshots_dir,
            &mut results,
        )?;
    }

    // Phase C: Explore UI
    {
        let explore_srv = ServerProcess::start(
            &uhdiff_bin,
            &[
                "explore".to_owned(),
                repo_dir.display().to_string(),
                "--port".to_owned(),
                "0".to_owned(),
                "--settings-path".to_owned(),
                settings_file.display().to_string(),
            ],
            &env_vars,
        )?;
        run_explore_flows(
            &mut browser,
            explore_srv.url(),
            screenshots_dir,
            &mut results,
        )?;
    }

    let keys: Vec<&str> = results.keys().map(String::as_str).collect();
    if keys.as_slice() != EXPECTED_SHOTS.as_slice() {
        return Err(format!("mismatch in captured screenshots: {keys:?}"));
    }

    Ok(results)
}

/// Parse the target screenshots directory from CLI arguments or `BUILD_WORKSPACE_DIRECTORY`.
fn parse_screenshots_dir() -> DynResult<PathBuf> {
    let mut args = env::args().skip(1);
    if let Some(arg) = args.next() {
        let dir = if arg == "--screenshots-dir" {
            args.next()
                .ok_or_else(|| "--screenshots-dir requires a path argument".to_owned())?
        } else if let Some(val) = arg.strip_prefix("--screenshots-dir=") {
            val.to_owned()
        } else {
            return Err(format!("unexpected argument: {arg}"));
        };
        if let Some(extra) = args.next() {
            return Err(format!("unexpected argument: {extra}"));
        }
        return Ok(PathBuf::from(dir));
    }
    if let Some(ws) = env::var_os("BUILD_WORKSPACE_DIRECTORY") {
        return Ok(PathBuf::from(ws).join("docs/ui_snapshots"));
    }
    Ok(PathBuf::from("docs/ui_snapshots"))
}

/// Entry point for `bazel run //crates/uhdiff:ui_ux_snapshots_update`.
#[expect(
    clippy::print_stdout,
    clippy::print_stderr,
    reason = "CLI snapshot generator reports JSON summary to stdout and errors to stderr"
)]
fn main() -> ExitCode {
    let result = (|| -> DynResult<()> {
        let screenshots_dir = parse_screenshots_dir()?;
        let results = run_all_snapshots(&screenshots_dir)?;
        let summary = json!({
            "status": "ok",
            "screenshots_dir": screenshots_dir.display().to_string(),
            "count": results.len(),
            "screenshots": results,
        });
        let pretty = serde_json::to_string_pretty(&summary)
            .map_err(|err| format!("failed formatting summary JSON: {err}"))?;
        println!("{pretty}");
        Ok(())
    })();

    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("ERROR: {err}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ui_ux_snapshots_all_16_flows() {
        let tmp =
            TempDirGuard::create("uhdiff_ui_ux_test_shots_").unwrap_or_else(|err| panic!("{err}"));
        let results = run_all_snapshots(tmp.path()).unwrap_or_else(|err| panic!("{err}"));
        assert_eq!(results.len(), EXPECTED_SHOTS.len());
    }
}
