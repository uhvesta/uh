//! Pretty-printed and compact JSON formatters for extracted HIR and DAG reports.

use std::io;

use serde::Serialize;

/// Writes any serializable value as pretty-printed JSON followed by a trailing newline.
pub(crate) fn write_pretty<T>(value: &T, out: &mut impl io::Write) -> io::Result<()>
where
    T: Serialize,
{
    serde_json::to_writer_pretty(&mut *out, value).map_err(io::Error::other)?;
    writeln!(out)
}

/// Writes any serializable value as compact JSON followed by a trailing newline.
pub(crate) fn write_compact<T>(value: &T, out: &mut impl io::Write) -> io::Result<()>
where
    T: Serialize,
{
    serde_json::to_writer(&mut *out, value).map_err(io::Error::other)?;
    writeln!(out)
}
