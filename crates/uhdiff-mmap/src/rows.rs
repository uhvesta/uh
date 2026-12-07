//! Audited `#[repr(C)]` plain-old-data (`Pod`) row schemas for zero-copy `.uhdm` flat archives.
//!
//! All structs in this module have explicit fields with zero uninitialized padding bytes and
//! alignment <= 8 so they can be safely viewed directly from 8-byte-aligned `mmap` pages.

use crate::Pod;

/// Sentinel string ID indicating `None` (absent optional string).
pub const NO_STR: u32 = u32::MAX;

/// Flat condensed DAG node row stored in a `.uhdm` warm-cache archive.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DagNodeRow {
    /// String pool ID for `id`.
    pub id_str: u32,
    /// String pool ID for `name`.
    pub name_str: u32,
    /// String pool ID for `qualified_name`.
    pub qname_str: u32,
    /// String pool ID for `file`.
    pub file_str: u32,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// Bottom-up topological layer.
    pub topo_layer: u32,
    /// Packed flags: bits 0..2 = `DagNodeKind`, bit 2 = `is_test`, bit 3 = `changed`.
    pub kind_flags: u32,
    /// Start index into the flat `member_str_ids: &[u32]` section.
    pub members_start: u32,
    /// Number of member string IDs in `member_str_ids`.
    pub members_len: u32,
}

// SAFETY: `DagNodeRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for DagNodeRow {}

/// Flat condensed DAG edge row (used for both `edges` and `intra_scc_edges`).
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DagEdgeRow {
    /// String pool ID for `from`.
    pub from_str: u32,
    /// String pool ID for `to`.
    pub to_str: u32,
    /// Packed enum tags: byte 0 = `DispatchKind`, byte 1 = `Confidence`, byte 2 = `Option<PossibleReason>`, byte 3 = 0.
    pub tags: u32,
    /// String pool ID for `from_member` (`NO_STR` if `None`).
    pub from_member_str: u32,
    /// String pool ID for `to_member` (`NO_STR` if `None`).
    pub to_member_str: u32,
    /// Start index into the flat `call_lines: &[u32]` section.
    pub lines_start: u32,
    /// Number of call-site line numbers in `call_lines`.
    pub lines_len: u32,
}

// SAFETY: `DagEdgeRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for DagEdgeRow {}

/// Flat external boundary row stored in a `.uhdm` warm-cache archive.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DagExtRow {
    /// String pool ID for `id`.
    pub id_str: u32,
    /// String pool ID for `package`.
    pub package_str: u32,
    /// String pool ID for `symbol`.
    pub symbol_str: u32,
    /// Encoded `ExternalKind` (`0 = Stdlib`, `1 = ThirdParty`).
    pub kind: u32,
}

// SAFETY: `DagExtRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for DagExtRow {}

/// Flat unresolved call row stored in a `.uhdm` warm-cache archive.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DagUnresolvedRow {
    /// String pool ID for `file`.
    pub file_str: u32,
    /// 1-based line number.
    pub line: u32,
    /// String pool ID for `expression`.
    pub expression_str: u32,
    /// String pool ID for `reason`.
    pub reason_str: u32,
}

// SAFETY: `DagUnresolvedRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for DagUnresolvedRow {}

/// Flat DAG summary statistics row stored in a `.uhdm` warm-cache archive.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DagStatsRow {
    /// Number of indexed source files.
    pub files_indexed: u64,
    /// Number of callables in the DAG.
    pub callables: u64,
    /// Number of condensed edges.
    pub edges: u64,
    /// Number of unresolved internal call sites.
    pub unresolved: u64,
}

// SAFETY: `DagStatsRow` is `#[repr(C)]`, contains only `u64` fields (no padding), alignment 8 <= 8.
unsafe impl Pod for DagStatsRow {}

/// Flat declaration-skeleton file row for Experiment B `.uhdm` skeleton archives.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SkeletonFileRow {
    /// Dense `FileId`.
    pub file_id: u32,
    /// String pool ID for `rel_path`.
    pub rel_path_str: u32,
    /// String pool ID for `language_id`.
    pub language_id_str: u32,
    /// String pool ID for `package` (`NO_STR` if `None`).
    pub package_str: u32,
    /// String pool ID for `module` (`NO_STR` if `None`).
    pub module_str: u32,
    /// Packed flags: bit 0 = `is_test`, bit 1 = `is_module`, bit 2 = `nested_simple_names`,
    /// bit 3 = `dir_visible`, bit 4 = `overloading`, bit 5 = `locals_type_earlier_uses`,
    /// bits 6..8 = `Subtyping`.
    pub flags: u32,
    /// Start index into `SkeletonTypeRow` slice.
    pub types_start: u32,
    /// Number of types in this file.
    pub types_len: u32,
    /// Start index into `SkeletonCallableRow` slice.
    pub callables_start: u32,
    /// Number of callables in this file.
    pub callables_len: u32,
    /// Start index into `SkeletonImportRow` slice.
    pub imports_start: u32,
    /// Number of imports in this file.
    pub imports_len: u32,
}

// SAFETY: `SkeletonFileRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SkeletonFileRow {}

/// Flat declaration-skeleton type row for Experiment B `.uhdm` skeleton archives.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SkeletonTypeRow {
    /// Owning `FileId`.
    pub file_id: u32,
    /// String pool ID for type `name`.
    pub name_str: u32,
    /// String pool ID for `alias_target` (`NO_STR` if `None`).
    pub alias_target_str: u32,
    /// String pool ID for `display_name` (`NO_STR` if `None`).
    pub display_name_str: u32,
    /// String pool ID for `namespace` (`NO_STR` if `None`).
    pub namespace_str: u32,
    /// Encoded `TypeKind`.
    pub kind: u32,
    /// Source span (`start_line`, `end_line`, `start_byte`, `end_byte`).
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 0-based start byte.
    pub start_byte: u32,
    /// 0-based exclusive end byte.
    pub end_byte: u32,
}

// SAFETY: `SkeletonTypeRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SkeletonTypeRow {}

/// Flat declaration-skeleton callable row for Experiment B `.uhdm` skeleton archives.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SkeletonCallableRow {
    /// Owning `FileId`.
    pub file_id: u32,
    /// String pool ID for callable `name`.
    pub name_str: u32,
    /// String pool ID for `owner_type` (`NO_STR` if `None`).
    pub owner_type_str: u32,
    /// String pool ID for `implements` (`NO_STR` if `None`).
    pub implements_str: u32,
    /// String pool ID for `c_abi_export` (`NO_STR` if `None`).
    pub c_abi_export_str: u32,
    /// Packed flags (`CallableKind`, `Visibility`, `is_test`, `is_property`, `is_static`,
    /// `consumes_self`, `is_variadic`, `is_final`, `is_virtual`, `has_body`,
    /// `is_overload_signature`, `is_initializer`, `owner_is_ref`, `is_c_exported`).
    pub flags: u32,
    /// Number of trailing optional parameters.
    pub optional_params: u32,
    /// Start index into `param_types` string-ID list.
    pub params_start: u32,
    /// Number of parameter types.
    pub params_len: u32,
    /// Start index into `return_types` string-ID list.
    pub returns_start: u32,
    /// Number of return types.
    pub returns_len: u32,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 0-based start byte.
    pub start_byte: u32,
    /// 0-based exclusive end byte.
    pub end_byte: u32,
    /// Line of the definition superseding this callable (`0` if `None`).
    pub superseded_at: u32,
}

// SAFETY: `SkeletonCallableRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SkeletonCallableRow {}

/// Flat declaration-skeleton import row for Experiment B `.uhdm` skeleton archives.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SkeletonImportRow {
    /// Owning `FileId`.
    pub file_id: u32,
    /// String pool ID for `path`.
    pub path_str: u32,
    /// String pool ID for `symbol` (`NO_STR` if `None`).
    pub symbol_str: u32,
    /// String pool ID for `alias` (`NO_STR` if `None`).
    pub alias_str: u32,
    /// String pool ID for primary `import_resolution` (`NO_STR` if `None`).
    pub resolution_str: u32,
    /// Bit 0 = `is_glob`, bit 1 = `is_private`, bit 2 = `yields_to_package`.
    pub flags: u32,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
}

// SAFETY: `SkeletonImportRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SkeletonImportRow {}

/// Metadata header row for a `.uhdm` parse-cache packfile (`parse_base.uhdm` or `parse_delta_*.uhdm`).
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParsePackMetaRow {
    /// Parse-cache binary schema version.
    pub schema_version: u32,
    /// Packfile flags (bit 0 = delta packfile).
    pub flags: u32,
    /// 64-bit hash of workspace manifest metadata (`WorkspaceMeta`).
    pub meta_hash: u64,
    /// Number of entries in the sorted index section.
    pub entry_count: u64,
}

// SAFETY: `ParsePackMetaRow` is `#[repr(C)]`, 24 bytes (`u32`, `u32`, `u64`, `u64`), zero padding, alignment 8 <= 8.
unsafe impl Pod for ParsePackMetaRow {}

/// Sorted index entry in a `.uhdm` parse-cache packfile pointing into the contiguous payload section.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParsePackEntryRow {
    /// 256-bit BLAKE3 content hash of the source file bytes.
    pub blake3: [u8; 32],
    /// 64-bit FNV-1a hash of `rel_path` (disambiguates identical-content files at different paths).
    pub path_hash: u64,
    /// Byte offset of the serialized `ExtractedFile` payload inside the payload section.
    pub payload_offset: u64,
    /// Byte length of the serialized `ExtractedFile` payload.
    pub payload_len: u32,
    /// Packed flags: bit 0 = `is_test`, bits 1..32 = 31-bit hash of `language_id`.
    pub lang_flags: u32,
}

// SAFETY: `ParsePackEntryRow` is `#[repr(C)]`, 56 bytes (`[u8; 32]`, `u64`, `u64`, `u32`, `u32`), zero padding, alignment 8 <= 8.
unsafe impl Pod for ParsePackEntryRow {}

// ---------------------------------------------------------------------------
// Sharded incremental resolved-graph (`res_XX.uhdm` + `res_overrides.uhdm`)
// ---------------------------------------------------------------------------

/// Metadata header row for a `.uhdm` sharded resolved-graph archive.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResShardMetaRow {
    /// Binary schema version for resolved-graph shards.
    pub schema_version: u32,
    /// Zero-based shard index (`0..num_shards`), or `0` for the overrides archive.
    pub shard_idx: u32,
    /// Total number of resolution shards in the cache.
    pub num_shards: u32,
    /// Inclusive start `FileId` covered by this shard.
    pub file_start: u32,
    /// Exclusive end `FileId` covered by this shard.
    pub file_end: u32,
    /// Flags (`0` = per-file shard, `1` = overrides/generated-service archive).
    pub flags: u32,
}

// SAFETY: `ResShardMetaRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for ResShardMetaRow {}

/// Flat resolved call-graph edge row stored in a `.uhdm` resolution shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResEdgeRow {
    /// Caller `CallableId`.
    pub from_callable: u32,
    /// Callee `CallableId`.
    pub to_callable: u32,
    /// 1-based call-site line number.
    pub line: u32,
    /// Packed enum tags: byte 0 = `DispatchKind`, byte 1 = `Option<PossibleReason>`, bytes 2..4 = 0.
    pub tags: u32,
}

// SAFETY: `ResEdgeRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for ResEdgeRow {}

/// Flat external boundary hit row stored in a `.uhdm` resolution shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResExtRow {
    /// Caller `CallableId`.
    pub from_callable: u32,
    /// String pool ID for external `id`.
    pub id_str: u32,
    /// String pool ID for external `origin`.
    pub origin_str: u32,
    /// String pool ID for external `target`.
    pub target_str: u32,
    /// 1-based call-site line number.
    pub line: u32,
    /// Packed enum tags: byte 0 = `ExternalKind`, byte 1 = `Option<PossibleReason>`, byte 2 =
    /// `DispatchKind`, byte 3 = 0.
    pub tags: u32,
}

// SAFETY: `ResExtRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for ResExtRow {}

/// Flat unresolved call row stored in a `.uhdm` resolution shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResUnresRow {
    /// String pool ID for `file`.
    pub file_str: u32,
    /// 1-based line number.
    pub line: u32,
    /// String pool ID for `expression`.
    pub expr_str: u32,
    /// String pool ID for `reason`.
    pub reason_str: u32,
}

// SAFETY: `ResUnresRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for ResUnresRow {}

// ---------------------------------------------------------------------------
// Sharded incremental symbol-table (`symtab_XX.uhdm` + `symtab_tables.uhdm`)
// ---------------------------------------------------------------------------

/// Metadata header row for a `.uhdm` sharded symbol-table archive.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabShardMetaRow {
    /// Binary schema version for symbol-table shards.
    pub schema_version: u32,
    /// Zero-based shard index (`0..num_shards`), or `0` for `symtab_tables.uhdm`.
    pub shard_idx: u32,
    /// Total number of symbol-table shards in the cache.
    pub num_shards: u32,
    /// Inclusive start `FileId` covered by this shard.
    pub file_start: u32,
    /// Exclusive end `FileId` covered by this shard.
    pub file_end: u32,
    /// Flags (`0` = per-file shard, `1` = global tables archive).
    pub flags: u32,
}

// SAFETY: `SymtabShardMetaRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabShardMetaRow {}

/// Flat `(start, len)` range descriptor for nested string-ID lists inside a `.uhdm` symtab shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabRangeRow {
    /// Start index into the flat `str_lists: &[u32]` section.
    pub start: u32,
    /// Number of entries.
    pub len: u32,
}

// SAFETY: `SymtabRangeRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabRangeRow {}

/// Flat indexed file row stored in a `.uhdm` symbol-table shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabFileRow {
    /// Dense `FileId`.
    pub file_id: u32,
    /// String pool ID for `rel_path`.
    pub rel_path_str: u32,
    /// String pool ID for `dir_path`.
    pub dir_path_str: u32,
    /// String pool ID for `language_id`.
    pub lang_str: u32,
    /// String pool ID for `package` (`NO_STR` if `None`).
    pub package_str: u32,
    /// String pool ID for `module`.
    pub module_str: u32,
    /// Packed booleans (`0..6`) and `Subtyping` (`8..10`).
    pub flags: u32,
    /// Start index into `SymtabImportRow` section.
    pub imports_start: u32,
    /// Number of imports.
    pub imports_len: u32,
    /// Start index into `str_lists` for `os_tags`.
    pub os_tags_start: u32,
    /// Number of `os_tags`.
    pub os_tags_len: u32,
    /// Start index into `str_lists` for `import_resolutions` (`NO_STR` = `None`).
    pub import_res_start: u32,
    /// Number of `import_resolutions`.
    pub import_res_len: u32,
    /// Start index into `SymtabRangeRow` for `import_candidates`.
    pub import_cands_start: u32,
    /// Number of `import_candidates` sub-lists.
    pub import_cands_len: u32,
    /// Start index into `SymtabModDeclRow` for `mod_decls`.
    pub mod_decls_start: u32,
    /// Number of `mod_decls`.
    pub mod_decls_len: u32,
    /// Start index into `u32_lists` for `mod_files` (`NO_STR` = `None`).
    pub mod_files_start: u32,
    /// Number of `mod_files`.
    pub mod_files_len: u32,
    /// Start index into `SymtabExportMemberRow` for `default_export_members`.
    pub exports_start: u32,
    /// Number of `default_export_members`.
    pub exports_len: u32,
    /// Index into the `SymtabRangeRow` list of the file's `glob_exports` names (`NO_STR` if
    /// `None`).
    pub glob_exports_range: u32,
}

// SAFETY: `SymtabFileRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabFileRow {}

/// Flat import row stored in a `.uhdm` symbol-table shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabImportRow {
    /// String pool ID for `path`.
    pub path_str: u32,
    /// String pool ID for `symbol` (`NO_STR` if `None`).
    pub symbol_str: u32,
    /// String pool ID for `alias` (`NO_STR` if `None`).
    pub alias_str: u32,
    /// Bit 0 = `is_glob`, bit 1 = `is_private`, bit 2 = `yields_to_package`.
    pub flags: u32,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 0-based start byte.
    pub start_byte: u32,
    /// 0-based exclusive end byte.
    pub end_byte: u32,
}

// SAFETY: `SymtabImportRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabImportRow {}

/// Flat module declaration row stored in a `.uhdm` symbol-table shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabModDeclRow {
    /// String pool ID for `name`.
    pub name_str: u32,
    /// Bit 0 = `inline`, bit 1 = `macro_use`, bit 2 = `cfg_test`.
    pub flags: u32,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 0-based start byte.
    pub start_byte: u32,
    /// 0-based exclusive end byte.
    pub end_byte: u32,
    /// String pool ID for `include_proto` (`NO_STR` if `None`).
    pub include_proto_str: u32,
}

// SAFETY: `SymtabModDeclRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabModDeclRow {}

/// Flat default export member row stored in a `.uhdm` symbol-table shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabExportMemberRow {
    /// String pool ID for `key` (`NO_STR` if `None`).
    pub key_str: u32,
    /// String pool ID for `value` (`NO_STR` if `None`).
    pub value_str: u32,
}

// SAFETY: `SymtabExportMemberRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabExportMemberRow {}

/// Flat indexed callable row stored in a `.uhdm` symbol-table shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabCallableRow {
    /// Dense `CallableId`.
    pub callable_id: u32,
    /// Owning `FileId`.
    pub file_id: u32,
    /// String pool ID for `name`.
    pub name_str: u32,
    /// String pool ID for `qualified_name`.
    pub qname_str: u32,
    /// String pool ID for `owner_type` (`NO_STR` if `None`).
    pub owner_type_str: u32,
    /// String pool ID for `implements` (`NO_STR` if `None`).
    pub implements_str: u32,
    /// String pool ID for `c_abi_export` (`NO_STR` if `None`).
    pub c_abi_export_str: u32,
    /// Packed flags: bits 0..2 = `CallableKind`, 2..4 = `Visibility`, 4..6 = `is_virtual`,
    /// bits 8..16 = booleans (`is_test`, `is_property`, `is_static`, `consumes_self`,
    /// `is_variadic`, `is_final`, `has_body`, `is_declaration`), bit 16 = `is_initializer`,
    /// bit 17 = `owner_is_ref`, bit 18 = `is_c_exported`.
    pub flags: u32,
    /// Number of trailing optional parameters.
    pub optional_params: u32,
    /// Start index into `str_lists` for `type_params`.
    pub type_params_start: u32,
    /// Number of `type_params`.
    pub type_params_len: u32,
    /// Start index into `str_lists` for `param_types`.
    pub param_types_start: u32,
    /// Number of `param_types`.
    pub param_types_len: u32,
    /// Start index into `str_lists` for `return_types`.
    pub return_types_start: u32,
    /// Number of `return_types`.
    pub return_types_len: u32,
    /// Start index into `str_lists` for `param_labels` (`NO_STR` if `param_labels` is `None`).
    pub param_labels_start: u32,
    /// Number of `param_labels` entries (0 when `None`).
    pub param_labels_len: u32,
    /// Byte offset into `extra_bytes` for encoded `returned_values`.
    pub ret_vals_byte_start: u32,
    /// Byte length in `extra_bytes` (`0` when `returned_values` is empty).
    pub ret_vals_byte_len: u32,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 0-based start byte.
    pub start_byte: u32,
    /// 0-based exclusive end byte.
    pub end_byte: u32,
    /// Start offset of `owner_short_range`.
    pub owner_short_start: u32,
    /// End offset of `owner_short_range`.
    pub owner_short_end: u32,
    /// Line of the definition superseding this callable (`0` if `None`).
    pub superseded_at: u32,
}

// SAFETY: `SymtabCallableRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabCallableRow {}

/// Flat indexed type row stored in a `.uhdm` symbol-table shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabTypeRow {
    /// Dense `TypeId`.
    pub type_id: u32,
    /// Owning `FileId`.
    pub file_id: u32,
    /// String pool ID for `name`.
    pub name_str: u32,
    /// String pool ID for `qualified_name`.
    pub qname_str: u32,
    /// String pool ID for `alias_target` (`NO_STR` if `None`).
    pub alias_target_str: u32,
    /// String pool ID for `display_name` (`NO_STR` if `None`).
    pub display_name_str: u32,
    /// String pool ID for `namespace` (`NO_STR` if `None`).
    pub namespace_str: u32,
    /// Bits 0..4 = `TypeKind`, bit 4 = `is_test`.
    pub flags: u32,
    /// Start index into `str_lists` for `type_params`.
    pub type_params_start: u32,
    /// Number of `type_params`.
    pub type_params_len: u32,
    /// Start index into `SymtabFieldRow` section.
    pub fields_start: u32,
    /// Number of `fields`.
    pub fields_len: u32,
    /// Start index into `str_lists` for `methods`.
    pub methods_start: u32,
    /// Number of `methods`.
    pub methods_len: u32,
    /// Start index into `SymtabMethodSigRow` section.
    pub method_sigs_start: u32,
    /// Number of `method_sigs`.
    pub method_sigs_len: u32,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 0-based start byte.
    pub start_byte: u32,
    /// 0-based exclusive end byte.
    pub end_byte: u32,
}

// SAFETY: `SymtabTypeRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabTypeRow {}

/// Flat type field row stored in a `.uhdm` symbol-table shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabFieldRow {
    /// String pool ID for `name` (`NO_STR` if `None`).
    pub name_str: u32,
    /// String pool ID for `type_name`.
    pub type_name_str: u32,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 0-based start byte.
    pub start_byte: u32,
    /// 0-based exclusive end byte.
    pub end_byte: u32,
    /// Byte offset into `extra_bytes` for encoded `Field::value` (`BindingSource`).
    pub value_byte_start: u32,
    /// Byte length in `extra_bytes` (`0` when `value` is `None`).
    pub value_byte_len: u32,
}

// SAFETY: `SymtabFieldRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabFieldRow {}

/// Flat interface method signature row stored in a `.uhdm` symbol-table shard.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymtabMethodSigRow {
    /// String pool ID for `name`.
    pub name_str: u32,
    /// Start index into `str_lists` for `param_types`.
    pub param_types_start: u32,
    /// Number of `param_types`.
    pub param_types_len: u32,
    /// Start index into `str_lists` for `return_types`.
    pub return_types_start: u32,
    /// Number of `return_types`.
    pub return_types_len: u32,
}

// SAFETY: `SymtabMethodSigRow` is `#[repr(C)]`, contains only `u32` fields (no padding), alignment 4 <= 8.
unsafe impl Pod for SymtabMethodSigRow {}
