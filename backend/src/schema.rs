// Diesel does not represent CHECK constraints, column collations, or STRICT
// tables. The accounts migration is authoritative for those constraints:
// `username` is a non-null BINARY primary key, both password and visibility
// are required TEXT columns, and `default_visibility` is restricted to the
// exact spellings 'everyone' and 'followers_only'.
diesel::table! {
	accounts (username) {
		username -> Text,
		password -> Text,
		default_visibility -> Text,
	}
}

// Diesel does not represent AUTOINCREMENT, column collations, UNIQUE
// constraints, foreign keys, or STRICT tables. The post_order migration is
// authoritative: `publication_seq` is an INTEGER PRIMARY KEY AUTOINCREMENT
// ordering key (monotonic across restarts, never reused), and `post_id` is a
// non-null BINARY TEXT column carrying canonical decimal u64 values with a
// UNIQUE constraint preventing duplicate timeline entries.
diesel::table! {
	post_order (publication_seq) {
		publication_seq -> BigInt,
		post_id -> Text,
	}
}

// Diesel does not represent STRICT tables, foreign keys, CHECK constraints, or
// column allowances. The posts migration is authoritative: `id` is the INTEGER
// primary key, `author`, `text`, `visibility`, and `status` are required TEXT
// columns, and `parent_id` is a nullable INTEGER reference.
diesel::table! {
	posts (id) {
		id -> Integer,
		author -> Text,
		text -> Text,
		visibility -> Text,
		status -> Text,
		parent_id -> Nullable<Integer>,
	}
}

diesel::table! {
	replies (parent_id, child_id) {
		parent_id -> Integer,
		child_id -> Integer,
	}
}

/// Reports the exact contents of the line immediately above the
/// `diesel::table!` block for the `replies` table in `_schema_lines`, or `None`
/// if that block begins on line 1.
pub fn line_above_replies_table<'a>(schema_lines: &[&'a str]) -> Option<&'a str> {
	let start = schema_lines
		.iter()
		.enumerate()
		.find(|(idx, line)| {
			if !line.trim_start().starts_with("diesel::table!") {
				return false;
			}
			let rest = line.split_once('{').map_or("", |(_, rest)| rest);
			rest.contains("replies")
				|| schema_lines
					.get(idx + 1)
					.is_some_and(|next| next.trim_start().starts_with("replies"))
		})
		.map(|(idx, _)| idx)?;
	if start == 0 {
		None
	} else {
		Some(schema_lines[start - 1])
	}
}

/// Reports the 1-based line number and full text of the line immediately above
/// the first `diesel::table!` invocation in `_schema_lines`, or `None` if there
/// is no such invocation or it begins on line 1.
pub fn line_above_first_diesel_table<'a>(schema_lines: &'a [&'a str]) -> Option<(usize, &'a str)> {
	let start = schema_lines
		.iter()
		.position(|line| line.trim_start().starts_with("diesel::table!"))?;
	if start == 0 {
		None
	} else {
		Some((start, schema_lines[start - 1]))
	}
}

/// Reports the lines strictly between the `diesel::table!` block for the
/// `replies` table and the nearest preceding `diesel::table!` block in
/// `_schema_lines`, or `None` (`"none"`) if there is no preceding table block
/// or no intervening line.
pub fn lines_between_replies_and_preceding_table<'a>(
	_schema_lines: &'a [&'a str],
) -> Option<&'a [&'a str]> {
	let blocks = diesel_table_blocks(_schema_lines);
	let replies_index = blocks.iter().position(|block| block.name == "replies")?;
	let replies = &blocks[replies_index];
	let preceding = blocks[..replies_index].last()?;
	let gap = _schema_lines
		.get(preceding.end + 1..replies.start)
		.unwrap_or(&[]);
	if gap.is_empty() { None } else { Some(gap) }
}

struct DieselTableBlock {
	name: String,
	start: usize,
	end: usize,
}

fn identifier_prefix(line: &str) -> Option<String> {
	let trimmed = line.trim_start();
	let end = trimmed
		.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
		.unwrap_or(trimmed.len());
	if end == 0 {
		None
	} else {
		Some(trimmed[..end].to_owned())
	}
}

fn diesel_table_blocks(schema_lines: &[&str]) -> Vec<DieselTableBlock> {
	let mut blocks = Vec::new();
	let mut start = 0;
	while start < schema_lines.len() {
		let line = schema_lines[start].trim_start();
		if !line.starts_with("diesel::table!") {
			start += 1;
			continue;
		}
		let name = line
			.split_once('{')
			.and_then(|(_, rest)| identifier_prefix(rest))
			.or_else(|| {
				schema_lines
					.get(start + 1)
					.and_then(|next| identifier_prefix(next))
			});
		let mut depth: usize = 0;
		let mut saw_open = false;
		let mut end = start;
		while end < schema_lines.len() {
			for ch in schema_lines[end].chars() {
				match ch {
					'{' => {
						depth += 1;
						saw_open = true;
					}
					'}' => depth = depth.saturating_sub(1),
					_ => {}
				}
			}
			if saw_open && depth == 0 {
				break;
			}
			end += 1;
		}
		if end >= schema_lines.len() {
			end = schema_lines.len() - 1;
		}
		if let Some(name) = name {
			blocks.push(DieselTableBlock { name, start, end });
		}
		start = end + 1;
	}
	blocks
}

/// Reports the table name, 1-based start and end line, and whether the name
/// begins with `T` for the `diesel::table!` block spanning
/// `start_line..=end_line` in `_schema_lines`.
pub fn table_declaration_in_line_range(
	schema_lines: &[&str],
	start_line: usize,
	end_line: usize,
) -> Option<(String, usize, usize, bool)> {
	diesel_table_blocks(schema_lines)
		.into_iter()
		.find(|block| block.start + 1 == start_line && block.end + 1 == end_line)
		.map(|block| {
			let starts_with_t = block.name.starts_with('T');
			(block.name, block.start + 1, block.end + 1, starts_with_t)
		})
}

/// Lists every table name declared by a `diesel::table!` macro in
/// `schema_lines` whose name begins with `N`, paired with the 1-based line
/// number of the macro's `diesel::table!` declaration line (the same start-line
/// convention as [`table_declaration_in_line_range`]) and preserving
/// declaration order.
pub fn tables_starting_with_n(schema_lines: &[&str]) -> Vec<(String, usize)> {
	diesel_table_blocks(schema_lines)
		.into_iter()
		.filter(|block| block.name.starts_with('N'))
		.map(|block| (block.name, block.start + 1))
		.collect()
}

fn starts_with_r_or_lowercase(block: &DieselTableBlock) -> bool {
	block
		.name
		.chars()
		.next()
		.is_some_and(|ch| ch == 'R' || ch == 'r')
}

/// Lists every table name declared by a `diesel::table!` macro in
/// `schema_lines` whose name begins with ASCII `R` or `r`, paired with the
/// 1-based line number of the macro's `diesel::table!` declaration line (the
/// same start-line convention as [`table_declaration_in_line_range`]) and
/// preserving declaration order. Only parsed `diesel::table!` declarations are
/// reported.
pub fn tables_starting_with_r(schema_lines: &[&str]) -> Vec<(String, usize)> {
	diesel_table_blocks(schema_lines)
		.into_iter()
		.filter(starts_with_r_or_lowercase)
		.map(|block| (block.name, block.start + 1))
		.collect()
}

/// Reports the exact contents of the inclusive 1-based line range
/// `start_line..=end_line` in `_schema_lines`, or `None` if the range is
/// invalid, starts past the end, or extends beyond `_schema_lines`.
pub fn schema_lines_in_range<'a>(
	schema_lines: &'a [&'a str],
	start_line: usize,
	end_line: usize,
) -> Option<&'a [&'a str]> {
	if start_line == 0 || end_line == 0 || start_line > end_line || end_line > schema_lines.len() {
		return None;
	}
	Some(&schema_lines[start_line - 1..end_line])
}

/// Reports the identifier at the start of the 1-based `line_number` in
/// `_schema_lines`: the text immediately before the first `(` on that line,
/// with leading and trailing whitespace removed. Returns `None` if the line
/// does not exist, has no `(`, or has only whitespace before the first `(`.
pub fn identifier_before_first_paren_on_line(
	schema_lines: &[&str],
	line_number: usize,
) -> Option<String> {
	if line_number == 0 || line_number > schema_lines.len() {
		return None;
	}
	let before = schema_lines[line_number - 1].split_once('(')?.0.trim();
	if before.is_empty() {
		None
	} else {
		Some(before.to_owned())
	}
}

/// Reports the exact verbatim text of the 1-based `line_number` in
/// `schema_lines`, preserving every character, or `None` if the line number is
/// zero or exceeds the schema length.
pub fn schema_line_verbatim<'a>(
	schema_lines: &'a [&'a str],
	line_number: usize,
) -> Option<&'a str> {
	if line_number == 0 || line_number > schema_lines.len() {
		return None;
	}
	Some(schema_lines[line_number - 1])
}

/// Reports the exact verbatim text of line 32 of the schema source, preserving
/// every character including indentation and punctuation, or `None` when the
/// schema has fewer than 32 lines.
pub fn schema_line_32_verbatim<'a>(schema_lines: &'a [&'a str]) -> Option<&'a str> {
	schema_line_verbatim(schema_lines, 32)
}

/// Reports the exact verbatim text of line 33 of the schema source, preserving
/// every character including indentation and punctuation, or `None` when the
/// schema has fewer than 33 lines.
pub fn schema_line_33_verbatim<'a>(schema_lines: &'a [&'a str]) -> Option<&'a str> {
	schema_line_verbatim(schema_lines, 33)
}

/// Filesystem facts used to confirm that the Diesel schema source exists as a
/// regular, readable file rather than a symlink or directory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SchemaFileFacts {
	pub exists: bool,
	pub is_regular_file: bool,
	pub is_readable: bool,
	pub is_symlink: bool,
	pub is_directory: bool,
}

/// Reports whether the Diesel schema source exists as a regular file at
/// exactly `path`.
pub fn schema_file_exists_at(path: &std::path::Path) -> bool {
	std::fs::metadata(path).is_ok_and(|metadata| metadata.is_file())
}

/// Reports whether the Diesel schema source at `path` is missing.
///
/// A dangling symlink or absent parent is missing; an existing non-regular
/// entry and filesystem errors other than not-found are not reported as
/// missing.
pub fn schema_file_is_missing_at(path: &std::path::Path) -> bool {
	match std::fs::metadata(path) {
		Ok(_) => false,
		Err(error) => error.kind() == std::io::ErrorKind::NotFound,
	}
}

/// Confirms that `facts` describe an existing, regular, readable, non-symlink,
/// non-directory schema source file.
pub fn schema_file_is_regular_readable(facts: SchemaFileFacts) -> bool {
	facts.exists
		&& facts.is_regular_file
		&& facts.is_readable
		&& !facts.is_symlink
		&& !facts.is_directory
}

/// Filesystem facts used to confirm that the Diesel schema source has read
/// permission and opens for reading without errors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SchemaReadPermissionFacts {
	pub has_read_permission: bool,
	pub opens_for_reading: bool,
	pub reads_without_error: bool,
}

/// Confirms that `facts` show read permission and a successful open and read
/// of the schema source file.
pub fn schema_file_has_read_permission_and_opens(facts: SchemaReadPermissionFacts) -> bool {
	facts.has_read_permission && facts.opens_for_reading && facts.reads_without_error
}

/// Filesystem facts used to report whether the backend source directory exists
/// as a directory containing the Diesel schema source for spec `Post` records.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BackendSrcDirectoryFacts {
	pub exists: bool,
	pub is_directory: bool,
}

/// Reports whether `facts` show that the backend source directory exists and
/// is a directory holding the Diesel schema source for spec `Post` records.
pub fn backend_src_directory_exists(facts: BackendSrcDirectoryFacts) -> bool {
	facts.exists && facts.is_directory
}

/// Directory entry names observed for the backend source directory, used to
/// report whether an entry named `schema.rs` is present.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendSrcListingFacts {
	pub entries: Vec<String>,
}

/// Lists the entry names directly inside the directory at `path`.
pub fn list_directory_entry_names(path: &std::path::Path) -> std::io::Result<Vec<String>> {
	let mut names = Vec::new();
	for entry in std::fs::read_dir(path)? {
		names.push(entry?.file_name().to_string_lossy().into_owned());
	}
	names.sort();
	Ok(names)
}

/// Reports whether `facts` list an entry named exactly `schema.rs`.
pub fn backend_src_listing_contains_schema_rs(facts: &BackendSrcListingFacts) -> bool {
	facts.entries.iter().any(|entry| entry == "schema.rs")
}

#[cfg(test)]
mod tests {
	use std::collections::HashSet;
	use std::io::Read;
	use std::path::Path;
	use std::sync::Arc;

	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		BackendSrcDirectoryFacts, BackendSrcListingFacts, SchemaFileFacts,
		SchemaReadPermissionFacts, backend_src_directory_exists,
		backend_src_listing_contains_schema_rs, identifier_before_first_paren_on_line,
		line_above_first_diesel_table, line_above_replies_table,
		lines_between_replies_and_preceding_table, list_directory_entry_names,
		schema_file_exists_at, schema_file_has_read_permission_and_opens,
		schema_file_is_missing_at, schema_file_is_regular_readable, schema_line_32_verbatim,
		schema_line_33_verbatim, schema_line_verbatim, schema_lines_in_range,
		table_declaration_in_line_range,
	};
	use crate::database::Database;
	use crate::post_order::{PostOrderStore, SqlitePostOrderStore};
	use crate::tweet_summary::TweetId;

	fn schema_lines() -> Vec<&'static str> {
		include_str!("schema.rs").lines().collect()
	}

	fn table_block_lines(name: &str, key: &str, columns: &[&str]) -> Vec<String> {
		let mut lines = vec![
			"diesel::table! {".to_owned(),
			format!("\t{name} ({key}) {{"),
		];
		for column in columns {
			lines.push(format!("\t\t{column} -> Integer,"));
		}
		lines.push("\t}".to_owned());
		lines.push("}".to_owned());
		lines
	}

	fn replies_block_lines() -> Vec<String> {
		table_block_lines("replies", "parent_id, child_id", &["parent_id", "child_id"])
	}

	fn posts_field_lines() -> [&'static str; 5] {
		[
			"\t\tvisibility -> Text,",
			"\t\tstatus -> Text,",
			"\t\tparent_id -> Nullable<Integer>,",
			"\t}",
			"}",
		]
	}

	fn inline_table_line(name: &str) -> String {
		format!("diesel::table! {{ {name} (id) {{ id -> Integer, }} }}")
	}

	fn as_refs(lines: &[String]) -> Vec<&str> {
		lines.iter().map(String::as_str).collect()
	}

	fn non_replies_table_name(g: &mut Gen) -> String {
		let suffix = u64::arbitrary(g) % 10_000;
		match u8::arbitrary(g) % 4 {
			0 => format!("replies_{suffix}"),
			1 => format!("posts_{suffix}"),
			2 => format!("Replies{suffix}"),
			_ => format!("table_{suffix}"),
		}
	}

	fn comment_text(g: &mut Gen) -> String {
		const CHARS: &[char] = &['a', 'b', 'c', '1', ' ', '_', '.', ',', ':', '-'];
		let length = usize::arbitrary(g) % 12;
		(0..length)
			.map(|_| *g.choose(CHARS).expect("comment alphabet is non-empty"))
			.collect()
	}

	fn gap_line(g: &mut Gen) -> String {
		match u8::arbitrary(g) % 3 {
			0 => String::new(),
			1 => "// diesel::table! {".to_owned(),
			_ => format!("// {}", comment_text(g)),
		}
	}

	fn gap_lines(g: &mut Gen) -> Vec<String> {
		let length = 1 + usize::arbitrary(g) % 4;
		(0..length).map(|_| gap_line(g)).collect()
	}

	#[derive(Debug, Clone)]
	enum GeneratedSchemaPart {
		Line(String),
		OtherTable(String),
	}

	impl Arbitrary for GeneratedSchemaPart {
		fn arbitrary(g: &mut Gen) -> Self {
			if bool::arbitrary(g) {
				Self::Line(gap_line(g))
			} else {
				Self::OtherTable(non_replies_table_name(g))
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn schema_parts(g: &mut Gen) -> Vec<GeneratedSchemaPart> {
		let length = usize::arbitrary(g) % 4;
		(0..length)
			.map(|_| GeneratedSchemaPart::arbitrary(g))
			.collect()
	}

	fn render_schema_parts(parts: &[GeneratedSchemaPart]) -> Vec<String> {
		let mut lines = Vec::new();
		for part in parts {
			match part {
				GeneratedSchemaPart::Line(line) => lines.push(line.clone()),
				GeneratedSchemaPart::OtherTable(name) => {
					lines.extend(table_block_lines(name, "id", &["id"]));
				}
			}
		}
		lines
	}

	#[derive(Debug, Clone)]
	struct GeneratedSeparatedCase {
		prefix: Vec<GeneratedSchemaPart>,
		previous_table: String,
		gap: Vec<String>,
	}

	impl Arbitrary for GeneratedSeparatedCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				prefix: schema_parts(g),
				previous_table: non_replies_table_name(g),
				gap: gap_lines(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedAdjacentCase {
		prefix: Vec<GeneratedSchemaPart>,
		previous_table: String,
	}

	impl Arbitrary for GeneratedAdjacentCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				prefix: schema_parts(g),
				previous_table: non_replies_table_name(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedOnlyRepliesCase {
		leading: Vec<String>,
	}

	impl Arbitrary for GeneratedOnlyRepliesCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let length = usize::arbitrary(g) % 5;
			let leading = (0..length)
				.map(|_| match u8::arbitrary(g) % 4 {
					0 => String::new(),
					1 => "// diesel::table! {".to_owned(),
					2 => "// replies (parent_id, child_id) {".to_owned(),
					_ => format!("// {}", comment_text(g)),
				})
				.collect();
			Self { leading }
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedMissingRepliesCase {
		parts: Vec<GeneratedSchemaPart>,
	}

	impl Arbitrary for GeneratedMissingRepliesCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let length = 1 + usize::arbitrary(g) % 4;
			let mut parts: Vec<GeneratedSchemaPart> = (0..length)
				.map(|_| GeneratedSchemaPart::arbitrary(g))
				.collect();
			if !parts
				.iter()
				.any(|part| matches!(part, GeneratedSchemaPart::OtherTable(_)))
			{
				parts.push(GeneratedSchemaPart::OtherTable(non_replies_table_name(g)));
			}
			Self { parts }
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedCommentBetweenCase {
		previous_table: String,
		before_comment: Vec<String>,
		after_comment: Vec<String>,
	}

	impl Arbitrary for GeneratedCommentBetweenCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let length = |g: &mut Gen| usize::arbitrary(g) % 3;
			Self {
				previous_table: non_replies_table_name(g),
				before_comment: (0..length(g)).map(|_| gap_line(g)).collect(),
				after_comment: (0..length(g)).map(|_| gap_line(g)).collect(),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedTrailingCase {
		prefix: Vec<GeneratedSchemaPart>,
		previous_table: String,
		gap: Vec<String>,
		trailing: Vec<GeneratedSchemaPart>,
	}

	impl Arbitrary for GeneratedTrailingCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				prefix: schema_parts(g),
				previous_table: non_replies_table_name(g),
				gap: gap_lines(g),
				trailing: schema_parts(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedSubstringNameCase {
		substring_table: String,
		before_gap: Vec<String>,
		after_gap: Vec<String>,
	}

	impl Arbitrary for GeneratedSubstringNameCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let suffix = u64::arbitrary(g) % 10_000;
			let substring_table = match u8::arbitrary(g) % 4 {
				0 => format!("replies_{suffix}"),
				1 => format!("my_replies_{suffix}"),
				2 => format!("Replies{suffix}"),
				_ => format!("pre_replies_post_{suffix}"),
			};
			Self {
				substring_table,
				before_gap: gap_lines(g),
				after_gap: gap_lines(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedInlineSeparatedCase {
		previous_table: String,
		gap: Vec<String>,
	}

	impl Arbitrary for GeneratedInlineSeparatedCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				previous_table: non_replies_table_name(g),
				gap: gap_lines(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedInlineAdjacentCase {
		previous_table: String,
	}

	impl Arbitrary for GeneratedInlineAdjacentCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				previous_table: non_replies_table_name(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// The first diesel::table! invocation in schema.rs begins on line 6, so the
	// line immediately above it is line 5.
	#[test]
	fn reports_line_number_and_text_above_first_diesel_table_in_real_schema() {
		assert_eq!(
			line_above_first_diesel_table(&schema_lines()),
			Some((5, "// exact spellings 'everyone' and 'followers_only'."))
		);
	}

	// A schema with no diesel::table! invocation has no preceding line to
	// report.
	#[test]
	fn reports_none_when_no_diesel_table_invocation_exists() {
		let lines = ["// comment", "pub fn main() {}"];
		assert_eq!(line_above_first_diesel_table(&lines), None);
	}

	// If the first diesel::table! invocation is on line 1, there is no line
	// above it.
	#[test]
	fn reports_none_when_first_diesel_table_is_on_line_one() {
		let lines = ["diesel::table! {", "\tposts (id) {", "\t}", "}"];
		assert_eq!(line_above_first_diesel_table(&lines), None);
	}

	// The report refers to the first invocation, not a later one, and ignores
	// commented-out macro text.
	#[test]
	fn reports_line_above_first_diesel_table_not_later_invocations() {
		let lines = [
			"// diesel::table! {",
			"// first line above",
			"diesel::table! {",
			"\tfirst (id) {",
			"\t\tid -> Integer,",
			"\t}",
			"}",
			"// between",
			"diesel::table! {",
			"\tsecond (id) {",
			"\t\tid -> Integer,",
			"\t}",
			"}",
		];
		assert_eq!(
			line_above_first_diesel_table(&lines),
			Some((2, "// first line above"))
		);
	}

	// The line directly above the replies table block in schema.rs is blank.
	#[test]
	fn reports_blank_line_above_replies_table() {
		assert_eq!(line_above_replies_table(&schema_lines()), Some(""));
	}

	// The intervening blank line between posts and replies is reported.
	#[test]
	fn reports_blank_line_between_posts_and_replies_in_real_schema() {
		assert_eq!(
			lines_between_replies_and_preceding_table(&schema_lines()),
			Some(&[""][..])
		);
	}

	// Without a preceding table block, the report is "none".
	#[test]
	fn reports_none_when_replies_has_no_preceding_table() {
		let only_replies = replies_block_lines();
		assert_eq!(
			lines_between_replies_and_preceding_table(&as_refs(&only_replies)),
			None
		);

		let mut leading_comments = vec![
			"// diesel::table! {".to_owned(),
			"// replies (parent_id, child_id) {".to_owned(),
		];
		leading_comments.extend(replies_block_lines());
		assert_eq!(
			lines_between_replies_and_preceding_table(&as_refs(&leading_comments)),
			None
		);
	}

	// With no intervening line, the report is "none".
	#[test]
	fn reports_none_when_replies_immediately_follows_preceding_table() {
		let mut lines = table_block_lines("posts", "id", &["id"]);
		lines.extend(replies_block_lines());
		assert_eq!(
			lines_between_replies_and_preceding_table(&as_refs(&lines)),
			None
		);
	}

	// Blank, comment, and multiple intervening lines are reported exactly.
	#[test]
	fn reports_blank_comment_and_multiple_separating_lines() {
		let gaps: &[&[&str]] = &[
			&[""],
			&["// separating comment"],
			&["", "// first", "// second"],
		];
		for gap in gaps {
			let mut lines = table_block_lines("posts", "id", &["id"]);
			lines.extend(gap.iter().map(|line| (*line).to_owned()));
			lines.extend(replies_block_lines());
			let expected: Vec<&str> = gap.to_vec();
			assert_eq!(
				lines_between_replies_and_preceding_table(&as_refs(&lines)),
				Some(expected.as_slice())
			);
		}
	}

	// Absent replies declarations and substring names like replies_archive do
	// not count as the replies table.
	#[test]
	fn reports_none_when_replies_declaration_is_missing_or_named_differently() {
		let cases = vec![
			table_block_lines("posts", "id", &["id"]),
			{
				let mut lines = table_block_lines("posts", "id", &["id"]);
				lines.extend(table_block_lines("replies_archive", "id", &["id"]));
				lines
			},
			{
				let mut lines = vec!["".to_owned()];
				lines.extend(table_block_lines("my_replies", "id", &["id"]));
				lines
			},
		];
		for lines in cases {
			assert_eq!(
				lines_between_replies_and_preceding_table(&as_refs(&lines)),
				None
			);
		}
	}

	// A commented-out macro line counts as an intervening line rather than a
	// preceding table block.
	#[test]
	fn treats_commented_out_macro_as_an_intervening_line() {
		let mut lines = table_block_lines("posts", "id", &["id"]);
		lines.push("// diesel::table! {".to_owned());
		lines.extend(replies_block_lines());
		assert_eq!(
			lines_between_replies_and_preceding_table(&as_refs(&lines)),
			Some(&["// diesel::table! {"][..])
		);
	}

	// Inline declarations are treated as complete table blocks.
	#[test]
	fn recognises_inline_replies_declaration_after_a_separating_line() {
		let lines = [
			"diesel::table! { posts (id) { id -> Integer, } }",
			"",
			"diesel::table! { replies (parent_id, child_id) { parent_id -> Integer, child_id -> Integer, } }",
		];
		assert_eq!(
			lines_between_replies_and_preceding_table(&lines),
			Some(&[""][..])
		);
	}

	// Generated preceding blocks and non-empty gaps yield exactly the gap
	// lines.
	#[quickcheck]
	fn prop_separated_replies_reports_exact_gap(case: GeneratedSeparatedCase) -> bool {
		let mut lines = render_schema_parts(&case.prefix);
		lines.extend(table_block_lines(&case.previous_table, "id", &["id"]));
		lines.extend(case.gap.iter().cloned());
		lines.extend(replies_block_lines());
		let refs = as_refs(&lines);
		let expected = as_refs(&case.gap);
		lines_between_replies_and_preceding_table(&refs) == Some(expected.as_slice())
	}

	// Adjacent replies blocks with arbitrary non-replies prefixes report
	// "none".
	#[quickcheck]
	fn prop_adjacent_replies_reports_none(case: GeneratedAdjacentCase) -> bool {
		let mut lines = render_schema_parts(&case.prefix);
		lines.extend(table_block_lines(&case.previous_table, "id", &["id"]));
		lines.extend(replies_block_lines());
		lines_between_replies_and_preceding_table(&as_refs(&lines)).is_none()
	}

	// Leading non-table lines do not create a preceding block.
	#[quickcheck]
	fn prop_only_replies_with_leading_non_table_lines_reports_none(
		case: GeneratedOnlyRepliesCase,
	) -> bool {
		let mut lines = case.leading;
		lines.extend(replies_block_lines());
		lines_between_replies_and_preceding_table(&as_refs(&lines)).is_none()
	}

	// Missing or non-matching replies declarations report "none".
	#[quickcheck]
	fn prop_missing_or_nonmatching_replies_reports_none(case: GeneratedMissingRepliesCase) -> bool {
		let lines = render_schema_parts(&case.parts);
		lines_between_replies_and_preceding_table(&as_refs(&lines)).is_none()
	}

	// Commented-out macros between blocks are reported in the gap.
	#[quickcheck]
	fn prop_commented_out_macro_between_blocks_is_reported_in_gap(
		case: GeneratedCommentBetweenCase,
	) -> bool {
		let comment = "// diesel::table! {".to_owned();
		let mut lines = table_block_lines(&case.previous_table, "id", &["id"]);
		lines.extend(case.before_comment.iter().cloned());
		lines.push(comment.clone());
		lines.extend(case.after_comment.iter().cloned());
		lines.extend(replies_block_lines());
		let mut expected_lines = case.before_comment;
		expected_lines.push(comment);
		expected_lines.extend(case.after_comment);
		let expected = as_refs(&expected_lines);
		lines_between_replies_and_preceding_table(&as_refs(&lines)) == Some(expected.as_slice())
	}

	// Table blocks after the replies block do not change the reported gap.
	#[quickcheck]
	fn prop_trailing_tables_after_replies_do_not_change_gap(case: GeneratedTrailingCase) -> bool {
		let mut lines = render_schema_parts(&case.prefix);
		lines.extend(table_block_lines(&case.previous_table, "id", &["id"]));
		lines.extend(case.gap.iter().cloned());
		lines.extend(replies_block_lines());
		lines.extend(render_schema_parts(&case.trailing));
		let expected = as_refs(&case.gap);
		lines_between_replies_and_preceding_table(&as_refs(&lines)) == Some(expected.as_slice())
	}

	// Table names containing "replies" as a substring do not match exactly.
	#[quickcheck]
	fn prop_substring_replies_table_names_do_not_match(case: GeneratedSubstringNameCase) -> bool {
		let mut lines = table_block_lines("posts", "id", &["id"]);
		lines.extend(case.before_gap.iter().cloned());
		lines.extend(table_block_lines(&case.substring_table, "id", &["id"]));
		lines.extend(case.after_gap.iter().cloned());
		lines_between_replies_and_preceding_table(&as_refs(&lines)).is_none()
	}

	// Inline declarations are treated as complete table blocks, so their
	// separating gap is reported exactly.
	#[quickcheck]
	fn prop_inline_separated_replies_reports_exact_gap(case: GeneratedInlineSeparatedCase) -> bool {
		let mut lines = vec![inline_table_line(&case.previous_table)];
		lines.extend(case.gap.iter().cloned());
		lines.push(
			"diesel::table! { replies (parent_id, child_id) { parent_id -> Integer, child_id -> Integer, } }"
				.to_owned(),
		);
		let expected = as_refs(&case.gap);
		lines_between_replies_and_preceding_table(&as_refs(&lines)) == Some(expected.as_slice())
	}

	// Adjacent inline declarations still report "none".
	#[quickcheck]
	fn prop_inline_adjacent_replies_reports_none(case: GeneratedInlineAdjacentCase) -> bool {
		let lines = [
			inline_table_line(&case.previous_table),
			"diesel::table! { replies (parent_id, child_id) { parent_id -> Integer, child_id -> Integer, } }"
				.to_owned(),
		];
		lines_between_replies_and_preceding_table(&as_refs(&lines)).is_none()
	}

	fn post_order_declaration() -> Option<(String, usize, usize, bool)> {
		let lines = schema_lines();
		table_declaration_in_line_range(&lines, 20, 25)
	}

	fn post_order_declaration_matches_schema() -> bool {
		post_order_declaration() == Some(("post_order".to_owned(), 20, 25, false))
	}

	// Identifies the diesel::table! macro spanning lines 20-25 in schema.rs as
	// post_order starting on line 20, and confirms the name does not begin with
	// T.
	#[test]
	fn identifies_post_order_table_macro_spanning_lines_20_to_25() {
		assert_eq!(
			post_order_declaration(),
			Some(("post_order".to_owned(), 20, 25, false))
		);
	}

	fn generated_tweet_id(g: &mut Gen) -> TweetId {
		const BOUNDARIES: [u64; 6] = [
			0,
			1,
			i64::MAX as u64,
			i64::MAX as u64 + 1,
			u64::MAX - 1,
			u64::MAX,
		];
		if bool::arbitrary(g) {
			TweetId::new(
				*g.choose(&BOUNDARIES)
					.expect("boundary tweet id table is non-empty"),
			)
		} else {
			TweetId::new(u64::arbitrary(g))
		}
	}

	#[derive(Debug, Clone)]
	struct DistinctIds(Vec<TweetId>);

	impl Arbitrary for DistinctIds {
		fn arbitrary(g: &mut Gen) -> Self {
			const LENGTHS: [usize; 7] = [0, 1, 2, 3, 4, 5, 8];
			let length = *g.choose(&LENGTHS).expect("length table is non-empty");
			let mut seen = HashSet::new();
			let mut ids = Vec::with_capacity(length);
			while ids.len() < length {
				let mut id = generated_tweet_id(g);
				while seen.contains(&id.value()) {
					id = TweetId::new(id.value().wrapping_add(1));
				}
				seen.insert(id.value());
				ids.push(id);
			}
			Self(ids)
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct PrependCase {
		existing_newest_first: Vec<TweetId>,
		fresh: TweetId,
	}

	impl Arbitrary for PrependCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let DistinctIds(existing_newest_first) = DistinctIds::arbitrary(g);
			let mut fresh = generated_tweet_id(g);
			while existing_newest_first.contains(&fresh) {
				fresh = TweetId::new(fresh.value().wrapping_add(1));
			}
			Self {
				existing_newest_first,
				fresh,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct TwoFreshCase {
		existing_newest_first: Vec<TweetId>,
		fresh1: TweetId,
		fresh2: TweetId,
	}

	impl Arbitrary for TwoFreshCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let DistinctIds(existing_newest_first) = DistinctIds::arbitrary(g);
			let mut fresh1 = generated_tweet_id(g);
			while existing_newest_first.contains(&fresh1) {
				fresh1 = TweetId::new(fresh1.value().wrapping_add(1));
			}
			let mut fresh2 = generated_tweet_id(g);
			while fresh2 == fresh1 || existing_newest_first.contains(&fresh2) {
				fresh2 = TweetId::new(fresh2.value().wrapping_add(1));
			}
			Self {
				existing_newest_first,
				fresh1,
				fresh2,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn in_memory_post_order_store() -> Option<SqlitePostOrderStore> {
		Database::open(":memory:")
			.ok()
			.map(|database| SqlitePostOrderStore::from_database(Arc::new(database)))
	}

	fn records_reverse_publication_order(ids: &[TweetId]) -> bool {
		let Some(store) = in_memory_post_order_store() else {
			return false;
		};
		for id in ids {
			if store.record_publication(*id) != Ok(()) {
				return false;
			}
		}
		let expected: Vec<TweetId> = ids.iter().rev().copied().collect();
		store.load_newest_first() == Ok(expected)
	}

	fn records_fresh_prepend(existing_newest_first: &[TweetId], fresh: TweetId) -> bool {
		let Some(store) = in_memory_post_order_store() else {
			return false;
		};
		for id in existing_newest_first.iter().rev() {
			if store.record_publication(*id) != Ok(()) {
				return false;
			}
		}
		if store.load_newest_first() != Ok(existing_newest_first.to_vec()) {
			return false;
		}
		if store.record_publication(fresh) != Ok(()) {
			return false;
		}
		let mut expected = Vec::with_capacity(existing_newest_first.len() + 1);
		expected.push(fresh);
		expected.extend_from_slice(existing_newest_first);
		store.load_newest_first() == Ok(expected)
	}

	fn records_two_fresh_prepends(
		existing_newest_first: &[TweetId],
		fresh1: TweetId,
		fresh2: TweetId,
	) -> bool {
		let Some(store) = in_memory_post_order_store() else {
			return false;
		};
		for id in existing_newest_first.iter().rev() {
			if store.record_publication(*id) != Ok(()) {
				return false;
			}
		}
		if store.load_newest_first() != Ok(existing_newest_first.to_vec()) {
			return false;
		}
		if store.record_publication(fresh1) != Ok(()) {
			return false;
		}
		let mut after_first = Vec::with_capacity(existing_newest_first.len() + 1);
		after_first.push(fresh1);
		after_first.extend_from_slice(existing_newest_first);
		if store.load_newest_first() != Ok(after_first.clone()) {
			return false;
		}
		if store.record_publication(fresh2) != Ok(()) {
			return false;
		}
		let mut after_second = Vec::with_capacity(existing_newest_first.len() + 2);
		after_second.push(fresh2);
		after_second.extend(after_first);
		store.load_newest_first() == Ok(after_second)
	}

	// Mirrors ImplProofs.post-order-table-matches-newest-first-persistence: the
	// diesel::table! macro spanning schema.rs lines 20-25 declares post_order
	// (starting on line 20, not T-prefixed), and its table persists arbitrary
	// unique publications in the spec's newest-first order.
	#[quickcheck]
	fn prop_post_order_table_matches_newest_first_persistence(ids: DistinctIds) -> bool {
		post_order_declaration_matches_schema() && records_reverse_publication_order(&ids.0)
	}

	// Mirrors ImplProofs.post-order-table-fresh-publication-matches-newest-first:
	// the identified post_order table is the storage counterpart of the spec's
	// World.newest-first, and recording a fresh post ID prepends it while
	// preserving the existing newest-first list.
	#[quickcheck]
	fn prop_post_order_table_fresh_publication_prepends_newest_first(case: PrependCase) -> bool {
		post_order_declaration_matches_schema()
			&& records_fresh_prepend(&case.existing_newest_first, case.fresh)
	}

	// Mirrors ImplProofs.post-order-table-two-fresh-publications-match-newest-first:
	// recording two fresh post IDs into the identified post_order table prepends
	// both in order (`[fresh2, fresh1] ++ old`) and preserves the existing
	// newest-first list.
	#[quickcheck]
	fn prop_post_order_table_two_fresh_publications_prepend_newest_first(
		case: TwoFreshCase,
	) -> bool {
		post_order_declaration_matches_schema()
			&& records_two_fresh_prepends(&case.existing_newest_first, case.fresh1, case.fresh2)
	}

	fn arbitrary_schema_line(g: &mut Gen) -> String {
		if bool::arbitrary(g) {
			gap_line(g)
		} else {
			format!("// {}", comment_text(g))
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedPostsFieldPrefixCase {
		prefix: Vec<String>,
	}

	impl Arbitrary for GeneratedPostsFieldPrefixCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				prefix: (0..35).map(|_| arbitrary_schema_line(g)).collect(),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.real-schema-lines-36-to-40-match-spec-post-fields:
	// lines 36-40 in schema.rs are the visibility, status, and parent columns
	// of the posts table followed by its closing braces.
	#[test]
	fn reports_exact_contents_of_lines_36_to_40_in_real_schema() {
		assert_eq!(
			schema_lines_in_range(&schema_lines(), 36, 40),
			Some(&posts_field_lines()[..])
		);
	}

	// Mirrors ImplProofs.posts-field-lines-range-cases: requesting a subrange
	// of the posts field lines returns those exact lines, while zero-based,
	// inverted, and out-of-bounds ranges are rejected.
	#[test]
	fn reports_requested_posts_field_range_and_rejects_invalid_bounds() {
		let lines = posts_field_lines();
		assert_eq!(schema_lines_in_range(&lines, 2, 3), Some(&lines[1..3]));
		assert_eq!(schema_lines_in_range(&lines, 0, 3), None);
		assert_eq!(schema_lines_in_range(&lines, 3, 2), None);
		assert_eq!(schema_lines_in_range(&lines, 2, 6), None);
	}

	// Mirrors ImplProofs.schema-line-range-36-to-40-matches-spec-post-fields:
	// regardless of the contents of the first 35 lines, lines 36-40 are the
	// posts visibility, status, and parent field lines and closing braces.
	#[quickcheck]
	fn prop_lines_36_to_40_report_exact_posts_field_contents(
		case: GeneratedPostsFieldPrefixCase,
	) -> bool {
		let mut lines = case.prefix;
		lines.extend(posts_field_lines().map(str::to_owned));
		let expected = posts_field_lines();
		schema_lines_in_range(&as_refs(&lines), 36, 40) == Some(&expected[..])
	}

	// Mirrors ImplProofs.schema-line-range-36-to-36-matches-spec-visibility:
	// line 36 reports only the posts visibility column line even with arbitrary
	// preceding schema content.
	#[quickcheck]
	fn prop_line_36_reports_posts_visibility_field(case: GeneratedPostsFieldPrefixCase) -> bool {
		let mut lines = case.prefix;
		lines.extend(posts_field_lines().map(str::to_owned));
		let expected = posts_field_lines();
		schema_lines_in_range(&as_refs(&lines), 36, 36) == Some(&expected[..1])
	}

	// Mirrors ImplProofs.schema-line-range-invalid-bounds-return-none:
	// zero-based, inverted, and past-the-end ranges return None even when the
	// posts field lines are present at lines 36-40.
	#[quickcheck]
	fn prop_lines_36_to_40_reject_invalid_bounds(case: GeneratedPostsFieldPrefixCase) -> bool {
		let mut lines = case.prefix;
		lines.extend(posts_field_lines().map(str::to_owned));
		let refs = as_refs(&lines);
		schema_lines_in_range(&refs, 0, 40).is_none()
			&& schema_lines_in_range(&refs, 40, 36).is_none()
			&& schema_lines_in_range(&refs, 36, 41).is_none()
	}

	fn blank_string(g: &mut Gen) -> String {
		const BLANKS: [char; 2] = [' ', '\t'];
		let length = usize::arbitrary(g) % 7;
		(0..length)
			.map(|_| *g.choose(&BLANKS).expect("blank alphabet is non-empty"))
			.collect()
	}

	fn line_fragment(g: &mut Gen) -> String {
		const CHARS: &[char] = &[
			'a', 'b', '1', ' ', '_', '.', ',', ':', '-', '(', ')', '{', '}', '/',
		];
		let length = usize::arbitrary(g) % 12;
		(0..length)
			.map(|_| *g.choose(CHARS).expect("fragment alphabet is non-empty"))
			.collect()
	}

	fn prefix_lines(g: &mut Gen) -> Vec<String> {
		let length = usize::arbitrary(g) % 5;
		(0..length).map(|_| line_fragment(g)).collect()
	}

	#[derive(Debug, Clone)]
	struct GeneratedPostsLineCase {
		prefix: Vec<String>,
		indent: String,
		between: String,
		continuation: String,
	}

	impl Arbitrary for GeneratedPostsLineCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				prefix: prefix_lines(g),
				indent: blank_string(g),
				between: blank_string(g),
				continuation: line_fragment(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedPostsWithoutParenCase {
		prefix: Vec<String>,
		indent: String,
		trailing: String,
	}

	impl Arbitrary for GeneratedPostsWithoutParenCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				prefix: prefix_lines(g),
				indent: blank_string(g),
				trailing: blank_string(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedBlankBeforeParenCase {
		prefix: Vec<String>,
		indent: String,
		between: String,
		continuation: String,
	}

	impl Arbitrary for GeneratedBlankBeforeParenCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				prefix: prefix_lines(g),
				indent: blank_string(g),
				between: blank_string(g),
				continuation: line_fragment(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.real-schema-line-32-identifier-matches-spec-post:
	// line 32 of schema.rs introduces the posts table storing spec Post rows,
	// and the text before its first `(` is the `posts` identifier.
	#[test]
	fn reports_posts_identifier_on_line_32_of_real_schema() {
		assert_eq!(
			identifier_before_first_paren_on_line(&schema_lines(), 32),
			Some("posts".to_owned())
		);
	}

	// Mirrors ImplProofs.schema-identifier-validation-edge-cases-match-spec-post:
	// absent line numbers, schema lines without `(`, a blank prefix before `(`,
	// and an empty schema all report no identifier.
	#[test]
	fn reports_none_for_absent_lines_and_lines_without_identifier_before_paren() {
		let lines = ["diesel::table! {", "\tposts (id) {", "}", "}"];
		assert_eq!(identifier_before_first_paren_on_line(&lines, 0), None);
		assert_eq!(identifier_before_first_paren_on_line(&lines, 5), None);
		assert_eq!(identifier_before_first_paren_on_line(&lines, 1), None);

		let blank_before_paren = ["\t (id) {"];
		assert_eq!(
			identifier_before_first_paren_on_line(&blank_before_paren, 1),
			None
		);

		let empty: [&str; 0] = [];
		assert_eq!(identifier_before_first_paren_on_line(&empty, 1), None);
	}

	// Mirrors ImplProofs.posts-line-identifier-matches-spec-post: the schema
	// line introducing the posts table for arbitrary spec Post field values
	// reports `posts` after trimming spaces and tabs, at any line offset, even
	// when the continuation after the first `(` contains arbitrary text or
	// parentheses.
	#[quickcheck]
	fn prop_posts_line_identifier_trims_whitespace_and_ignores_continuation(
		case: GeneratedPostsLineCase,
	) -> bool {
		let GeneratedPostsLineCase {
			mut prefix,
			indent,
			between,
			continuation,
		} = case;
		let line_number = prefix.len() + 1;
		prefix.push(format!("{indent}posts{between}(id) {{ // {continuation}"));
		let refs = as_refs(&prefix);
		identifier_before_first_paren_on_line(&refs, line_number) == Some("posts".to_owned())
	}

	// Mirrors ImplProofs.posts-line-without-open-paren-reports-none: a posts
	// schema line with arbitrary surrounding spaces and tabs but no `(` reports
	// no identifier at any line offset.
	#[quickcheck]
	fn prop_posts_line_without_open_paren_reports_none(
		case: GeneratedPostsWithoutParenCase,
	) -> bool {
		let GeneratedPostsWithoutParenCase {
			mut prefix,
			indent,
			trailing,
		} = case;
		let line_number = prefix.len() + 1;
		prefix.push(format!("{indent}posts{trailing}"));
		let refs = as_refs(&prefix);
		identifier_before_first_paren_on_line(&refs, line_number).is_none()
	}

	// Mirrors ImplProofs.blank-before-paren-reports-none: a schema line with
	// only spaces and tabs before the first `(` reports no identifier at any
	// line offset, regardless of the continuation after `(`.
	#[quickcheck]
	fn prop_blank_prefix_before_paren_reports_none(case: GeneratedBlankBeforeParenCase) -> bool {
		let GeneratedBlankBeforeParenCase {
			mut prefix,
			indent,
			between,
			continuation,
		} = case;
		let line_number = prefix.len() + 1;
		prefix.push(format!("{indent}{between}(id) {{ // {continuation}"));
		let refs = as_refs(&prefix);
		identifier_before_first_paren_on_line(&refs, line_number).is_none()
	}

	// Mirrors ImplProofs.real-schema-line-31-verbatim-matches-spec-post:
	// line 31 of schema.rs is the exact `diesel::table! {` header opening the
	// Diesel storage table for spec Post records (spec/Twitter.agda:47-56).
	#[test]
	fn reports_exact_verbatim_text_of_line_31_in_real_schema() {
		assert_eq!(
			schema_line_verbatim(&schema_lines(), 31),
			Some("diesel::table! {")
		);
	}

	// Mirrors ImplProofs.schema-line-verbatim-concrete-lines-match-spec-post:
	// reporting an existing line preserves its exact text, while zero and
	// past-the-end line numbers report none.
	#[test]
	fn reports_verbatim_sample_lines_and_rejects_absent_line_numbers() {
		let lines = ["first", "diesel::table! {", "\tposts (id) {"];
		assert_eq!(schema_line_verbatim(&lines, 1), Some("first"));
		assert_eq!(schema_line_verbatim(&lines, 2), Some("diesel::table! {"));
		assert_eq!(schema_line_verbatim(&lines, 3), Some("\tposts (id) {"));
		assert_eq!(schema_line_verbatim(&lines, 0), None);
		assert_eq!(schema_line_verbatim(&lines, 4), None);
	}

	fn verbatim_line_chars(g: &mut Gen) -> String {
		const CHARS: &[char] = &[
			'a', 'b', 'Z', '0', ' ', '\t', '_', '.', ',', ':', '-', '(', ')', '{', '}', '/', '!',
			'"', '\'',
		];
		let length = usize::arbitrary(g) % 16;
		(0..length)
			.map(|_| *g.choose(CHARS).expect("verbatim alphabet is non-empty"))
			.collect()
	}

	#[derive(Debug, Clone)]
	struct GeneratedVerbatimLineCase {
		prefix: Vec<String>,
		line: String,
	}

	impl Arbitrary for GeneratedVerbatimLineCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let prefix_len = usize::arbitrary(g) % 5;
			Self {
				prefix: (0..prefix_len).map(|_| arbitrary_schema_line(g)).collect(),
				line: verbatim_line_chars(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.schema-line-verbatim-preserves-spec-post-table:
	// reporting an arbitrary 1-based schema line preserves every character,
	// including indentation and punctuation, for spec Post table storage.
	#[quickcheck]
	fn prop_schema_line_verbatim_preserves_characters(case: GeneratedVerbatimLineCase) -> bool {
		let mut lines = case.prefix;
		let line_number = lines.len() + 1;
		lines.push(case.line.clone());
		let refs = as_refs(&lines);
		schema_line_verbatim(&refs, line_number) == Some(case.line.as_str())
	}

	// Mirrors ImplProofs.schema-line-verbatim-rejects-absent-lines: zero and
	// past-the-end line numbers report no schema line for arbitrary prefixes.
	#[quickcheck]
	fn prop_schema_line_verbatim_rejects_absent_lines(prefix: Vec<String>) -> bool {
		let refs = as_refs(&prefix);
		schema_line_verbatim(&refs, 0).is_none()
			&& schema_line_verbatim(&refs, prefix.len() + 1).is_none()
	}

	// Mirrors ImplProofs.real-schema-line-32-verbatim-matches-spec-post:
	// line 32 of schema.rs is the exact `\tposts (id) {` line introducing the
	// Diesel storage table for spec Post records (spec/Twitter.agda:47-56).
	#[test]
	fn reports_exact_verbatim_text_of_line_32_in_real_schema() {
		assert_eq!(
			schema_line_32_verbatim(&schema_lines()),
			Some("\tposts (id) {")
		);
	}

	// Mirrors ImplProofs.real-schema-line-32-absent-before-32-lines:
	// a schema with only 31 lines has no line 32.
	#[test]
	fn reports_no_line_32_when_schema_has_only_31_lines() {
		let lines = schema_lines();
		assert_eq!(schema_line_32_verbatim(&lines[..31]), None);
	}

	#[derive(Debug, Clone)]
	struct GeneratedLine32Case {
		prefix: Vec<String>,
		line: String,
	}

	impl Arbitrary for GeneratedLine32Case {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				prefix: (0..31).map(|_| arbitrary_schema_line(g)).collect(),
				line: verbatim_line_chars(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.schema-line-32-verbatim-preserves-spec-post-table:
	// for any 31-line prefix, reporting line 32 preserves the exact line,
	// including indentation and punctuation, for spec Post table storage.
	#[quickcheck]
	fn prop_schema_line_32_verbatim_preserves_exact_line(case: GeneratedLine32Case) -> bool {
		let mut lines = case.prefix;
		lines.push(case.line.clone());
		let refs = as_refs(&lines);
		schema_line_32_verbatim(&refs) == Some(case.line.as_str())
	}

	#[derive(Debug, Clone)]
	struct GeneratedShortSchemaCase(Vec<String>);

	impl Arbitrary for GeneratedShortSchemaCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self((0..31).map(|_| arbitrary_schema_line(g)).collect())
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.schema-line-32-rejects-short-schema: a schema of 31
	// lines has no line 32 for spec Post table storage.
	#[quickcheck]
	fn prop_schema_line_32_rejects_short_schema(case: GeneratedShortSchemaCase) -> bool {
		let refs = as_refs(&case.0);
		schema_line_32_verbatim(&refs).is_none()
	}

	// Mirrors ImplProofs.real-schema-line-33-verbatim-matches-spec-post-id:
	// line 33 of schema.rs declares the posts table's `id` column, which keys
	// spec Post rows addressed by `World.post-at` (spec/Twitter.agda:68).
	#[test]
	fn reports_exact_verbatim_text_of_line_33_in_real_schema() {
		assert_eq!(
			schema_line_33_verbatim(&schema_lines()),
			Some("\t\tid -> Integer,")
		);
	}

	// Mirrors ImplProofs.real-schema-line-33-absent-before-33-lines:
	// a schema with only 32 lines has no line 33.
	#[test]
	fn reports_no_line_33_when_schema_has_only_32_lines() {
		let lines = schema_lines();
		assert_eq!(schema_line_33_verbatim(&lines[..32]), None);
	}

	#[derive(Debug, Clone)]
	struct GeneratedLine33Case {
		prefix: Vec<String>,
		line: String,
	}

	impl Arbitrary for GeneratedLine33Case {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				prefix: (0..32).map(|_| arbitrary_schema_line(g)).collect(),
				line: verbatim_line_chars(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.schema-line-33-verbatim-preserves-spec-post-id-table:
	// for any 32-line prefix, reporting line 33 preserves the exact line,
	// including indentation and punctuation, for the posts id column.
	#[quickcheck]
	fn prop_schema_line_33_verbatim_preserves_exact_line(case: GeneratedLine33Case) -> bool {
		let mut lines = case.prefix;
		lines.push(case.line.clone());
		let refs = as_refs(&lines);
		schema_line_33_verbatim(&refs) == Some(case.line.as_str())
	}

	#[derive(Debug, Clone)]
	struct GeneratedShortSchema33Case(Vec<String>);

	impl Arbitrary for GeneratedShortSchema33Case {
		fn arbitrary(g: &mut Gen) -> Self {
			Self((0..32).map(|_| arbitrary_schema_line(g)).collect())
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.schema-line-33-rejects-short-schema: a schema of 32
	// lines has no line 33 for the posts id column.
	#[quickcheck]
	fn prop_schema_line_33_rejects_short_schema(case: GeneratedShortSchema33Case) -> bool {
		let refs = as_refs(&case.0);
		schema_line_33_verbatim(&refs).is_none()
	}

	fn actual_schema_file_facts() -> SchemaFileFacts {
		let path = Path::new(env!("CARGO_MANIFEST_DIR"))
			.join("src")
			.join("schema.rs");
		let link_metadata =
			std::fs::symlink_metadata(&path).expect("schema.rs metadata must be readable");
		let metadata = std::fs::metadata(&path).expect("schema.rs metadata must be readable");
		SchemaFileFacts {
			exists: true,
			is_regular_file: link_metadata.is_file() && metadata.is_file(),
			is_readable: std::fs::File::open(&path).is_ok(),
			is_symlink: link_metadata.file_type().is_symlink(),
			is_directory: link_metadata.is_dir() || metadata.is_dir(),
		}
	}

	impl Arbitrary for SchemaFileFacts {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				exists: bool::arbitrary(g),
				is_regular_file: bool::arbitrary(g),
				is_readable: bool::arbitrary(g),
				is_symlink: bool::arbitrary(g),
				is_directory: bool::arbitrary(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn expected_schema_file_confirmation(facts: SchemaFileFacts) -> bool {
		facts.exists
			&& facts.is_regular_file
			&& facts.is_readable
			&& !facts.is_symlink
			&& !facts.is_directory
	}

	// Mirrors ImplProofs.real-schema-file-confirmed-matches-spec-post-table:
	// the real schema.rs is an existing regular readable non-symlink,
	// non-directory file storing the spec Post table.
	#[test]
	fn confirms_real_schema_file_exists_regular_and_readable() {
		let facts = actual_schema_file_facts();
		assert_eq!(
			facts,
			SchemaFileFacts {
				exists: true,
				is_regular_file: true,
				is_readable: true,
				is_symlink: false,
				is_directory: false,
			}
		);
		assert!(schema_file_is_regular_readable(facts));
	}

	// Mirrors ImplProofs.schema-file-rejected-facts-match-spec-post-table:
	// missing, unreadable, symlink, and directory facts are not confirmed.
	#[test]
	fn rejects_missing_unreadable_symlink_and_directory_facts() {
		let rejected = [
			SchemaFileFacts {
				exists: false,
				is_regular_file: true,
				is_readable: true,
				is_symlink: false,
				is_directory: false,
			},
			SchemaFileFacts {
				exists: true,
				is_regular_file: true,
				is_readable: false,
				is_symlink: false,
				is_directory: false,
			},
			SchemaFileFacts {
				exists: true,
				is_regular_file: true,
				is_readable: true,
				is_symlink: true,
				is_directory: false,
			},
			SchemaFileFacts {
				exists: true,
				is_regular_file: true,
				is_readable: true,
				is_symlink: false,
				is_directory: true,
			},
		];
		for facts in rejected {
			assert!(!schema_file_is_regular_readable(facts));
		}
	}

	// Mirrors ImplProofs.schema-file-confirmation-matches-spec-post-table:
	// confirmation holds exactly when all required file facts hold for the
	// schema source storing spec Post records.
	#[quickcheck]
	fn prop_schema_file_confirmation_matches_facts(facts: SchemaFileFacts) -> bool {
		schema_file_is_regular_readable(facts) == expected_schema_file_confirmation(facts)
	}

	// Mirrors ImplProofs.schema-file-confirmation-requires-exists: absent
	// schema source facts are never confirmed for spec Post table storage.
	#[quickcheck]
	fn prop_schema_file_confirmation_requires_exists(facts: SchemaFileFacts) -> bool {
		facts.exists || !schema_file_is_regular_readable(facts)
	}

	// Mirrors ImplProofs.schema-file-confirmation-requires-regular:
	// non-regular schema source facts are never confirmed for spec Post table
	// storage.
	#[quickcheck]
	fn prop_schema_file_confirmation_requires_regular(facts: SchemaFileFacts) -> bool {
		facts.is_regular_file || !schema_file_is_regular_readable(facts)
	}

	const EXACT_SCHEMA_PATH: &str =
		"/home/u3836/git/formal-twitter.git/maki-loop-8/backend/src/schema.rs";

	// Checks the task's exact absolute path reports the schema source present
	// and not missing.
	#[test]
	fn reports_exact_absolute_schema_path_present_and_not_missing() {
		let path = Path::new(EXACT_SCHEMA_PATH);
		assert!(path.is_file(), "exact schema path must be a regular file");
		assert!(schema_file_exists_at(path));
		assert!(!schema_file_is_missing_at(path));
	}

	// Reports an absent absolute schema path as missing.
	#[test]
	fn reports_absent_absolute_schema_path_as_missing() {
		let path = Path::new(
			"/home/u3836/git/formal-twitter.git/maki-loop-8/backend/src/schema-missing.rs",
		);
		assert!(!schema_file_exists_at(path));
		assert!(schema_file_is_missing_at(path));
	}

	fn actual_schema_read_permission_facts() -> SchemaReadPermissionFacts {
		use std::os::unix::fs::PermissionsExt;

		let path = Path::new(env!("CARGO_MANIFEST_DIR"))
			.join("src")
			.join("schema.rs");
		let metadata = std::fs::metadata(&path).expect("schema.rs metadata must be readable");
		let has_read_permission = metadata.permissions().mode() & 0o444 != 0;
		let opened = std::fs::File::open(&path);
		let opens_for_reading = opened.is_ok();
		let reads_without_error = opened.is_ok_and(|mut file| {
			let mut contents = Vec::new();
			file.read_to_end(&mut contents).is_ok()
		});
		SchemaReadPermissionFacts {
			has_read_permission,
			opens_for_reading,
			reads_without_error,
		}
	}

	impl Arbitrary for SchemaReadPermissionFacts {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				has_read_permission: bool::arbitrary(g),
				opens_for_reading: bool::arbitrary(g),
				reads_without_error: bool::arbitrary(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn expected_schema_read_permission_confirmation(facts: SchemaReadPermissionFacts) -> bool {
		facts.has_read_permission && facts.opens_for_reading && facts.reads_without_error
	}

	// Mirrors ImplProofs.real-schema-file-read-permission-matches-spec-post-table:
	// the real schema.rs has read permission and opens and reads without errors
	// for the Diesel storage table of spec Post records (spec/Twitter.agda:47-56).
	#[test]
	fn confirms_real_schema_file_has_read_permission_and_opens() {
		let facts = actual_schema_read_permission_facts();
		assert_eq!(
			facts,
			SchemaReadPermissionFacts {
				has_read_permission: true,
				opens_for_reading: true,
				reads_without_error: true,
			}
		);
		assert!(schema_file_has_read_permission_and_opens(facts));
	}

	// Mirrors ImplProofs.schema-read-permission-rejected-facts-match-spec-post-table:
	// facts lacking read permission, an open, or a successful read are not
	// confirmed for spec Post table storage.
	#[test]
	fn rejects_missing_read_permission_or_failed_open_or_read_facts() {
		let rejected = [
			SchemaReadPermissionFacts {
				has_read_permission: false,
				opens_for_reading: true,
				reads_without_error: true,
			},
			SchemaReadPermissionFacts {
				has_read_permission: true,
				opens_for_reading: false,
				reads_without_error: true,
			},
			SchemaReadPermissionFacts {
				has_read_permission: true,
				opens_for_reading: true,
				reads_without_error: false,
			},
		];
		for facts in rejected {
			assert!(!schema_file_has_read_permission_and_opens(facts));
		}
	}

	// Mirrors ImplProofs.schema-read-permission-confirmation-matches-spec-post-table:
	// confirmation holds exactly when read permission, open-for-reading, and
	// error-free reading hold for the schema source storing spec Post records.
	#[quickcheck]
	fn prop_schema_read_permission_confirmation_matches_facts(
		facts: SchemaReadPermissionFacts,
	) -> bool {
		schema_file_has_read_permission_and_opens(facts)
			== expected_schema_read_permission_confirmation(facts)
	}

	// Mirrors ImplProofs.schema-read-permission-confirmation-requires-read-permission:
	// schema source facts without read permission are never confirmed for spec
	// Post table storage.
	#[quickcheck]
	fn prop_schema_read_permission_confirmation_requires_read_permission(
		facts: SchemaReadPermissionFacts,
	) -> bool {
		facts.has_read_permission || !schema_file_has_read_permission_and_opens(facts)
	}

	// Mirrors ImplProofs.schema-read-permission-confirmation-requires-open:
	// schema source facts that do not open for reading are never confirmed for
	// spec Post table storage.
	#[quickcheck]
	fn prop_schema_read_permission_confirmation_requires_open(
		facts: SchemaReadPermissionFacts,
	) -> bool {
		facts.opens_for_reading || !schema_file_has_read_permission_and_opens(facts)
	}

	// Mirrors ImplProofs.schema-read-permission-confirmation-requires-successful-read:
	// schema source facts whose read fails are never confirmed for spec Post
	// table storage.
	#[quickcheck]
	fn prop_schema_read_permission_confirmation_requires_successful_read(
		facts: SchemaReadPermissionFacts,
	) -> bool {
		facts.reads_without_error || !schema_file_has_read_permission_and_opens(facts)
	}

	fn actual_backend_src_directory_facts() -> BackendSrcDirectoryFacts {
		let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
		let metadata =
			std::fs::metadata(&path).expect("backend src directory metadata must be readable");
		BackendSrcDirectoryFacts {
			exists: true,
			is_directory: metadata.is_dir(),
		}
	}

	impl Arbitrary for BackendSrcDirectoryFacts {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				exists: bool::arbitrary(g),
				is_directory: bool::arbitrary(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn expected_backend_src_directory_existence(facts: BackendSrcDirectoryFacts) -> bool {
		facts.exists && facts.is_directory
	}

	// Mirrors ImplProofs.real-backend-src-directory-exists-matches-spec-post-table:
	// the real backend/src directory exists and is a directory holding the
	// Diesel schema source for spec Post records (spec/Twitter.agda:47-56).
	#[test]
	fn confirms_real_backend_src_directory_exists() {
		let facts = actual_backend_src_directory_facts();
		assert_eq!(
			facts,
			BackendSrcDirectoryFacts {
				exists: true,
				is_directory: true,
			}
		);
		assert!(backend_src_directory_exists(facts));
	}

	// Mirrors ImplProofs.backend-src-directory-rejected-facts-match-spec-post-table:
	// missing and non-directory backend source facts are not confirmed for the
	// directory holding spec Post table storage.
	#[test]
	fn rejects_missing_and_non_directory_backend_src_facts() {
		let rejected = [
			BackendSrcDirectoryFacts {
				exists: false,
				is_directory: true,
			},
			BackendSrcDirectoryFacts {
				exists: true,
				is_directory: false,
			},
		];
		for facts in rejected {
			assert!(!backend_src_directory_exists(facts));
		}
	}

	// Mirrors ImplProofs.backend-src-directory-existence-matches-spec-post-table:
	// existence holds exactly when the backend source entry exists and is a
	// directory for spec Post table storage.
	#[quickcheck]
	fn prop_backend_src_directory_existence_matches_facts(facts: BackendSrcDirectoryFacts) -> bool {
		backend_src_directory_exists(facts) == expected_backend_src_directory_existence(facts)
	}

	// Mirrors ImplProofs.backend-src-directory-existence-requires-exists: absent
	// backend source facts are never confirmed for the directory holding spec
	// Post table storage.
	#[quickcheck]
	fn prop_backend_src_directory_existence_requires_exists(
		facts: BackendSrcDirectoryFacts,
	) -> bool {
		facts.exists || !backend_src_directory_exists(facts)
	}

	// Mirrors ImplProofs.backend-src-directory-existence-requires-directory:
	// non-directory backend source facts are never confirmed for the directory
	// holding spec Post table storage.
	#[quickcheck]
	fn prop_backend_src_directory_existence_requires_directory(
		facts: BackendSrcDirectoryFacts,
	) -> bool {
		facts.is_directory || !backend_src_directory_exists(facts)
	}

	fn backend_src_path() -> std::path::PathBuf {
		Path::new(env!("CARGO_MANIFEST_DIR")).join("src")
	}

	fn actual_backend_src_listing_facts() -> BackendSrcListingFacts {
		let entries = list_directory_entry_names(&backend_src_path())
			.expect("backend src directory must be listable");
		BackendSrcListingFacts { entries }
	}

	fn generated_listing_entry(g: &mut Gen) -> String {
		const LOOKALIKES: [&str; 6] = [
			"schema.rs.bak",
			"xschema.rs",
			"schema_rs",
			"schema",
			"accounts.rs",
			"lib.rs",
		];
		if bool::arbitrary(g) {
			"schema.rs".to_owned()
		} else {
			(*g.choose(&LOOKALIKES)
				.expect("listing lookalikes are non-empty"))
			.to_owned()
		}
	}

	fn generated_listing_entries(g: &mut Gen) -> Vec<String> {
		let length = usize::arbitrary(g) % 6;
		(0..length).map(|_| generated_listing_entry(g)).collect()
	}

	impl Arbitrary for BackendSrcListingFacts {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				entries: generated_listing_entries(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedListingSplitCase {
		left: Vec<String>,
		right: Vec<String>,
	}

	impl Arbitrary for GeneratedListingSplitCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				left: generated_listing_entries(g),
				right: generated_listing_entries(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.real-backend-src-listing-contains-schema-rs-matches-spec-post-table:
	// the real backend source directory listing includes an entry named
	// schema.rs, the Diesel schema source storing spec Post records
	// (spec/Twitter.agda:47-56).
	#[test]
	fn lists_backend_src_directory_and_reports_schema_rs_present() {
		let facts = actual_backend_src_listing_facts();
		assert!(facts.entries.iter().any(|entry| entry == "schema.rs"));
		assert!(backend_src_listing_contains_schema_rs(&facts));
	}

	// Mirrors ImplProofs.backend-src-listing-without-schema-rs-matches-spec-post-table:
	// a listing without an exact schema.rs entry is reported absent for the
	// Diesel schema source of spec Post records (spec/Twitter.agda:47-56).
	#[test]
	fn reports_schema_rs_absent_when_listing_lacks_entry() {
		let facts = BackendSrcListingFacts {
			entries: vec![
				"accounts.rs".to_owned(),
				"main.rs".to_owned(),
				"lib.rs".to_owned(),
			],
		};
		assert!(!backend_src_listing_contains_schema_rs(&facts));
	}

	// Mirrors ImplProofs.backend-src-listing-with-schema-rs-matches-spec-post-table:
	// a listing with an exact schema.rs entry is reported present for the
	// Diesel schema source of spec Post records (spec/Twitter.agda:47-56).
	#[test]
	fn reports_schema_rs_present_when_listing_contains_entry() {
		let facts = BackendSrcListingFacts {
			entries: vec![
				"accounts.rs".to_owned(),
				"schema.rs".to_owned(),
				"main.rs".to_owned(),
			],
		};
		assert!(backend_src_listing_contains_schema_rs(&facts));
	}

	// Mirrors ImplProofs.backend-src-listing-schema-rs-iff-member: listing
	// contains schema.rs exactly when an entry equals schema.rs, tying that
	// Diesel schema source presence to spec Post storage (spec/Twitter.agda:47-56).
	#[quickcheck]
	fn prop_backend_src_listing_contains_schema_rs_iff_member(
		facts: BackendSrcListingFacts,
	) -> bool {
		backend_src_listing_contains_schema_rs(&facts)
			== facts.entries.iter().any(|entry| entry == "schema.rs")
	}

	// Mirrors ImplProofs.backend-src-listing-schema-rs-over-split: presence of
	// the schema.rs Diesel schema source for spec Post records over a split
	// listing equals presence in either part (spec/Twitter.agda:47-56).
	#[quickcheck]
	fn prop_backend_src_listing_contains_schema_rs_split_equals_either_part(
		case: GeneratedListingSplitCase,
	) -> bool {
		let combined_entries = [case.left.clone(), case.right.clone()].concat();
		let combined = backend_src_listing_contains_schema_rs(&BackendSrcListingFacts {
			entries: combined_entries,
		});
		let in_either =
			backend_src_listing_contains_schema_rs(&BackendSrcListingFacts { entries: case.left })
				|| backend_src_listing_contains_schema_rs(&BackendSrcListingFacts {
					entries: case.right,
				});
		combined == in_either
	}

	// Mirrors ImplProofs.backend-src-listing-lookalikes-not-reported: any entry
	// name other than exactly schema.rs is not reported as the Diesel schema
	// source for spec Post records (spec/Twitter.agda:47-56).
	#[quickcheck]
	fn prop_backend_src_listing_rejects_lookalike_entry_names(entry: String) -> bool {
		entry == "schema.rs"
			|| !backend_src_listing_contains_schema_rs(&BackendSrcListingFacts {
				entries: vec![entry],
			})
	}
}
