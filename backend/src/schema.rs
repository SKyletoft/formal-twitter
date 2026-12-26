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

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		line_above_first_diesel_table, line_above_replies_table,
		lines_between_replies_and_preceding_table,
	};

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
}
