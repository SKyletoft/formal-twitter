//! Ensures every QuickCheck property names an existing theorem in
//! `backend/ImplProofs.agda`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

fn agda_declarations(source: &str) -> BTreeSet<String> {
	let mut names = BTreeSet::new();
	for line in source.lines() {
		if line.is_empty() || line.starts_with(' ') || line.starts_with('\t') {
			continue;
		}
		let line = line.trim_end();
		if let Some(rest) = line.strip_prefix("data ") {
			if let Some(name) = rest.split_whitespace().next() {
				names.insert(name.to_owned());
			}
			continue;
		}
		if let Some(rest) = line.strip_prefix("record ") {
			if let Some(name) = rest.split_whitespace().next() {
				names.insert(name.to_owned());
			}
			continue;
		}
		if let Some((name, _)) = line.split_once(':') {
			let name = name.trim();
			if !name.is_empty()
				&& name
					.chars()
					.all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_' | '\''))
			{
				names.insert(name.to_owned());
			}
		}
	}
	names
}

fn property_block_comment(contents: &str, fn_line: usize) -> String {
	let lines: Vec<&str> = contents.lines().collect();
	let mut comment = String::new();
	let mut index = fn_line + 1;
	while index < lines.len() {
		let line = lines[index];
		if line == "}" {
			break;
		}
		if let Some((_, after_slashes)) = line.split_once("//") {
			comment.push_str(after_slashes);
			comment.push('\n');
		}
		index += 1;
	}
	comment
}

fn referenced_theorems(comment: &str) -> Vec<String> {
	let mut names = Vec::new();
	let mut rest = comment;
	while let Some((_, after)) = rest.split_once("ImplProofs.") {
		let end = after
			.find(|ch: char| !ch.is_ascii_alphanumeric() && !matches!(ch, '-' | '_' | '\''))
			.unwrap_or(after.len());
		if end > 0 {
			names.push(after[..end].to_owned());
		}
		rest = &after[end..];
	}
	names
}

#[test]
fn every_quickcheck_property_has_an_impl_proofs_theorem() {
	let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
	let proofs_path = manifest_dir.join("ImplProofs.agda");
	let proofs_source = fs::read_to_string(&proofs_path).expect("read backend/ImplProofs.agda");
	let declarations = agda_declarations(&proofs_source);
	assert!(
		!declarations.is_empty(),
		"no declarations parsed from ImplProofs.agda"
	);

	let tests_dir = manifest_dir.join("tests");
	let mut test_files = Vec::new();
	collect_rust_files(&tests_dir, &mut test_files);
	test_files.sort();

	let mut checked_properties = 0;
	let mut failures = Vec::new();
	for file in test_files {
		let contents = fs::read_to_string(&file).expect("read test file");
		let lines: Vec<&str> = contents.lines().collect();
		for (index, line) in lines.iter().enumerate() {
			if line.trim() != "#[quickcheck]" {
				continue;
			}
			let fn_line = lines[index + 1..]
				.iter()
				.position(|candidate| candidate.contains("fn "))
				.map(|offset| index + 1 + offset)
				.unwrap_or_else(|| {
					panic!(
						"quickcheck attribute without fn at {}:{}",
						file.display(),
						index + 1
					)
				});
			let fn_name = lines[fn_line]
				.split("fn ")
				.nth(1)
				.and_then(|rest| rest.split(['(', '\n', ' ']).next())
				.unwrap_or("<unknown>")
				.to_owned();
			checked_properties += 1;
			let comment = property_block_comment(&contents, fn_line);
			let referenced = referenced_theorems(&comment);
			if referenced.is_empty() {
				failures.push(format!(
					"{}: {fn_name} has no `Mirrors ImplProofs.<name>` comment",
					file.display()
				));
				continue;
			}
			for theorem in referenced {
				if !declarations.contains(&theorem) {
					failures.push(format!(
						"{}: {fn_name} references missing ImplProofs theorem `{theorem}`",
						file.display()
					));
				}
			}
		}
	}
	assert!(
		checked_properties > 0,
		"no #[quickcheck] properties found in tests"
	);
	assert!(
		failures.is_empty(),
		"proof traceability failures:\n{}",
		failures.join("\n")
	);
}

#[test]
fn every_internal_unit_test_has_an_impl_proofs_theorem() {
	let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
	let proofs_path = manifest_dir.join("ImplProofs.agda");
	let proofs_source = fs::read_to_string(&proofs_path).expect("read backend/ImplProofs.agda");
	let declarations = agda_declarations(&proofs_source);

	let tests_dir = manifest_dir.join("tests");
	let mut test_files = Vec::new();
	collect_rust_files(&tests_dir, &mut test_files);
	test_files.sort();

	let mut checked_tests = 0;
	let mut failures = Vec::new();
	for file in test_files {
		let name = file
			.file_name()
			.and_then(|name| name.to_str())
			.unwrap_or("");
		if name == "network.rs" || name == "proof_traceability.rs" {
			continue;
		}
		let contents = fs::read_to_string(&file).expect("read test file");
		let lines: Vec<&str> = contents.lines().collect();
		for (index, line) in lines.iter().enumerate() {
			if line.trim() != "#[test]" {
				continue;
			}
			let fn_line = lines[index + 1..]
				.iter()
				.position(|candidate| candidate.contains("fn "))
				.map(|offset| index + 1 + offset)
				.unwrap_or_else(|| {
					panic!(
						"test attribute without fn at {}:{}",
						file.display(),
						index + 1
					)
				});
			let fn_name = lines[fn_line]
				.split("fn ")
				.nth(1)
				.and_then(|rest| rest.split(['(', '\n', ' ']).next())
				.unwrap_or("<unknown>")
				.to_owned();
			checked_tests += 1;
			let comment = property_block_comment(&contents, fn_line);
			let referenced = referenced_theorems(&comment);
			if referenced.is_empty() {
				failures.push(format!(
					"{}: {fn_name} has no `Mirrors ImplProofs.<name>` comment",
					file.display()
				));
				continue;
			}
			for theorem in referenced {
				if !declarations.contains(&theorem) {
					failures.push(format!(
						"{}: {fn_name} references missing ImplProofs theorem `{theorem}`",
						file.display()
					));
				}
			}
		}
	}
	assert!(checked_tests > 0, "no internal unit tests found in tests");
	assert!(
		failures.is_empty(),
		"internal unit test traceability failures:\n{}",
		failures.join("\n")
	);
}

fn collect_rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
	let entries = fs::read_dir(dir)
		.unwrap_or_else(|error| panic!("read tests dir {}: {error}", dir.display()));
	for entry in entries {
		let entry = entry.expect("read dir entry");
		let path = entry.path();
		if path.is_dir() {
			collect_rust_files(&path, out);
		} else if path.extension().and_then(|ext| ext.to_str()) == Some("rs") {
			out.push(path);
		}
	}
}
