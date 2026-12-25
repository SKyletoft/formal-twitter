use serde::ser::SerializeStruct;
use serde::{Serialize, Serializer};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TweetId(u64);

impl TweetId {
	pub fn new(id: u64) -> Self {
		Self(id)
	}

	pub fn value(&self) -> u64 {
		self.0
	}
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TweetSummary {
	pub id: TweetId,
	pub username: String,
	pub text: String,
	pub likes: u64,
	pub replies: Vec<TweetId>,
}

impl TweetSummary {
	pub fn new(
		id: TweetId,
		username: String,
		text: String,
		likes: u64,
		replies: Vec<TweetId>,
	) -> Self {
		Self {
			id,
			username,
			text,
			likes,
			replies,
		}
	}
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TweetEntry {
	Available(TweetSummary),
	Unavailable(TweetId),
}

impl Serialize for TweetId {
	fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
	where
		S: Serializer,
	{
		serializer.collect_str(&self.0)
	}
}

impl Serialize for TweetEntry {
	fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
	where
		S: Serializer,
	{
		match self {
			Self::Available(summary) => summary.serialize(serializer),
			Self::Unavailable(id) => {
				let mut state = serializer.serialize_struct("TweetEntry", 2)?;
				state.serialize_field("id", id)?;
				state.serialize_field("unavailable", &true)?;
				state.end()
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;
	use serde::Deserialize;
	use serde_json::{Value, json};

	use super::{TweetEntry, TweetId, TweetSummary};

	#[derive(Debug, Deserialize)]
	#[serde(deny_unknown_fields)]
	struct DecodedSummary {
		id: String,
		username: String,
		text: String,
		likes: u64,
		replies: Vec<String>,
	}

	fn parse_summary(json: &str) -> DecodedSummary {
		serde_json::from_str(json).expect("summary JSON should decode")
	}

	fn reply_strings(replies: &[TweetId]) -> Vec<String> {
		replies.iter().map(|id| id.value().to_string()).collect()
	}

	fn entry_id(entry: &TweetEntry) -> TweetId {
		match entry {
			TweetEntry::Available(summary) => summary.id,
			TweetEntry::Unavailable(id) => *id,
		}
	}

	impl Arbitrary for TweetId {
		fn arbitrary(g: &mut Gen) -> Self {
			const BOUNDARIES: [u64; 6] = [
				0,
				1,
				9_007_199_254_740_991,
				9_007_199_254_740_992,
				u64::MAX - 1,
				u64::MAX,
			];
			if bool::arbitrary(g) {
				TweetId::new(u64::arbitrary(g))
			} else {
				TweetId::new(*g.choose(&BOUNDARIES).expect("boundary table is non-empty"))
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	impl Arbitrary for TweetSummary {
		fn arbitrary(g: &mut Gen) -> Self {
			TweetSummary::new(
				TweetId::arbitrary(g),
				String::arbitrary(g),
				String::arbitrary(g),
				u64::arbitrary(g),
				Vec::arbitrary(g),
			)
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	impl Arbitrary for TweetEntry {
		fn arbitrary(g: &mut Gen) -> Self {
			if bool::arbitrary(g) {
				TweetEntry::Available(TweetSummary::arbitrary(g))
			} else {
				TweetEntry::Unavailable(TweetId::arbitrary(g))
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[test]
	fn golden_available_summary() {
		let summary = TweetSummary::new(
			TweetId::new(42),
			"alice".to_owned(),
			"hello".to_owned(),
			3,
			vec![TweetId::new(7), TweetId::new(9)],
		);

		assert_eq!(
			serde_json::to_string(&summary).expect("summary should serialize"),
			r#"{"id":"42","username":"alice","text":"hello","likes":3,"replies":["7","9"]}"#
		);
	}

	#[test]
	fn golden_empty_replies() {
		let summary = TweetSummary::new(
			TweetId::new(1),
			"bob".to_owned(),
			String::new(),
			0,
			Vec::new(),
		);

		assert_eq!(
			serde_json::to_string(&summary).expect("summary should serialize"),
			r#"{"id":"1","username":"bob","text":"","likes":0,"replies":[]}"#
		);
	}

	#[test]
	fn golden_unavailable_entry() {
		let entry = TweetEntry::Unavailable(TweetId::new(123));

		assert_eq!(
			serde_json::to_string(&entry).expect("entry should serialize"),
			r#"{"id":"123","unavailable":true}"#
		);
	}

	#[test]
	fn escaping_coverage() {
		let username = "u\"s\\er\n\t\u{0000}é😀".to_owned();
		let text = "q:\" b:\\ nl:\n tab:\t nul:\u{0000} é😀".to_owned();
		let summary = TweetSummary::new(TweetId::new(5), username, text, 1, vec![TweetId::new(6)]);

		assert_eq!(
			serde_json::to_string(&summary).expect("summary should serialize"),
			r#"{"id":"5","username":"u\"s\\er\n\t\u0000é😀","text":"q:\" b:\\ nl:\n tab:\t nul:\u0000 é😀","likes":1,"replies":["6"]}"#
		);
	}

	#[test]
	fn large_ids_are_decimal_strings() {
		let summary = TweetSummary::new(
			TweetId::new(9_007_199_254_740_993),
			"carol".to_owned(),
			"boundary".to_owned(),
			2,
			vec![TweetId::new(u64::MAX), TweetId::new(0)],
		);

		let encoded = serde_json::to_string(&summary).expect("summary should serialize");
		assert_eq!(
			encoded,
			r#"{"id":"9007199254740993","username":"carol","text":"boundary","likes":2,"replies":["18446744073709551615","0"]}"#
		);

		let value: Value = serde_json::from_str(&encoded).expect("summary should decode as JSON");
		assert!(matches!(value["id"], Value::String(_)));
		assert!(matches!(value["replies"][0], Value::String(_)));
		assert_eq!(value["id"], json!("9007199254740993"));
		assert_eq!(value["replies"][0], json!("18446744073709551615"));
	}

	// Mirrors ImplProofs.summary-fields-preserved.
	#[quickcheck]
	fn prop_summary_roundtrip(summary: TweetSummary) -> bool {
		let encoded = serde_json::to_string(&summary).expect("summary should serialize");
		let decoded = parse_summary(&encoded);

		decoded.id == summary.id.value().to_string()
			&& decoded.username == summary.username
			&& decoded.text == summary.text
			&& decoded.likes == summary.likes
			&& decoded.replies == reply_strings(&summary.replies)
	}

	// Mirrors ImplProofs.summary-replies-order-and-length-preserved.
	#[quickcheck]
	fn prop_reply_order_and_length_preserved(summary: TweetSummary) -> bool {
		let encoded = serde_json::to_string(&summary).expect("summary should serialize");
		let decoded = parse_summary(&encoded);
		let decoded_replies: Vec<u64> = decoded
			.replies
			.iter()
			.map(|reply| reply.parse::<u64>().expect("reply id should be decimal"))
			.collect();
		let expected_replies: Vec<u64> = summary.replies.iter().map(TweetId::value).collect();

		decoded_replies == expected_replies && decoded_replies.len() == summary.replies.len()
	}

	// Mirrors ImplProofs.unavailable-entry-only-id-and-marker.
	#[quickcheck]
	fn prop_unavailable_entry_only_id_and_marker(id: TweetId) -> bool {
		let entry = TweetEntry::Unavailable(id);
		let encoded = serde_json::to_string(&entry).expect("entry should serialize");
		let value: Value = serde_json::from_str(&encoded).expect("entry should decode as JSON");

		value == json!({"id": id.value().to_string(), "unavailable": true})
	}

	// Mirrors ImplProofs.entries-retain-ids-and-order.
	#[quickcheck]
	fn prop_entries_retain_ids_and_order(entries: Vec<TweetEntry>) -> bool {
		let encoded = serde_json::to_string(&entries).expect("entries should serialize");
		let value: Value = serde_json::from_str(&encoded).expect("entries should decode as JSON");
		let Some(array) = value.as_array() else {
			return false;
		};
		if array.len() != entries.len() {
			return false;
		}

		entries.iter().zip(array).all(|(entry, value)| {
			let Some(object) = value.as_object() else {
				return false;
			};
			let expected_id = entry_id(entry).value().to_string();
			let id_matches = object.get("id") == Some(&Value::String(expected_id));
			let availability_matches = match entry {
				TweetEntry::Available(_) => object.get("unavailable").is_none(),
				TweetEntry::Unavailable(_) => object.get("unavailable") == Some(&Value::Bool(true)),
			};
			id_matches && availability_matches
		})
	}
}
