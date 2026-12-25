#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct SessionId(u64);

impl SessionId {
	pub fn new(id: u64) -> Self {
		Self(id)
	}

	pub fn value(&self) -> u64 {
		self.0
	}
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionStatus {
	Unused,
	Active(String),
	Revoked,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidSession<A> {
	pub username: String,
	pub account: A,
}

pub trait SessionLookup {
	type Account;

	/// Returns the status of `sid`.
	///
	/// Unknown session IDs must return [`SessionStatus::Unused`], matching
	/// the total `World.session-at` function in `spec/Twitter.agda`.
	fn session_status(&self, sid: SessionId) -> SessionStatus;

	fn account_at(&self, username: &str) -> Option<Self::Account>;
}

pub fn can_have_valid_session<S: SessionLookup>(
	world: &S,
	sid: SessionId,
) -> Option<ValidSession<S::Account>> {
	match world.session_status(sid) {
		SessionStatus::Active(username) => world
			.account_at(&username)
			.map(|account| ValidSession { username, account }),
		SessionStatus::Unused | SessionStatus::Revoked => None,
	}
}

pub fn is_valid_session<S: SessionLookup>(
	world: &S,
	sid: SessionId,
	username: &str,
	account: &S::Account,
) -> bool
where
	S::Account: PartialEq,
{
	matches!(world.session_status(sid), SessionStatus::Active(user) if user == username)
		&& matches!(
			world.account_at(username),
			Some(found) if &found == account
		)
}

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		SessionId, SessionLookup, SessionStatus, ValidSession, can_have_valid_session,
		is_valid_session,
	};

	#[derive(Debug, Clone, PartialEq, Eq)]
	struct TestAccount {
		password: String,
	}

	impl Arbitrary for TestAccount {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				password: String::arbitrary(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct TestWorld {
		known_sid: SessionId,
		query_sid: SessionId,
		status: SessionStatus,
		account_user: String,
		account: Option<TestAccount>,
		query_user: String,
		query_account: TestAccount,
	}

	impl SessionLookup for TestWorld {
		type Account = TestAccount;

		fn session_status(&self, sid: SessionId) -> SessionStatus {
			if sid == self.known_sid {
				self.status.clone()
			} else {
				SessionStatus::Unused
			}
		}

		fn account_at(&self, username: &str) -> Option<TestAccount> {
			if username == self.account_user {
				self.account.clone()
			} else {
				None
			}
		}
	}

	impl Arbitrary for SessionId {
		fn arbitrary(g: &mut Gen) -> Self {
			SessionId::new(u64::arbitrary(g))
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	impl Arbitrary for SessionStatus {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2])
				.expect("status choice table is non-empty")
			{
				0 => SessionStatus::Unused,
				1 => SessionStatus::Active(String::arbitrary(g)),
				_ => SessionStatus::Revoked,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	impl Arbitrary for TestWorld {
		fn arbitrary(g: &mut Gen) -> Self {
			let known_sid = SessionId::arbitrary(g);
			let query_sid = if bool::arbitrary(g) {
				known_sid
			} else {
				SessionId::arbitrary(g)
			};
			let status = SessionStatus::arbitrary(g);
			let account_user = match &status {
				SessionStatus::Active(user) if bool::arbitrary(g) => user.clone(),
				_ => String::arbitrary(g),
			};
			let account = if bool::arbitrary(g) {
				Some(TestAccount::arbitrary(g))
			} else {
				None
			};
			let query_user = if bool::arbitrary(g) {
				account_user.clone()
			} else {
				String::arbitrary(g)
			};
			let query_account = if bool::arbitrary(g) {
				account.clone().unwrap_or_else(|| TestAccount::arbitrary(g))
			} else {
				TestAccount::arbitrary(g)
			};

			Self {
				known_sid,
				query_sid,
				status,
				account_user,
				account,
				query_user,
				query_account,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn test_account(password: &str) -> TestAccount {
		TestAccount {
			password: password.to_owned(),
		}
	}

	fn test_world(status: SessionStatus) -> TestWorld {
		TestWorld {
			known_sid: SessionId::new(1),
			query_sid: SessionId::new(1),
			status,
			account_user: "alice".to_owned(),
			account: Some(test_account("secret")),
			query_user: "alice".to_owned(),
			query_account: test_account("secret"),
		}
	}

	#[test]
	fn unused_session_is_invalid() {
		let world = test_world(SessionStatus::Unused);

		assert_eq!(can_have_valid_session(&world, SessionId::new(1)), None);
		assert!(!is_valid_session(
			&world,
			SessionId::new(1),
			"alice",
			&test_account("secret")
		));
	}

	#[test]
	fn unknown_session_id_is_invalid() {
		let world = test_world(SessionStatus::Active("alice".to_owned()));

		assert_eq!(
			world.session_status(SessionId::new(2)),
			SessionStatus::Unused
		);
		assert_eq!(can_have_valid_session(&world, SessionId::new(2)), None);
		assert!(!is_valid_session(
			&world,
			SessionId::new(2),
			"alice",
			&test_account("secret")
		));
	}

	#[test]
	fn revoked_session_is_invalid() {
		let world = test_world(SessionStatus::Revoked);

		assert_eq!(can_have_valid_session(&world, SessionId::new(1)), None);
		assert!(!is_valid_session(
			&world,
			SessionId::new(1),
			"alice",
			&test_account("secret")
		));
	}

	#[test]
	fn active_session_without_account_is_invalid() {
		let mut world = test_world(SessionStatus::Active("alice".to_owned()));
		world.account = None;

		assert_eq!(can_have_valid_session(&world, SessionId::new(1)), None);
		assert!(!is_valid_session(
			&world,
			SessionId::new(1),
			"alice",
			&test_account("secret")
		));
	}

	#[test]
	fn active_session_whose_owner_has_no_account_is_invalid() {
		let mut world = test_world(SessionStatus::Active("bob".to_owned()));
		world.account_user = "alice".to_owned();

		assert_eq!(can_have_valid_session(&world, SessionId::new(1)), None);
		assert!(!is_valid_session(
			&world,
			SessionId::new(1),
			"bob",
			&test_account("secret")
		));
	}

	#[test]
	fn active_session_with_account_returns_owner() {
		let world = test_world(SessionStatus::Active("alice".to_owned()));

		assert_eq!(
			can_have_valid_session(&world, SessionId::new(1)),
			Some(ValidSession {
				username: "alice".to_owned(),
				account: test_account("secret"),
			})
		);
		assert!(is_valid_session(
			&world,
			SessionId::new(1),
			"alice",
			&test_account("secret")
		));
	}

	#[test]
	fn is_valid_session_requires_exact_username_and_account() {
		let world = test_world(SessionStatus::Active("alice".to_owned()));
		let secret = test_account("secret");

		assert!(is_valid_session(
			&world,
			SessionId::new(1),
			"alice",
			&secret
		));
		assert!(!is_valid_session(
			&world,
			SessionId::new(1),
			"wrong-user",
			&secret
		));
		assert!(!is_valid_session(
			&world,
			SessionId::new(1),
			"alice",
			&test_account("wrong-password")
		));
	}

	// Mirrors ImplProofs.validation-succeeds-iff-active-and-accounted.
	#[quickcheck]
	fn prop_validation_iff_active_and_account(world: TestWorld) -> bool {
		let result = can_have_valid_session(&world, world.query_sid);
		let active_and_accounted = match world.session_status(world.query_sid) {
			SessionStatus::Active(user) => world.account_at(&user).is_some(),
			SessionStatus::Unused | SessionStatus::Revoked => false,
		};

		result.is_some() == active_and_accounted
	}

	// Mirrors ImplProofs.successful-result-returns-active-username.
	#[quickcheck]
	fn prop_success_returns_active_username(world: TestWorld) -> bool {
		match can_have_valid_session(&world, world.query_sid) {
			Some(valid) => {
				let ValidSession { username, account } = valid;
				world.session_status(world.query_sid) == SessionStatus::Active(username.clone())
					&& world.account_at(&username) == Some(account)
			}
			None => true,
		}
	}

	// Mirrors ImplProofs.unused-revoked-missing-account-never-validate.
	#[quickcheck]
	fn prop_unused_revoked_missing_account_never_validate(world: TestWorld) -> bool {
		let result = can_have_valid_session(&world, world.query_sid);
		match world.session_status(world.query_sid) {
			SessionStatus::Unused | SessionStatus::Revoked => result.is_none(),
			SessionStatus::Active(user) => {
				if world.account_at(&user).is_none() {
					result.is_none()
				} else {
					true
				}
			}
		}
	}

	// Mirrors ImplProofs.can-have-agrees-with-is-valid.
	#[quickcheck]
	fn prop_can_have_agrees_with_is_valid(world: TestWorld) -> bool {
		let can_have_matches = match can_have_valid_session(&world, world.query_sid) {
			Some(valid) => {
				valid.username == world.query_user && valid.account == world.query_account
			}
			None => false,
		};
		let direct = is_valid_session(
			&world,
			world.query_sid,
			&world.query_user,
			&world.query_account,
		);

		can_have_matches == direct
	}
}
