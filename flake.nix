{
	inputs = {
		nixpkgs.url     = "github:nixos/nixpkgs/nixpkgs-unstable";
		flake-utils.url = "github:numtide/flake-utils";
	};

	outputs = { self, nixpkgs, flake-utils }:
		flake-utils.lib.eachDefaultSystem(system:
			let
				pkgs = import nixpkgs { inherit system; };

				devBuildInputs = with pkgs; [
					cargo
					rustc
					rustfmt
					clippy
					rust-analyzer
					sqlite
					custom-agda
					# Non-Rust package: runs the frontend wire-format harness
					# frontend/test/wire.test.mjs (node --test).
					nodejs
				];
				custom-agda = pkgs.agda.withPackages (p: with p; [
					standard-library
				]);
			in {
				devShells.default = pkgs.mkShell {
					packages = devBuildInputs;
				};
				packages.default = pkgs.rustPlatform.buildRustPackage rec {
					pname = "formal-twitter";
					version = "0.0.1";
					src = ./backend;
					# Diesel's `sqlite` feature links the system libsqlite3. The
					# build sandbox has no pkg-config, so `libsqlite3-sys` falls
					# back to a bare `-lsqlite3` with no search path; pointing
					# `SQLITE3_LIB_DIR` at the nix sqlite lib makes it emit the
					# matching `-L` (cargo link-search). NB: this nixpkgs' `sqlite`
					# has `bin` as its first/default output, so the shared library
					# must be referenced via `.out`, not the default coercion. The
					# interpolation also pulls the `out` output into the closure.
					SQLITE3_LIB_DIR = "${pkgs.sqlite.out}/lib";
					prePatch = ''
						cp -r ${./frontend} ../frontend
					'';
					cargoLock.lockFile = "${src}/Cargo.lock";
					postInstall = ''
						cp -r ${./frontend} $out/frontend
					'';
				};
			}
		);
}
