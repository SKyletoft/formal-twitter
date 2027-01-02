{
	inputs = {
		nixpkgs.url     = "github:nixos/nixpkgs/nixpkgs-unstable";
		flake-utils.url = "github:numtide/flake-utils";
		crane.url       = "github:ipetkov/crane";
	};

	outputs = { self, nixpkgs, flake-utils, crane }:
		flake-utils.lib.eachDefaultSystem (system:
			let
				pkgs = import nixpkgs { inherit system; };

				craneLib = crane.mkLib pkgs;

				custom-agda = pkgs.agda.withPackages (p: with p; [
					standard-library
				]);

				# Build the cargo dependencies once and share them between the
				# package build (whose check phase runs `cargo test`) and the
				# lint checks below.
				cargoArtifacts = craneLib.buildDepsOnly rec {
					pname = "formal-twitter";
					version = "0.1.0";
					src = ./backend;
					cargoLock = ./backend/Cargo.lock;
					nativeBuildInputs = [ pkgs.pkg-config ];
					buildInputs = [ pkgs.sqlite ];
				};

				formal-twitter = craneLib.buildPackage rec {
					pname = "formal-twitter";
					version = "0.1.0";
					src = ./backend;
					cargoLock = ./backend/Cargo.lock;
					inherit cargoArtifacts;
					nativeBuildInputs = [ pkgs.pkg-config ];
					buildInputs = [ pkgs.sqlite ];
					prePatch = ''
						cp -r ${./frontend} ../frontend
					'';
					postInstall = ''
						mkdir -p $out
						cp -r ${./frontend} $out/frontend
						chmod -R u+w $out/frontend
					'';
					meta.mainProgram = "formal-twitter";
				};

				# Lint checks: AGENTS.md requires clippy to pass without warnings
				# and the tree to be rustfmt-clean. Building the package above
				# already runs `cargo test` (crane's doCheck); these derive the
				# same cargo environment and run the linters instead.
				# The crate embeds the frontend (include_str!) so serving works
				# from any cwd; clippy compiles the crate the same way the
				# package build does, so it needs the same prePatch copy.
				lintClippy = craneLib.cargoClippy rec {
					pname = "formal-twitter";
					version = "0.1.0";
					src = ./backend;
					cargoLock = ./backend/Cargo.lock;
					inherit cargoArtifacts;
					cargoClippyExtraArgs = "--all-targets -- -D warnings";
					nativeBuildInputs = [ pkgs.pkg-config ];
					buildInputs = [ pkgs.sqlite ];
					prePatch = ''
						cp -r ${./frontend} ../frontend
					'';
				};

				lintFmt = craneLib.cargoFmt rec {
					pname = "formal-twitter";
					version = "0.1.0";
					src = ./backend;
				};

				proofsSrc = pkgs.lib.fileset.toSource {
					root = ./.;
					fileset = pkgs.lib.fileset.unions [
						./backend/backend.agda-lib
						./backend/ImplProofs.agda
						./spec
					];
				};

				proofsCheck = pkgs.stdenv.mkDerivation {
					pname = "formal-twitter-impl-proofs";
					version = "0.1.0";
					src = proofsSrc;
					nativeBuildInputs = [ custom-agda ];
					dontConfigure = true;
					buildPhase = ''
						runHook preBuild
						export HOME="$TMPDIR"
						export LC_ALL=C.UTF-8
						export LANG=C.UTF-8
						cd backend
						agda ImplProofs.agda
						runHook postBuild
					'';
					installPhase = ''
						runHook preInstall
						mkdir -p "$out"
						touch "$out/proofs-checked"
						runHook postInstall
					'';
				};

				devBuildInputs = with pkgs; [
					cargo
					rustc
					rustfmt
					clippy
					rust-analyzer
					sqlite
					pkg-config
					custom-agda
				];
			in {
				devShells.default = pkgs.mkShell {
					packages = devBuildInputs;
				};
				packages.default = formal-twitter;
				checks = {
					# Building the package runs its tests (crane's doCheck).
					default = formal-twitter;
					clippy = lintClippy;
					fmt = lintFmt;
					proofs = proofsCheck;
				};
				apps.default = {
					type = "app";
					program = "${formal-twitter}/bin/formal-twitter";
				};
			}
		);
}
