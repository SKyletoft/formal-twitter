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

				formal-twitter = craneLib.buildPackage rec {
					pname = "formal-twitter";
					version = "0.1.0";
					src = ./backend;
					cargoLock = ./backend/Cargo.lock;
					nativeBuildInputs = [ pkgs.pkg-config ];
					buildInputs = [ pkgs.sqlite ];
					# Integration tests look for `../frontend` relative to the
					# source tree; the installed binary looks for `../frontend`
					# relative to `$out/bin`.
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

				# The Agda library in `backend/backend.agda-lib` includes
				# `../spec`, so the proof check needs both directories.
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
					default = formal-twitter;
					proofs = proofsCheck;
				};
				apps.default = {
					type = "app";
					program = "${formal-twitter}/bin/formal-twitter";
				};
			}
		);
}
