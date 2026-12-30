{
	inputs = {
		nixpkgs.url     = "github:nixos/nixpkgs/nixpkgs-unstable";
		flake-utils.url = "github:numtide/flake-utils";
	};

	outputs = { self, nixpkgs, flake-utils }:
		flake-utils.lib.eachDefaultSystem (system:
			let
				pkgs = import nixpkgs { inherit system; };

				custom-agda = pkgs.agda.withPackages (p: with p; [
					standard-library
				]);

				formal-twitter = pkgs.rustPlatform.buildRustPackage rec {
					pname = "formal-twitter";
					version = "0.1.0";
					src = ./backend;
					cargoLock.lockFile = ./backend/Cargo.lock;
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
					'';
					meta.mainProgram = "formal-twitter";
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
				apps.default = {
					type = "app";
					program = "${formal-twitter}/bin/formal-twitter";
				};
			}
		);
}
