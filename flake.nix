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
					pkg-config
					sqlite
					custom-agda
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
					nativeBuildInputs = [ pkgs.pkg-config ];
					buildInputs = [ pkgs.sqlite ];
					# The frontends are compiled into the binary.
					prePatch = ''
						cp -r ${./frontend} ../frontend
					'';
					cargoLock.lockFile = "${src}/Cargo.lock";
					__darwinAllowLocalNetworking = true;
					meta.mainProgram = "formal-twitter";
				};
				# `nix flake check` typechecks the proofs.
				checks.proofs = pkgs.runCommand "formal-twitter-proofs" {
					nativeBuildInputs = [ custom-agda ];
				} ''
					cp -r ${./backend} backend
					cp -r ${./spec} spec
					chmod -R +w backend spec
					cd backend
					LC_ALL=C.UTF-8 agda ImplProofs.agda
					touch $out
				'';
			}
		);
}
