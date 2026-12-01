{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";
    flake-parts.url = "github:hercules-ci/flake-parts";
  };

  outputs =
    { self, flake-parts, ... }@inputs:
    flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [ "x86_64-linux" ];
      perSystem =
        { pkgs, self', ... }:
        let
          coqPackages = pkgs.coqPackages_9_1;
        in
        {
          packages.default = self'.packages.semantics;
          packages.semantics = coqPackages.mkCoqDerivation {
            namePrefix = [ ];
            pname = "semantics";
            version = "0.1.0";
            src = self;
            propagatedBuildInputs = with coqPackages; [
              stdlib
              paco
            ];
            useDune = true;
          };
          devShells.default = pkgs.mkShell {
            name = "rocq-dev";
            inputsFrom = [ self'.packages.semantics ];
            packages = with coqPackages; [
              vsrocq-language-server
            ];
          };
        };
    };
}
