with import <nixpkgs> { };

let
  rocqPackages = rocqPackages_9_1;
  mathcomp = rocqPackages.mathcomp.override { version = "2.6.0"; };
in

stdenv.mkDerivation {
  name = "coqword-0.0.0";

  src = null;

  buildInputs = [
    ocaml
    dune
    rocqPackages.rocq-core
    rocqPackages.stdlib
    mathcomp.algebra
  ];

}
