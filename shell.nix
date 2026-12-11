{
  coqMaster ? false,
}:

with import <nixpkgs> { };

let
  rocqPackages =
    if coqMaster then
      rocqPackages_9_3.overrideScope (
        self: super: {
          rocq-core = super.rocq-core.override { version = "master"; };
          rocq-elpi = super.rocq-elpi.override { version = "master"; };
          stdlib = super.stdlib.override { version = "master"; };
          hierarchy-builder = super.hierarchy-builder.override { version = "master"; };
          micromega-plugin = super.micromega-plugin.override { version = "master"; };
          mathcomp = super.mathcomp.override { version = "master"; };
        }
      )
    else
      coqPackages_8_19.overrideScope (
        self: super: {
          mathcomp = super.mathcomp.override { version = "2.4.0"; };
        }
      );
in

stdenv.mkDerivation {
  name = "coqword-0.0.0";

  src = null;

  buildInputs = [
    ocaml
    dune
    rocqPackages.stdlib
    rocqPackages.coq
    rocqPackages.mathcomp.algebra
  ];

}
