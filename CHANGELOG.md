# Changelog

## Unreleased

### Removed

  - Support for Coq 8.19 – 8.20
  - Support for mathcomp 2.4 – 2.5
  - Support for Dune < 3.21

## [v3.6] — 2026-12-07

### Added

  - Explicit support for mathcomp 2.6 and Rocq 9.3

### Removed

  - Support for mathcomp 2.0 — 2.3
  - Support for Coq 8.16 – 8.18

### Changed

  - The implementation of `wbit` (`lsb`, `msb`) is more efficient

## [v3.5] — 2026-07-23

### Added

  - Lemma `wbit_spec` gives a specification of `wbit`.

### Changed

  - The implementation of `mod_pow2` is tail-recursive
  - The implementation of `shiftr_nat` is more efficient

## [v3.4] — 2026-03-10

### Changed

  - Improved compatibility with mathcomp 2.5 regarding extraction to OCaml

## [v3.3] — 2026-03-06

### Changed

  - The performance of `mkword` has been improved as it no longer uses Euclidean division.

### Added

  - Lemma `sub_wordE` relates `sub_word` to `add_word` and `opp_word`.
  - Lemma `mulwE` specifies the `mul_word` operation.
  - Lemmas `urepr_wand`, `urepr_wor`, and `urepr_wxor` specify the `wand`, `wor`
    and `wxor` operations, respectively.
  - Support for mathcomp 2.3 – 2.5, Coq 8.20, and Rocq 9.0 – 9.1

## [v3.2] — 2024-05-31

### Changed

  - The implementation of `lsr` is more efficient

### Added

  - Lemma `urepr_lsr` specifies the `lsr` operation

## [v3.1] — 2024-03-21

### Added

  - Explicit support for mathcomp 2.2 and Coq 8.19

## [v2.3] — 2024-03-21

### Added

  - Explicit support for mathcomp 1.19 and Coq 8.19

## [v3.0] — 2023-11-22

### Added

  - Support for mathcomp 2.0 – 2.1

### Removed

  - Support for mathcomp 1.12 — 1.18
  - Support for Coq 8.12 – 8.15

## [2.2] — 2023-11-21

### Added

  - This CHANGELOG file
  - Explicit support for mathcomp 1.16 – 1.18
