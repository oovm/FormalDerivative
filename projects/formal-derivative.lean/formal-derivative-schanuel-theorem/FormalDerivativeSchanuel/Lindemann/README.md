# Vendored Lindemann–Weierstrass formalization

`AlgebraicPart.lean` and `Basic.lean` are adapted from Yuyang Zhao's Mathlib fork:

- Source: <https://github.com/astrainfinita/mathlib4>
- Commit: `2ec8b0e44647603dc096134c99901892b8105825`
- Path: `Mathlib/NumberTheory/Transcendental/Lindemann/`
- License: Apache 2.0 (copyright headers retained in both files)

Local changes:

- imports point at this package instead of the fork's Mathlib path;
- module-system annotations were removed so the files load in this package;
- `IsFractionRing.exists_sum_smul_eq_zero` was restored locally because it is
  present in the source commit but not in the pinned Mathlib revision.

The specialization to `Real.exp 1` and `Real.exp (Real.sqrt 2)` is in
`../HermiteLindemann.lean`.
