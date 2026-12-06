# ErgodicTheory porting notes

The included [ErgodicTheory library](https://github.com/marcmorningstar/lean4-ergodic-theory)
is distributed under Apache-2.0 and was written for Lean and Mathlib v4.36.0.
This project previously used a port for v4.35.0 and now targets v4.36.0 again.

## Birkhoff sum imports

The v4.36.0 build uses Mathlib's Birkhoff sum modules directly. The former
vendor module paths forward to the same Mathlib imports.

The earlier v4.35.0 port used these copies:

- `Vendor/BirkhoffIntegrable.lean` <- `Mathlib/Dynamics/BirkhoffSum/Integrable.lean` (v4.36.0).
  Unchanged apart from a header note.
- `Vendor/BirkhoffMaximal.lean` <- `Mathlib/Dynamics/BirkhoffSum/Maximal.lean` (v4.36.0).
  - Import of `Integrable` redirected to `ErgodicTheory.Vendor.BirkhoffIntegrable`.
  - Added private lemma `birkhoffAverage_const_real` (replacement for Mathlib's
    `birkhoffAverage_const`, which does not exist in v4.35.0); used in
    `lt_birkhoffAverage_iff_lt_birkhoffSum`.
  - In `mul_measureReal_lt_birkhoffAverageSup_le_integral`, the `fun_prop` side goal
    `IntegrableOn (fun x ↦ g x - a) _ μ` is now given explicitly as
    `(hg.sub (integrable_const a)).integrableOn`.

## Changes in library files

- `Ergodic/MaximalErgodic.lean` imports `Mathlib.Dynamics.BirkhoffSum.Maximal` in the current build.
- `Ergodic/Birkhoff.lean`, `Ergodic/Kingman/BlockSqueeze.lean`:
  `QuasiMeasurePreserving.exists_preimage_eq_of_preimage_ae` takes no `Measurable f` argument
  in v4.35.0. The move back to v4.36.0 restores the `hT.measurable` argument.
- `TwoSided/SplittingAngle.lean`: the current v4.36.0 build uses
  `Submodule.isClosed_of_finiteDimensional` in both occurrences.

## Axiom check

`#print axioms` for `ErgodicTheory.oseledets_splitting_angle` and
`ErgodicTheory.oseledets_splitting`: `[propext, Classical.choice, Quot.sound]`.
