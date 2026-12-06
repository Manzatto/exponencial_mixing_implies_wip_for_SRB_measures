import Mathlib

/-!
# `C^{1+β}` maps and diffeomorphisms of a manifold

Standing setting of Section 4 of the paper: `M` is a compact connected smooth manifold, modelled
on a finite-dimensional real normed space `E` through a model with corners `I`, carrying a smooth
Riemannian metric whose distance is the metric of `M` (Mathlib's `IsRiemannianManifold I M`), and
`T : M → M` is a `C^{1+β}` diffeomorphism.

## `C^{1+β}`

A map `f : M → N` between manifolds is `C^{1+β}` (`IsC1PlusHolder I J β f`) if it is `C¹` and, in
the extended charts of Mathlib's atlases, its derivative is locally `β`-Hölder: for every `x : M`
the chart representative `writtenInExtChartAt I J x f` has a derivative (within `range I`, which is
the whole model space for a boundaryless model) that is `β`-Hölder on a neighbourhood of
`extChartAt I x x` in `range I`.

Since the atlases are `C^∞`-compatible, the condition does not depend on the charts, and on a
compact manifold it is equivalent to the usual definition "the derivative is `β`-Hölder in the
charts of a fixed finite atlas, on compact subdomains" (and to "`x ↦ D_x f` is `β`-Hölder with
respect to the Riemannian distance and parallel transport").
-/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin

section Holder

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- `f : M → N` is `C^{1+β}`: it is `C¹` and its derivative is locally `β`-Hölder in charts.
For every `x`, the derivative of the chart representative `writtenInExtChartAt I J x f`
(taken within `range I`) satisfies `‖Df(a) - Df(b)‖ ≤ C ‖a - b‖^β` for `a, b` in a neighbourhood
of `extChartAt I x x` relative to `range I`. -/
def IsC1PlusHolder (β : ℝ) (f : M → N) : Prop :=
  ContMDiff I J 1 f ∧
    ∀ x : M, ∃ C : ℝ, ∃ U ∈ 𝓝[range I] (extChartAt I x x), ∀ a ∈ U, ∀ b ∈ U,
      ‖fderivWithin ℝ (writtenInExtChartAt I J x f) (range I) a -
          fderivWithin ℝ (writtenInExtChartAt I J x f) (range I) b‖ ≤ C * ‖a - b‖ ^ β

theorem IsC1PlusHolder.contMDiff {β : ℝ} {f : M → N} (h : IsC1PlusHolder I J β f) :
    ContMDiff I J 1 f := h.1

end Holder

section Diffeo

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A `C^{1+β}` diffeomorphism of `M`, `0 < β ≤ 1`: a `C¹` diffeomorphism (Mathlib's
`Diffeomorph I I M M 1`) such that `T` and `T⁻¹` are `C^{1+β}`.  (The regularity of `T⁻¹` follows
from that of `T` by the inverse function theorem; it is recorded for convenience.) -/
structure C1PlusHolderDiffeo (β : ℝ) where
  toDiffeomorph : M ≃ₘ^1⟮I, I⟯ M
  β_pos : 0 < β
  β_le_one : β ≤ 1
  holder : IsC1PlusHolder I I β toDiffeomorph
  holder_symm : IsC1PlusHolder I I β toDiffeomorph.symm

namespace C1PlusHolderDiffeo

variable {I M} {β : ℝ}

instance : CoeFun (C1PlusHolderDiffeo I M β) (fun _ => M → M) := ⟨fun T => T.toDiffeomorph⟩

/-- The underlying homeomorphism, as used in `RenormalisationCLT.Basic`. -/
def toHomeomorph (T : C1PlusHolderDiffeo I M β) : M ≃ₜ M := T.toDiffeomorph.toHomeomorph

@[simp] theorem coe_toHomeomorph (T : C1PlusHolderDiffeo I M β) : ⇑T.toHomeomorph = ⇑T := rfl

end C1PlusHolderDiffeo

end Diffeo

end RenormalisationCLT.Pesin
