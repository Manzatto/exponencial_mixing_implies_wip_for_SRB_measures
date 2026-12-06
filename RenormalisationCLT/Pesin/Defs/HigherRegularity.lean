import RenormalisationCLT.Pesin.RegularityReduction

/-! The integer and fractional derivative orders of the smoothness
convention used for the manuscript's manifold maps. -/

open Set Filter Topology Manifold
open scoped ContDiff

namespace RenormalisationCLT.Pesin

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Order `k + α` of regularity, with `0 ≤ α < 1`. At integer orders
this is continuous differentiability to order `k`. At fractional orders
the `k`-th derivative is also locally `α`-Hölder in charts. -/
def IsContMDiffHolder (k : ℕ) (α : ℝ) (f : M → N) : Prop :=
  ContMDiff I J k f ∧ (0 < α →
    ∀ x : M, ∃ C : ℝ, ∃ U ∈ 𝓝[range I] (extChartAt I x x),
      ∀ a ∈ U, ∀ b ∈ U,
        ‖iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f) (range I) a -
          iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f) (range I) b‖ ≤ C * ‖a - b‖ ^ α)

theorem IsContMDiffHolder.contMDiff {k : ℕ} {α : ℝ} {f : M → N}
    (h : IsContMDiffHolder I J k α f) : ContMDiff I J k f := h.1

@[simp] theorem isContMDiffHolder_zero_iff {k : ℕ} {f : M → N} :
    IsContMDiffHolder I J k 0 f ↔ ContMDiff I J k f :=
  ⟨And.left, fun h => ⟨h, fun hp => (lt_irrefl (0 : ℝ) hp).elim⟩⟩

/-- A real regularity exponent uses its integer floor and fractional part. -/
def IsContMDiffReal (s : ℝ) (f : M → N) : Prop :=
  0 ≤ s ∧ IsContMDiffHolder I J ⌊s⌋₊ (s - ⌊s⌋₊) f

theorem IsContMDiffReal.contMDiff {s : ℝ} {f : M → N}
    (h : IsContMDiffReal I J s f) {k : ℕ} (hk : (k : ℝ) ≤ s) :
    ContMDiff I J k f :=
  h.2.1.of_le (by exact_mod_cast (Nat.le_floor hk))

/-- At positive fractional order above one, the new definition agrees
with the first-derivative Hölder convention used by the existing charts. -/
theorem isContMDiffHolder_one_iff [I.Boundaryless] {α : ℝ} {f : M → N}
    (hα : 0 < α) : IsContMDiffHolder I J 1 α f ↔ IsC1PlusHolder I J α f := by
  have hNorm (g : E → E') (a b : E) :
      ‖iteratedFDeriv ℝ 1 g a - iteratedFDeriv ℝ 1 g b‖ =
        ‖fderiv ℝ g a - fderiv ℝ g b‖ := by
    let e := continuousMultilinearCurryFin1 ℝ E E'
    have hDeriv (z : E) : e (iteratedFDeriv ℝ 1 g z) = fderiv ℝ g z := by
      ext v
      simp [e]
    rw [← e.norm_map, map_sub, hDeriv, hDeriv]
  unfold IsContMDiffHolder IsC1PlusHolder
  simp only [Nat.cast_one, I.range_eq_univ, iteratedFDerivWithin_univ, fderivWithin_univ,
    hNorm]
  exact and_congr_right fun _ => ⟨fun h => h hα, fun h _ => h⟩

section Diffeomorphisms

variable {I} [I.Boundaryless] [IsManifold I ∞ M]

/-- A diffeomorphism of real regularity `s ≥ 2` has an admissible order-one
Hölder representative with the same underlying homeomorphism. -/
def C1PlusHolderDiffeo.ofContMDiffReal {s : ℝ}
    (T : M ≃ₘ^1⟮I, I⟯ M) (hs : 2 ≤ s)
    (hT : IsContMDiffReal I I s T) (hInv : IsContMDiffReal I I s T.symm) :
    C1PlusHolderDiffeo I M 1 :=
  C1PlusHolderDiffeo.ofContMDiffTwo
    ⟨T.toEquiv, hT.contMDiff I I (k := 2) hs, hInv.contMDiff I I (k := 2) hs⟩

@[simp] theorem C1PlusHolderDiffeo.ofContMDiffReal_toHomeomorph {s : ℝ}
    (T : M ≃ₘ^1⟮I, I⟯ M) (hs : 2 ≤ s)
    (hT : IsContMDiffReal I I s T) (hInv : IsContMDiffReal I I s T.symm) :
    (C1PlusHolderDiffeo.ofContMDiffReal T hs hT hInv).toHomeomorph = T.toHomeomorph := by
  ext x
  rfl

end Diffeomorphisms

end RenormalisationCLT.Pesin
