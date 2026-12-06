import RenormalisationCLT.Pesin.Defs.HigherRegularity

/-! The reduction from the manuscript's real differentiability order to
an admissible first-derivative Hölder exponent. -/

open Manifold
open scoped ContDiff Manifold

namespace RenormalisationCLT.Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem isC1PlusHolder_of_contMDiffReal_above_one {s : ℝ} (hs : 1 < s) {f : M → M}
    (hf : IsContMDiffReal I I s f) : IsC1PlusHolder I I (min 1 (s - 1)) f := by
  by_cases h₂ : 2 ≤ s
  · rw [min_eq_left (by linarith : 1 ≤ s - 1)]
    exact isC1PlusHolder_one_of_contMDiff_two (hf.contMDiff I I h₂)
  · have hfloor : ⌊s⌋₊ = 1 := (Nat.floor_eq_iff hf.1).mpr (by
      norm_num
      exact ⟨hs.le, lt_of_not_ge h₂⟩)
    rw [min_eq_right (by linarith : s - 1 ≤ 1)]
    exact (isContMDiffHolder_one_iff I I (sub_pos.mpr hs)).mp
      (by simpa only [hfloor, Nat.cast_one] using hf.2)

/-- The same diffeomorphism carries the admissible exponent `min 1 (s-1)`
at every order `s > 1`. -/
def C1PlusHolderDiffeo.ofContMDiffRealAboveOne {s : ℝ}
    (T : M ≃ₘ^1⟮I, I⟯ M) (hs : 1 < s)
    (hT : IsContMDiffReal I I s T) (hInv : IsContMDiffReal I I s T.symm) :
    C1PlusHolderDiffeo I M (min 1 (s - 1)) :=
  ⟨T, lt_min zero_lt_one (sub_pos.mpr hs), min_le_left _ _,
    isC1PlusHolder_of_contMDiffReal_above_one hs hT, isC1PlusHolder_of_contMDiffReal_above_one hs hInv⟩

end RenormalisationCLT.Pesin
