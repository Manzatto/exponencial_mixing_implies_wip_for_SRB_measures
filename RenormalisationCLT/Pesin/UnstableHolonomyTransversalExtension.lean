import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! Smooth global parameters that agree with the local transverse parameters on a core. -/

open Set Metric
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend the parameter of an open ball globally, taking values in the
same ball and preserving every parameter in a smaller concentric ball. -/
theorem exists_smooth_transversalExtension (c : E) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ ball c R) ∧ EqOn g id (closedBall c r) := by
  let φ : ContDiffBump c := ⟨r, R, hr, hR⟩
  let g (x : E) := c + φ x • (x - c)
  have hR' := hr.trans hR
  refine ⟨g, contDiff_const.add (φ.contDiff.smul (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ ball c R
    · rw [mem_ball, dist_eq_norm, show g x - c = φ x • (x - c) from add_sub_cancel_left _ _,
        norm_smul, Real.norm_of_nonneg φ.nonneg]
      calc
        _ ≤ 1 * ‖x - c‖ := mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)
        _ < R := by simpa only [one_mul, ← dist_eq_norm] using (mem_ball.mp hx)
    · have hφ : φ x = 0 := φ.zero_of_le_dist (le_of_not_gt (fun h => hx (mem_ball.mpr h)))
      simpa only [g, hφ, zero_smul, add_zero] using (mem_ball_self hR' : c ∈ ball c R)
  · intro x hx
    have hφ : φ x = 1 := φ.one_of_mem_closedBall hx
    simp [g, hφ]

end RenormalisationCLT.Pesin
