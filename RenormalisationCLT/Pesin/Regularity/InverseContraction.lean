import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecificLimits.Normed

/-! The inverse of the identity minus a differentiable strict contraction. -/

open Set Function
open scoped ContDiff NNReal

noncomputable section

namespace RenormalisationCLT.PesinCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The identity minus a strict contraction has a global inverse of the
same differentiability class as the contraction. -/
theorem exists_contDiff_inverse_id_sub {f : E → E} {q : ℝ≥0} {k : ℕ∞ω}
    (hLip : LipschitzWith q f) (hq : q < 1) (hk : 1 ≤ k) (hf : ContDiff ℝ k f) :
    ∃ e : E ≃ₜ E, (∀ x, e x = x - f x) ∧ ContDiff ℝ k e.symm := by
  let G (x : E) := x - f x
  have hApp : ApproximatesLinearOn G (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ q := by
    intro x _ y _
    have hEq : G x - G y - (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (x - y) =
        -(f x - f y) := by
      change (x - f x) - (y - f y) - (x - y) = _
      abel
    rw [hEq, norm_neg, ← dist_eq_norm, ← dist_eq_norm]
    exact hLip.dist_le_mul x y
  have hSmall : Subsingleton E ∨ q < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · let : Nontrivial E := h
      exact Or.inr (by simpa using hq)
  let e := ApproximatesLinearOn.toHomeomorph
    (f' := ContinuousLinearEquiv.refl ℝ E) G hApp hSmall
  have he (x : E) : e x = G x := rfl
  refine ⟨e, he, contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  let x := e.symm y
  let L := fderiv ℝ f x
  have hL : ‖L‖ < 1 :=
    (norm_fderiv_le_of_lipschitz ℝ hLip).trans_lt (by exact_mod_cast hq)
  let D := ContinuousLinearEquiv.ofUnit (Units.oneSub L hL)
  have hD : HasFDerivAt G (D : E →L[ℝ] E) x := by
    change HasFDerivAt G (1 - fderiv ℝ f x) x
    exact (hasFDerivAt_id x).sub
      ((hf.differentiable (ne_of_gt (zero_lt_one.trans_le hk)) x).hasFDerivAt)
  have hG : ContDiff ℝ k G := contDiff_id.sub hf
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := D) (mem_univ y) hD hG.contDiffAt

end RenormalisationCLT.PesinCore
