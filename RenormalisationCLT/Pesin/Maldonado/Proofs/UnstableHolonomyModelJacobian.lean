import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyAffineBases
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyProjectedChain

/-! Jacobians of model holonomies expressed in the reference box coordinates. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open ChartBA10

variable {du ds : ℕ}

/-- A smooth homeomorphism with smooth inverse has invertible derivative. -/
private theorem cdet_fderiv_ne_zero_of_smooth_homeomorph (e : Eu ds ≃ₜ Eu ds)
    (he : ContDiff ℝ 1 e) (he' : ContDiff ℝ 1 e.symm) (x : Eu ds) :
    cdet (fderiv ℝ e x) ≠ 0 := by
  have h := ((he'.differentiable one_ne_zero (e x)).hasFDerivAt.comp x
    (he.differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [show (⇑e.symm ∘ ⇑e : Eu ds → Eu ds) = id from funext e.symm_apply_apply, fderiv_id] at h
  have hd := congrArg cdet h
  rw [cdet_id, cdet_comp] at hd
  intro he0
  rw [he0, mul_zero] at hd
  exact one_ne_zero hd

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 900000 in
/-- Parallel affine terminal sections contribute identical change-of-base
determinants. These factors cancel in the model holonomy between them. -/
theorem abs_cdet_modelHolonomy_eq_of_parallel_sections
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) {ε : ℝ}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ ε) (hε : ε < 1)
    {φ₁ φ₂ : Eu ds → Eu du} (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂)
    {a₁ a₂ : Eu du} (hLabel₁ : ∀ b, (A (φ₁ b, b) + v).1 = a₁)
    (hLabel₂ : ∀ b, (A (φ₂ b, b) + v).1 = a₂)
    (hAffine : ∀ b c, fderiv ℝ φ₂ b = fderiv ℝ φ₂ c)
    (Q₁ Q₂ e₁ e₂ : Eu ds ≃ₜ Eu ds)
    (hQ₁ : ContDiff ℝ 1 Q₁) (hQ₂ : ContDiff ℝ 1 Q₂)
    (he₁ : ContDiff ℝ 1 e₁) (he₁' : ContDiff ℝ 1 e₁.symm) (he₂ : ContDiff ℝ 1 e₂)
    (heQ₁ : ∀ b, e₁ b = (A (φ₁ (Q₁ b), Q₁ b) + v).2)
    (heQ₂ : ∀ b, e₂ b = (A (φ₂ (Q₂ b), Q₂ b) + v).2) (b : Eu ds) :
    |cdet (fderiv ℝ (e₁.symm.trans e₂) (e₁ b))| =
      |cdet (fderiv ℝ Q₂ b)| / |cdet (fderiv ℝ Q₁ b)| := by
  let R := csProjected A (fderiv ℝ φ₂ (Q₂ b))
  have hConst : fderiv ℝ φ₁ (Q₁ b) = fderiv ℝ φ₂ (Q₂ b) :=
    (fderiv_eq_of_parallel_affine_sections A v hA hε hφ₁ hφ₂ hLabel₁ hLabel₂ (Q₁ b)).trans
      (hAffine _ _)
  have hD₁ : HasFDerivAt e₁ (R ∘L fderiv ℝ Q₁ b) b := by
    have hEq : (⇑e₁ : Eu ds → Eu ds) = (fun a => (A (φ₁ a, a) + v).2) ∘ Q₁ := funext heQ₁
    rw [hEq]
    have hG : HasFDerivAt (fun a : Eu ds => (φ₁ a, a))
        (csGraphCLM (fderiv ℝ φ₁ (Q₁ b))) (Q₁ b) :=
      ((hφ₁.differentiable one_ne_zero (Q₁ b)).hasFDerivAt.prodMk (hasFDerivAt_id _))
    have hDer := ((A.hasFDerivAt.comp (Q₁ b) hG).add_const v).snd
    change HasFDerivAt _ (csProjected A (fderiv ℝ φ₁ (Q₁ b))) (Q₁ b) at hDer
    rw [hConst] at hDer
    exact hDer.comp b ((hQ₁.differentiable one_ne_zero b).hasFDerivAt)
  have hD₂ : HasFDerivAt e₂ (R ∘L fderiv ℝ Q₂ b) b := by
    have hEq : (⇑e₂ : Eu ds → Eu ds) = (fun a => (A (φ₂ a, a) + v).2) ∘ Q₂ := funext heQ₂
    rw [hEq]
    have hG : HasFDerivAt (fun a : Eu ds => (φ₂ a, a))
        (csGraphCLM (fderiv ℝ φ₂ (Q₂ b))) (Q₂ b) :=
      ((hφ₂.differentiable one_ne_zero (Q₂ b)).hasFDerivAt.prodMk (hasFDerivAt_id _))
    have hDer := ((A.hasFDerivAt.comp (Q₂ b) hG).add_const v).snd
    change HasFDerivAt _ R (Q₂ b) at hDer
    exact hDer.comp b ((hQ₂.differentiable one_ne_zero b).hasFDerivAt)
  have hNext : ContDiff ℝ 1 (e₁.symm.trans e₂) := he₂.comp he₁'
  have hDet₁ := cdet_fderiv_ne_zero_of_smooth_homeomorph e₁ he₁ he₁' b
  rw [hD₁.fderiv, cdet_comp] at hDet₁
  have hNZ : cdet R ≠ 0 := (mul_ne_zero_iff.mp hDet₁).1
  have h := abs_det_of_transverse_base_maps e₁ e₂ b hD₁ hD₂
    ((hNext.differentiable one_ne_zero (e₁ b)).hasFDerivAt) (by rwa [cdet_comp])
  rw [h, cdet_comp, cdet_comp, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.mpr hNZ)]

/-- A bound on the difference of two logarithmic derivatives bounds the
quotient of their positive absolute determinants. -/
theorem abs_cdet_div_le_exp_of_abs_log_sub_le {x y H : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : |Real.log (|x|) - Real.log (|y|)| ≤ H) :
    |x| / |y| ≤ Real.exp H := by
  have hx' := abs_pos.mpr hx
  have hy' := abs_pos.mpr hy
  have hUpper := (le_abs_self _).trans h
  rw [← Real.log_div hx'.ne' hy'.ne'] at hUpper
  have := Real.exp_le_exp.mpr hUpper
  rwa [Real.exp_log (div_pos hx' hy')] at this

end RenormalisationCLT.Pesin.Maldonado
