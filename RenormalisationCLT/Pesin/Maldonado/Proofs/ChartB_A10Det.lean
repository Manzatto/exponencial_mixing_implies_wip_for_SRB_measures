import RenormalisationCLT.Pesin.Maldonado.Basic

/-!
# Determinant estimates for (a10) `useful_jac`

* `abs_cdet_le_norm_pow`: `|det A| ≤ ‖A‖^u` on `ℝ^u` (volume of `A(B(0,1)) ⊆ B̄(0,‖A‖)`);
* `log_abs_cdet_le`: `log |det A| ≤ u ‖A - Id‖`;
* `exists_inverse_of_lower_bound`: a lower bound `m|a| ≤ |Qa|` gives an inverse of norm `≤ m⁻¹`;
* `abs_log_cdet_sub_le`: `|log|det P| - log|det Q|| ≤ (u/m) ‖P - Q‖` under such lower bounds.

The factor `u = dim` is unavoidable (`det((1+t) Id) = (1+t)^u`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

namespace ChartBA10

variable {du : ℕ}

/-- The determinant of a continuous linear endomorphism of `ℝ^u`. -/
def cdet (A : Eu du →L[ℝ] Eu du) : ℝ := LinearMap.det (A : Eu du →ₗ[ℝ] Eu du)

lemma cdet_comp (A B : Eu du →L[ℝ] Eu du) : cdet (A ∘L B) = cdet A * cdet B := by
  exact LinearMap.det_comp (A : Eu du →ₗ[ℝ] Eu du) (B : Eu du →ₗ[ℝ] Eu du)

lemma cdet_id : cdet (ContinuousLinearMap.id ℝ (Eu du)) = 1 := by
  unfold cdet; rw [ContinuousLinearMap.coe_id, LinearMap.det_id]

lemma abs_cdet_le_norm_pow (A : Eu du →L[ℝ] Eu du) : |cdet A| ≤ ‖A‖ ^ du := by
  set μ : Measure (Eu du) := volume
  have h1 : A '' ball 0 1 ⊆ closedBall 0 ‖A‖ := by
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    rw [mem_ball, dist_zero_right] at ha
    calc ‖A a‖ ≤ ‖A‖ * ‖a‖ := A.le_opNorm a
      _ ≤ ‖A‖ * 1 := by gcongr
      _ = ‖A‖ := mul_one _
  have h2 := measure_mono (μ := μ) h1
  rw [Measure.addHaar_image_continuousLinearMap, Measure.addHaar_closedBall _ _ (norm_nonneg _),
    finrank_euclideanSpace_fin] at h2
  have hpos : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hfin : μ (ball 0 1) ≠ ∞ := measure_ball_lt_top.ne
  have := (ENNReal.mul_le_mul_iff_left hpos hfin).mp h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this

lemma log_abs_cdet_le (A : Eu du →L[ℝ] Eu du) (hA : cdet A ≠ 0) :
    Real.log |cdet A| ≤ du * ‖A - ContinuousLinearMap.id ℝ (Eu du)‖ := by
  have hpos : 0 < |cdet A| := abs_pos.mpr hA
  have h1 := Real.log_le_log hpos (abs_cdet_le_norm_pow A)
  rw [Real.log_pow] at h1
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos du with h0 | h0
  · subst h0; simp
  · have hApos : 0 < ‖A‖ := by
      by_contra h
      push Not at h
      have h' : ‖A‖ = 0 := le_antisymm h (norm_nonneg _)
      have := abs_cdet_le_norm_pow A
      rw [h', zero_pow h0.ne'] at this
      linarith
    have h2 := Real.log_le_sub_one_of_pos hApos
    have h3 : ‖A‖ ≤ ‖A - ContinuousLinearMap.id ℝ (Eu du)‖ + 1 := by
      calc ‖A‖ = ‖(A - ContinuousLinearMap.id ℝ (Eu du)) + ContinuousLinearMap.id ℝ (Eu du)‖ := by
            rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact ContinuousLinearMap.norm_id_le
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

lemma exists_inverse_of_lower_bound (Q : Eu du →L[ℝ] Eu du) {m : ℝ} (hm : 0 < m)
    (h : ∀ a, m * ‖a‖ ≤ ‖Q a‖) :
    ∃ Qi : Eu du →L[ℝ] Eu du, Q ∘L Qi = ContinuousLinearMap.id ℝ _ ∧
      Qi ∘L Q = ContinuousLinearMap.id ℝ _ ∧ ‖Qi‖ ≤ m⁻¹ := by
  have hinj : Function.Injective Q := by
    intro a b hab
    by_contra hne
    have h1 := h (a - b)
    rw [map_sub, hab, sub_self, norm_zero] at h1
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith
  have hsurj : Function.Surjective (Q : Eu du →ₗ[ℝ] Eu du) :=
    LinearMap.injective_iff_surjective.mp hinj
  let e := LinearEquiv.ofBijective (Q : Eu du →ₗ[ℝ] Eu du) ⟨hinj, hsurj⟩
  let Qi : Eu du →L[ℝ] Eu du := LinearMap.toContinuousLinearMap (e.symm : Eu du →ₗ[ℝ] Eu du)
  have hQQi : ∀ b, Q (Qi b) = b := fun b => e.apply_symm_apply b
  have hQiQ : ∀ a, Qi (Q a) = a := fun a => e.symm_apply_apply a
  refine ⟨Qi, ContinuousLinearMap.ext hQQi, ContinuousLinearMap.ext hQiQ, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le) fun b => ?_
  have h1 := h (Qi b)
  rw [hQQi] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hm]
  linarith [mul_comm m ‖Qi b‖]

lemma cdet_ne_zero_of_lower_bound (Q : Eu du →L[ℝ] Eu du) {m : ℝ} (hm : 0 < m)
    (h : ∀ a, m * ‖a‖ ≤ ‖Q a‖) : cdet Q ≠ 0 := by
  obtain ⟨Qi, h1, -, -⟩ := exists_inverse_of_lower_bound Q hm h
  intro h0
  have := congrArg cdet h1
  rw [cdet_comp, cdet_id, h0, zero_mul] at this
  exact zero_ne_one this

lemma log_cdet_sub_le (P Q : Eu du →L[ℝ] Eu du) {m : ℝ} (hm : 0 < m)
    (hP : ∀ a, m * ‖a‖ ≤ ‖P a‖) (hQ : ∀ a, m * ‖a‖ ≤ ‖Q a‖) :
    Real.log |cdet P| - Real.log |cdet Q| ≤ du / m * ‖P - Q‖ := by
  obtain ⟨Qi, h1, h2, h3⟩ := exists_inverse_of_lower_bound Q hm hQ
  have hPd := cdet_ne_zero_of_lower_bound P hm hP
  have hQd := cdet_ne_zero_of_lower_bound Q hm hQ
  have hQQi : cdet Q * cdet Qi = 1 := by rw [← cdet_comp, h1, cdet_id]
  set S := Qi ∘L P with hS
  have hdetP : cdet P = cdet Q * cdet S := by
    rw [hS, cdet_comp, ← mul_assoc, hQQi, one_mul]
  have hSd : cdet S ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdetP; exact hPd hdetP
  have hS1 : S - ContinuousLinearMap.id ℝ (Eu du) = Qi ∘L (P - Q) := by
    rw [ContinuousLinearMap.comp_sub, h2]
  have hnorm : ‖S - ContinuousLinearMap.id ℝ (Eu du)‖ ≤ m⁻¹ * ‖P - Q‖ := by
    rw [hS1]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  rw [hdetP, abs_mul, Real.log_mul (abs_pos.mpr hQd).ne' (abs_pos.mpr hSd).ne', add_sub_cancel_left]
  calc Real.log |cdet S| ≤ du * ‖S - ContinuousLinearMap.id ℝ (Eu du)‖ := log_abs_cdet_le S hSd
    _ ≤ du * (m⁻¹ * ‖P - Q‖) := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
    _ = du / m * ‖P - Q‖ := by ring

lemma abs_log_cdet_sub_le (P Q : Eu du →L[ℝ] Eu du) {m : ℝ} (hm : 0 < m)
    (hP : ∀ a, m * ‖a‖ ≤ ‖P a‖) (hQ : ∀ a, m * ‖a‖ ≤ ‖Q a‖) :
    |Real.log (|cdet P|) - Real.log (|cdet Q|)| ≤ du / m * ‖P - Q‖ := by
  rw [abs_sub_le_iff]
  refine ⟨log_cdet_sub_le P Q hm hP hQ, ?_⟩
  rw [norm_sub_rev]
  exact log_cdet_sub_le Q P hm hQ hP

end ChartBA10

end RenormalisationCLT.Pesin.Maldonado
