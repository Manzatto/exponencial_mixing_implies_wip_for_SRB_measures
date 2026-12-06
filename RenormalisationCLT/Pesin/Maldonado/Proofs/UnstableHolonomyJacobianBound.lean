import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyModelJacobian
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyScales

/-! Uniform Jacobian bounds from summable errors along the paired backward tubes. -/

open Set Finset MeasureTheory
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open ChartBA10

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- A fixed exponential separation estimate on paired terminal points gives
one bound for every determinant quotient, for all backward times and all
centres of the Pesin block. -/
theorem exists_cdet_backwardGraphProjection_ratio_bound (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      0 < C.K⁻¹ - δ → ∀ a > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∃ J > (0 : ℝ),
        ∀ w ∈ C.reg, ∀ {F₁ F₂ : CSGraphFoliation du ds}
        {y₁ y₂ : Coord du ds} {g₁ g₂ : ℕ → Eu ds → Eu du},
        (∀ i, ContDiff ℝ 1 (g₁ i)) → (∀ i b, ‖fderiv ℝ (g₁ i) b‖ ≤ 1) →
        (∀ i (p : Coord du ds), p.1 = g₁ i p.2 ↔ C.fwd ((⇑T.symm)^[i] w) i p ∈ F₁.leaf y₁) →
        (∀ i, ContDiff ℝ 1 (g₂ i)) → (∀ i b, ‖fderiv ℝ (g₂ i) b‖ ≤ 1) →
        (∀ i (p : Coord du ds), p.1 = g₂ i p.2 ↔ C.fwd ((⇑T.symm)^[i] w) i p ∈ F₂.leaf y₂) →
        ∀ p ∈ F₁.leaf y₁, ∀ q ∈ F₂.leaf y₂, ∀ n : ℕ,
          fderiv ℝ (g₁ 0) p.2 = fderiv ℝ (g₂ 0) q.2 →
          (∀ i ≤ n, ‖C.bwd w i p - C.bwd w i q‖ ≤ L * Real.exp (-a * i)) →
          |cdet (fderiv ℝ (backwardGraphProjection C w g₂ n) (C.bwd w n q).2)| /
            |cdet (fderiv ℝ (backwardGraphProjection C w g₁ n) (C.bwd w n p).2)| ≤ J := by
  obtain ⟨δ₁, hδ₁, hBound⟩ := exists_abs_log_cdet_backwardGraphProjection_sub_le (T := T) (μ := μ)
    (du := du) (ds := ds) hlam
  refine ⟨min δ₁ (lam ^ 2), lt_min hδ₁ (sq_pos_of_pos hlam), ?_⟩
  intro δ hδ C hm a ha L hL
  let D := L ^ C.α₂ / (1 - Real.exp (-a * C.α₂))
  let k := Real.exp (-lam + Real.sqrt δ)
  let J := Real.exp ((ds : ℝ) / (C.K⁻¹ - δ) * (δ * D + δ * (((6 * δ) * D) / (1 - k))))
  have hk : k < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have h := (Real.sqrt_lt' hlam).mpr (hδ.2.trans_le (min_le_right _ _))
    linarith
  refine ⟨J, Real.exp_pos _, fun w hw F₁ F₂ y₁ y₂ g₁ g₂ hg₁ hD₁ hG₁ hg₂ hD₂ hG₂ p hp q hq n hSlope hSep => ?_⟩
  have hSum :
      ∑ i ∈ range n, ‖C.bwd w (i + 1) p - C.bwd w (i + 1) q‖ ^ C.α₂ ≤ D := by
    apply sum_rpow_le_of_exponential C.α₂_pos ha hL n (fun i _ => norm_nonneg _)
    intro i hi
    have hStep : Real.exp (-a * (i + 1 : ℕ)) ≤ Real.exp (-a * i) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.le_succ i)) (neg_nonpos.mpr ha.le)
    exact (hSep (i + 1) hi).trans (mul_le_mul_of_nonneg_left hStep hL)
  have hLog := hBound δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ C hm w hw
    hg₁ hD₁ hG₁ hg₂ hD₂ hG₂ p hp q hq n
  dsimp only at hLog
  rw [hSlope, sub_self, norm_zero, zero_add, abs_sub_comm] at hLog
  have hpDet := (log_abs_cdet_backwardGraphProjection_eq_sum C hw hδ.1.le hm hg₁ hD₁ hG₁ p hp n).1
  have hqDet := (log_abs_cdet_backwardGraphProjection_eq_sum C hw hδ.1.le hm hg₂ hD₂ hG₂ q hq n).1
  apply abs_cdet_div_le_exp_of_abs_log_sub_le hqDet hpDet
  refine hLog.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply add_le_add (mul_le_mul_of_nonneg_left hSum hδ.1.le)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSum (mul_nonneg (by norm_num) hδ.1.le)) (sub_nonneg.mpr hk.le)) hδ.1.le

end RenormalisationCLT.Pesin.Maldonado
