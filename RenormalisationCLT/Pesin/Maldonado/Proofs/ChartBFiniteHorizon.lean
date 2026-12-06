import RenormalisationCLT.Pesin.Charts.ExponentialApproximation

/-! A finite chart tracking condition can be absorbed into the growing
error of the exponential approximation estimate. -/

open Set Metric

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]

/-- A uniform Hölder estimate from a finite-orbit comparison, when the
comparison is available only inside a controlled horizon. -/
theorem holder_of_finite_horizon {f : X → V} {β A B K q s p r : ℝ}
    (hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hNorm : ∀ x, ‖f x‖ ≤ K)
    (hCompare : ∀ n : ℕ, ∀ x y : X, s * p ^ n * dist x y < 1 →
      ‖f x - f y‖ ≤ A * q ^ n + B * r ^ n * dist x y ^ β) :
    let growth := max 2 (max r (p ^ β))
    let a := -Real.log q
    let b := Real.log growth
    let coefficient := max B (2 * K * s ^ β)
    let α := min (a * (β / (2 * b))) (β / 2)
    0 < α ∧ α ≤ β ∧
    ∀ x y, dist x y ≤ 1 → ‖f x - f y‖ ≤ (A * Real.exp a + coefficient) * dist x y ^ α := by
  let growth := max 2 (max r (p ^ β))
  let a := -Real.log q
  let b := Real.log growth
  let coefficient := max B (2 * K * s ^ β)
  have hg : 1 < growth := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr' : r ≤ growth := (le_max_left _ _).trans (le_max_right _ _)
  have hp' : p ^ β ≤ growth := (le_max_right _ _).trans (le_max_right _ _)
  have hpβ : 1 ≤ p ^ β := Real.one_le_rpow hp hβ.le
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hb : 0 < b := Real.log_pos hg
  have hCoeff : 0 ≤ coefficient := hB.trans (le_max_left _ _)
  have hErr (n : ℕ) (x y : X) :
      ‖f x - f y‖ ≤ A * Real.exp (-(a * n)) + coefficient * Real.exp (b * n) * dist x y ^ β := by
    have hqP : Real.exp (-(a * n)) = q ^ n := by
      rw [show -(a * (n : ℝ)) = (n : ℝ) * Real.log q by dsimp [a]; ring,
        Real.exp_nat_mul, Real.exp_log hq0]
    have hgP : Real.exp (b * n) = growth ^ n := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hg)]
    rw [hqP, hgP]
    by_cases hNear : s * p ^ n * dist x y < 1
    · refine (hCompare n x y hNear).trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (zero_le_one.trans hr) hr' n)
          (pow_nonneg (zero_le_one.trans hr) _) hCoeff) (Real.rpow_nonneg dist_nonneg _)
    · have hRaw : 1 ≤ (s * p ^ n * dist x y) ^ β := Real.one_le_rpow (le_of_not_gt hNear) hβ.le
      rw [Real.mul_rpow (by positivity) dist_nonneg,
        Real.mul_rpow hs.le (pow_nonneg (zero_le_one.trans hp) _),
        ← Real.rpow_natCast_mul (zero_le_one.trans hp), mul_comm (n : ℝ) β,
        Real.rpow_mul_natCast (zero_le_one.trans hp)] at hRaw
      have hBound : 2 * K ≤ coefficient * growth ^ n * dist x y ^ β := by
        calc
          2 * K = (2 * K) * 1 := (mul_one _).symm
          _ ≤ (2 * K) * (s ^ β * (p ^ β) ^ n * dist x y ^ β) :=
            mul_le_mul_of_nonneg_left hRaw (by positivity)
          _ = (2 * K * s ^ β) * (p ^ β) ^ n * dist x y ^ β := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (zero_le_one.trans hpβ) hp' _)
              (pow_nonneg (zero_le_one.trans hpβ) _) hCoeff) (Real.rpow_nonneg dist_nonneg _)
      calc
        _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
        _ ≤ 2 * K := by linarith only [hNorm x, hNorm y]
        _ ≤ _ := hBound.trans (le_add_of_nonneg_left (mul_nonneg hA (pow_nonneg hq0.le _)))
  refine ⟨lt_min (mul_pos ha (div_pos hβ (by positivity))) (half_pos hβ), by
    exact (min_le_right _ _).trans (by linarith), ?_⟩
  intro x y hxy
  exact PesinCharts.holder_of_exponential_error_at (S := univ) (f := f)
    ha hb hβ hA hCoeff (fun n x _ y _ _ => hErr n x y) x (mem_univ _) y (mem_univ _) hxy

end RenormalisationCLT.Pesin.Maldonado
