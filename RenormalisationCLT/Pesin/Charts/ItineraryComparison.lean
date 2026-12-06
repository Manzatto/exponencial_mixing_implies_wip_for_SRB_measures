import RenormalisationCLT.Pesin.Charts.CocycleComparison
import RenormalisationCLT.Pesin.Charts.OrbitClearance

/-! Finite orbit products are Hölder on any block of bounded clearance comparison. -/

open Set
open scoped Matrix.Norms.L2Operator

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [PseudoMetricSpace X] {J : Type*} {d : ℕ}

/-- Hölder control of one-step matrices whenever both chart labels agree gives
Hölder control of finite orbit products on the regular block. The constant grows
at most exponentially with the length of the segment. -/
theorem norm_cocycle_sub_le_of_chart_itinerary
    (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) {R : Set X} (hR : MapsTo T R R)
    {L : NNReal} (hL : 1 ≤ L) (hLip : LipschitzWith L T)
    (pick : X → J) {clearance K : X → ℝ} {σ β B G : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 < β) (hB : 0 ≤ B) (hG : 1 ≤ G) (hA : ∀ x, ‖A x‖ ≤ G)
    (hK : ∀ x ∈ R, K (T x) ≤ Real.exp σ * K x)
    (hKpos : ∀ x ∈ R, 0 < K x) (hclear : ∀ x ∈ R, (K x)⁻¹ ≤ clearance x)
    (hpick : ∀ x y, dist y x < clearance x → pick y = pick x)
    (hstep : ∀ x y, pick y = pick x → pick (T y) = pick (T x) →
      ‖A x - A y‖ ≤ B * dist x y ^ β) :
    let c := Real.log (2 * G * (((L : ℝ) * Real.exp σ) ^ β))
    0 < c ∧ ∀ K₀ ≥ (1 : ℝ), ∀ x ∈ R, K x ≤ K₀ → ∀ y n,
      ‖ErgodicTheory.cocycle A T n x - ErgodicTheory.cocycle A T n y‖ ≤
        (B + 2 * K₀ ^ β) * Real.exp (c * n) * dist x y ^ β := by
  let W := ((L : ℝ) * Real.exp σ) ^ β
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hW : 1 ≤ W := Real.one_le_rpow
    (one_le_mul_of_one_le_of_one_le hLr (Real.one_le_exp_iff.mpr hσ)) hβ.le
  let Z := 2 * G * W
  have hZ : 1 < Z := by
    dsimp [Z]
    have hp := one_le_mul_of_one_le_of_one_le hG hW
    nlinarith
  refine ⟨Real.log_pos hZ, ?_⟩
  intro K₀ hK₀ x hx hxK y n
  have hZpow : Real.exp (Real.log Z * n) = Z ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hZ)]
  rw [hZpow]
  have hdb : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
  have hK₀β : 0 ≤ K₀ ^ β := Real.rpow_nonneg (zero_le_one.trans hK₀) _
  have hGpow : 0 ≤ G ^ n := pow_nonneg (zero_le_one.trans hG) _
  have hWpow : 0 ≤ W ^ n := pow_nonneg (zero_le_one.trans hW) _
  have hWdef : ((L : ℝ) ^ n * Real.exp (σ * n)) ^ β = W ^ n := by
    rw [mul_comm σ, Real.exp_nat_mul, ← mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_comm (n : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
  by_cases hnear : (L : ℝ) ^ n * Real.exp (σ * n) * K₀ * dist y x < 1
  · have hlabels j hj := same_chart_itinerary T hR hL hLip pick hσ hK hKpos hclear hpick hx hxK n hnear j hj
    have hdist j (hj : j ≤ n) : dist (T^[j] x) (T^[j] y) ≤
        ((L : ℝ) ^ n * Real.exp (σ * n)) * dist x y := by
      have h := (hLip.iterate j).dist_le_mul x y
      rw [NNReal.coe_pow] at h
      apply h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      exact (pow_le_pow_right₀ hLr hj).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
    have hsteps j (hj : j < n) : ‖A (T^[j] x) - A (T^[j] y)‖ ≤ B * W ^ n * dist x y ^ β := by
      have hnext : pick (T (T^[j] y)) = pick (T (T^[j] x)) := by
        simpa only [Function.iterate_succ_apply'] using hlabels (j + 1) hj
      refine (hstep _ _ (hlabels _ hj.le) hnext).trans ?_
      have hβd := Real.rpow_le_rpow dist_nonneg (hdist j hj.le) hβ.le
      rw [Real.mul_rpow (by positivity) dist_nonneg, hWdef] at hβd
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hβd hB
    have h := norm_cocycle_sub_le A T hG hA (by positivity) n x y hsteps
    have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    calc
      _ ≤ (n : ℝ) * G ^ n * (B * W ^ n * dist x y ^ β) := h
      _ ≤ 2 ^ n * G ^ n * (B * W ^ n * dist x y ^ β) := by gcongr
      _ = B * Z ^ n * dist x y ^ β := by dsimp [Z]; rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by norm_num) hK₀β))
          (pow_nonneg (zero_le_one.trans hZ.le) n)) hdb
  · have hfar : 1 ≤ W ^ n * K₀ ^ β * dist x y ^ β := by
      have hfar := Real.one_le_rpow (le_of_not_gt hnear) hβ.le
      rw [Real.mul_rpow (by positivity) dist_nonneg, Real.mul_rpow (by positivity) (by positivity),
        hWdef, dist_comm y x] at hfar
      exact hfar
    have hz : G ^ n * W ^ n ≤ Z ^ n := by
      dsimp [Z]
      rw [mul_pow, mul_pow]
      have h2 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      calc
        G ^ n * W ^ n ≤ (2 ^ n * G ^ n) * W ^ n :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hGpow h2) hWpow
        _ = _ := rfl
    calc
      _ ≤ 2 * G ^ n := by
        apply (norm_sub_le _ _).trans
        exact (add_le_add (norm_cocycle_le_pow A T hG hA n x)
          (norm_cocycle_le_pow A T hG hA n y)).trans_eq (by ring)
      _ ≤ 2 * G ^ n * (W ^ n * K₀ ^ β * dist x y ^ β) := le_mul_of_one_le_right (by positivity) hfar
      _ = 2 * K₀ ^ β * (G ^ n * W ^ n) * dist x y ^ β := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left hB

end RenormalisationCLT.PesinCharts
