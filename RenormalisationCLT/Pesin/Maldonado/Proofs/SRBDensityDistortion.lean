import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityNormDetDistortion
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartB_A10Det
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityCocycle

/-!
# Distortion of a log Jacobian along a backward orbit

An exponential bound on backward contraction converts Hölder variation of the
unstable derivative into a summable variation of its log determinant. A
conorm that decays exponentially along the orbit subtracts its rate from the
available contraction exponent.
-/

open Function

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

open ChartBA10

variable {X : Type*} [MetricSpace X] {du : ℕ}

/-- The Hölder estimate for the derivative and a tempered lower conorm give
geometric distortion of the backward log Jacobian. -/
theorem backwardLogJacTerm_le_of_holder_derivative {g : X → X}
    (A : X → Eu du →L[ℝ] Eu du) (x y : X)
    {m C H α κ δ : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hH : 0 ≤ H) (hα : 0 < α)
    (hP : ∀ (n : ℕ) a, m * Real.exp (-δ * n) * ‖a‖ ≤ ‖A (g^[n + 1] x) a‖)
    (hQ : ∀ (n : ℕ) a, m * Real.exp (-δ * n) * ‖a‖ ≤ ‖A (g^[n + 1] y) a‖)
    (hA : ∀ n : ℕ, ‖A (g^[n + 1] x) - A (g^[n + 1] y)‖ ≤
      H * dist (g^[n + 1] x) (g^[n + 1] y) ^ α)
    (hback : ∀ n : ℕ, dist (g^[n + 1] x) (g^[n + 1] y) ≤
      C * Real.exp (-κ * n) * dist x y) :
    ∀ n : ℕ, |backwardLogJacTerm g (fun z => Real.log |cdet (A z)|) x y n| ≤
      ((du : ℝ) * H * C ^ α / m) * Real.exp (-(κ * α - δ) * n) * dist x y ^ α := by
  intro n
  have hMn : 0 < m * Real.exp (-δ * n) := mul_pos hm (Real.exp_pos _)
  have hexp : Real.exp ((-κ * n) * α) / Real.exp (-δ * n) =
      Real.exp (-(κ * α - δ) * n) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hdist : dist (g^[n + 1] x) (g^[n + 1] y) ^ α ≤
      C ^ α * Real.exp ((-κ * n) * α) * dist x y ^ α := by
    calc
      _ ≤ (C * Real.exp (-κ * n) * dist x y) ^ α :=
        Real.rpow_le_rpow dist_nonneg (hback n) hα.le
      _ = _ := by
        rw [Real.mul_rpow (mul_nonneg hC (Real.exp_pos _).le) dist_nonneg,
          Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
  calc
    _ ≤ (du : ℝ) / (m * Real.exp (-δ * n)) * ‖A (g^[n + 1] x) - A (g^[n + 1] y)‖ :=
      abs_log_cdet_sub_le _ _ hMn (hP n) (hQ n)
    _ ≤ (du : ℝ) / (m * Real.exp (-δ * n)) *
        (H * (C ^ α * Real.exp ((-κ * n) * α) * dist x y ^ α)) := by
      exact mul_le_mul_of_nonneg_left ((hA n).trans (mul_le_mul_of_nonneg_left hdist hH))
        (div_nonneg (Nat.cast_nonneg _) hMn.le)
    _ = ((du : ℝ) * H * C ^ α / m) *
        (Real.exp ((-κ * n) * α) / Real.exp (-δ * n)) * dist x y ^ α := by ring
    _ = _ := by rw [hexp]

/-- Backward log-Jacobian distortion in a common ambient frame. The
derivative maps may have larger codomain dimension than the plaque. -/
theorem backwardLogJacTerm_le_of_holder_normDet {g : X → X} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (A : X → Eu du →L[ℝ] V) (x y : X)
    {m C H α κ δ : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hH : 0 ≤ H) (hα : 0 < α)
    (hP : ∀ (n : ℕ) a, m * Real.exp (-δ * n) * ‖a‖ ≤ ‖A (g^[n + 1] x) a‖)
    (hQ : ∀ (n : ℕ) a, m * Real.exp (-δ * n) * ‖a‖ ≤ ‖A (g^[n + 1] y) a‖)
    (hA : ∀ n : ℕ, ‖A (g^[n + 1] x) - A (g^[n + 1] y)‖ ≤
      H * dist (g^[n + 1] x) (g^[n + 1] y) ^ α)
    (hback : ∀ n : ℕ, dist (g^[n + 1] x) (g^[n + 1] y) ≤
      C * Real.exp (-κ * n) * dist x y) :
    ∀ n : ℕ, |backwardLogJacTerm g (fun z => Real.log (A z).toLinearMap.normDet) x y n| ≤
      ((du : ℝ) * H * C ^ α / m) * Real.exp (-(κ * α - δ) * n) * dist x y ^ α := by
  intro n
  have hMn : 0 < m * Real.exp (-δ * n) := mul_pos hm (Real.exp_pos _)
  have hexp : Real.exp ((-κ * n) * α) / Real.exp (-δ * n) =
      Real.exp (-(κ * α - δ) * n) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hdist : dist (g^[n + 1] x) (g^[n + 1] y) ^ α ≤
      C ^ α * Real.exp ((-κ * n) * α) * dist x y ^ α := by
    calc
      _ ≤ (C * Real.exp (-κ * n) * dist x y) ^ α :=
        Real.rpow_le_rpow dist_nonneg (hback n) hα.le
      _ = _ := by
        rw [Real.mul_rpow (mul_nonneg hC (Real.exp_pos _).le) dist_nonneg,
          Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
  calc
    _ ≤ (du : ℝ) / (m * Real.exp (-δ * n)) * ‖A (g^[n + 1] x) - A (g^[n + 1] y)‖ := by
      simpa only [Eu, finrank_euclideanSpace, Fintype.card_fin, backwardLogJacTerm] using
        abs_log_normDet_sub_le (A (g^[n + 1] x)) (A (g^[n + 1] y)) hMn (hP n) (hQ n)
    _ ≤ (du : ℝ) / (m * Real.exp (-δ * n)) *
        (H * (C ^ α * Real.exp ((-κ * n) * α) * dist x y ^ α)) := by
      exact mul_le_mul_of_nonneg_left ((hA n).trans (mul_le_mul_of_nonneg_left hdist hH))
        (div_nonneg (Nat.cast_nonneg _) hMn.le)
    _ = ((du : ℝ) * H * C ^ α / m) *
        (Real.exp ((-κ * n) * α) / Real.exp (-δ * n)) * dist x y ^ α := by ring
    _ = _ := by rw [hexp]

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
