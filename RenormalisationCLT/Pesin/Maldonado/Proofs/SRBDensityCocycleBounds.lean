import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityKernel
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityMetricDistortion

/-! Uniform bounds for the Jacobian weight on an atom carried by a forward plaque. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*}

/-- A bound on finitely many initial log-Jacobian terms, together with
geometric decay after a fixed return time, bounds the full Jacobian weight. -/
theorem backwardJacWeight_bounds_of_eventual_decay
    {g : X → X} {φ : X → ℝ} (x y : X) {L K ζ : ℝ} (hL : 0 ≤ L)
    (hζ : 0 < ζ) (N : ℕ)
    (hInit : ∀ n < N, |φ (g^[n + 1] x)| ≤ L ∧ |φ (g^[n + 1] y)| ≤ L)
    (hDecay : ∀ n ≥ N, |backwardLogJacTerm g φ x y n| ≤ K * Real.exp (-ζ * n)) :
    let B := max K (2 * L * Real.exp (ζ * N))
    Summable (backwardLogJacTerm g φ x y) ∧
      ENNReal.ofReal (Real.exp (-(B / (1 - Real.exp (-ζ))))) ≤ backwardJacWeight g φ x y ∧
      backwardJacWeight g φ x y ≤ ENNReal.ofReal (Real.exp (B / (1 - Real.exp (-ζ)))) := by
  let B := max K (2 * L * Real.exp (ζ * N))
  have hB (n : ℕ) : |backwardLogJacTerm g φ x y n| ≤ B * Real.exp (-ζ * n) := by
    by_cases hn : N ≤ n
    · exact (hDecay n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · obtain ⟨hX, hY⟩ := hInit n (lt_of_not_ge hn)
      have hSum := add_le_add hX hY
      have hFac : 1 ≤ Real.exp (ζ * N) * Real.exp (-ζ * n) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have hCast : (n : ℝ) ≤ N := by exact_mod_cast (lt_of_not_ge hn).le
        linarith only [mul_le_mul_of_nonneg_left hCast hζ.le]
      calc
        _ ≤ |φ (g^[n + 1] x)| + |φ (g^[n + 1] y)| := abs_sub _ _
        _ ≤ 2 * L := by linarith only [hSum]
        _ ≤ (2 * L) * (Real.exp (ζ * N) * Real.exp (-ζ * n)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hFac (mul_nonneg (by norm_num) hL)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have h := backwardJacWeight_comparison (g := g) (φ := φ) (x := x) (y := y)
    (K := B) (D := 1) hζ (by simpa only [mul_one] using hB)
  simpa only [mul_one] using h

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
