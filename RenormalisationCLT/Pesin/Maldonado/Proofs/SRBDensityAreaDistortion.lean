import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityDistortion

/-! Distortion of the ratio of transported and original plaque area factors. -/

open Function

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X V W : Type*} [MetricSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
  {du : ℕ}

/-- Compare area ratios using the original and transported tangent maps at
each step. The orthonormal ambient frames may vary with the orbit time as
long as they are common to the two points being compared. -/
theorem backwardLogJacTerm_le_of_tempered_area_ratio {g : X → X} {φ : X → ℝ}
    (x y : X) (A A' : ℕ → Eu du →L[ℝ] V) (B B' : ℕ → Eu du →L[ℝ] W)
    {m C H α κ ε₁ ε₂ : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (hH : 0 ≤ H) (hα : 0 < α)
    (hIn : ∀ (n : ℕ) a, m * Real.exp (-ε₁ * n) * ‖a‖ ≤ ‖A n a‖ ∧
      m * Real.exp (-ε₁ * n) * ‖a‖ ≤ ‖A' n a‖)
    (hOut : ∀ (n : ℕ) a, m * Real.exp (-ε₁ * n) * ‖a‖ ≤ ‖B n a‖ ∧
      m * Real.exp (-ε₁ * n) * ‖a‖ ≤ ‖B' n a‖)
    (hDiff : ∀ n : ℕ, let D := H * Real.exp (ε₂ * n) * dist (g^[n + 1] x) (g^[n + 1] y) ^ α
      ‖A n - A' n‖ ≤ D ∧ ‖B n - B' n‖ ≤ D)
    (hJac₁ : ∀ n : ℕ, φ (g^[n + 1] x) =
      Real.log (B n).toLinearMap.normDet - Real.log (A n).toLinearMap.normDet)
    (hJac₂ : ∀ n : ℕ, φ (g^[n + 1] y) =
      Real.log (B' n).toLinearMap.normDet - Real.log (A' n).toLinearMap.normDet)
    (hback : ∀ n : ℕ, dist (g^[n + 1] x) (g^[n + 1] y) ≤
      C * Real.exp (-κ * n) * dist x y) :
    ∀ n : ℕ, |backwardLogJacTerm g φ x y n| ≤
      (2 * du * H * C ^ α / m) * Real.exp (-(κ * α - (ε₁ + ε₂)) * n) * dist x y ^ α := by
  intro n
  have hMn : 0 < m * Real.exp (-ε₁ * n) := mul_pos hm (Real.exp_pos _)
  have hSc : 0 ≤ (du : ℝ) / (m * Real.exp (-ε₁ * n)) :=
    div_nonneg (Nat.cast_nonneg _) hMn.le
  let d := dist (g^[n + 1] x) (g^[n + 1] y)
  have hDist : d ^ α ≤ C ^ α * Real.exp ((-κ * n) * α) * dist x y ^ α := by
    calc
      _ ≤ (C * Real.exp (-κ * n) * dist x y) ^ α :=
        Real.rpow_le_rpow dist_nonneg (hback n) hα.le
      _ = _ := by
        rw [Real.mul_rpow (mul_nonneg hC (Real.exp_pos _).le) dist_nonneg,
          Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
  have hIn' := abs_log_normDet_sub_le (A n) (A' n) hMn (fun a => (hIn n a).1)
    (fun a => (hIn n a).2)
  have hOut' := abs_log_normDet_sub_le (B n) (B' n) hMn (fun a => (hOut n a).1)
    (fun a => (hOut n a).2)
  simp only [Eu, finrank_euclideanSpace, Fintype.card_fin] at hIn' hOut'
  let a := Real.log (A n).toLinearMap.normDet
  let a' := Real.log (A' n).toLinearMap.normDet
  let b := Real.log (B n).toLinearMap.normDet
  let b' := Real.log (B' n).toLinearMap.normDet
  rw [backwardLogJacTerm, hJac₁, hJac₂]
  change |(b - a) - (b' - a')| ≤ _
  calc
    _ = |(b - b') - (a - a')| := by congr 1; ring
    _ ≤ |b - b'| + |a - a'| := abs_sub _ _
    _ ≤ ((du : ℝ) / (m * Real.exp (-ε₁ * n))) * ‖B n - B' n‖ +
        ((du : ℝ) / (m * Real.exp (-ε₁ * n))) * ‖A n - A' n‖ := add_le_add hOut' hIn'
    _ ≤ 2 * ((du : ℝ) / (m * Real.exp (-ε₁ * n))) * (H * Real.exp (ε₂ * n) * d ^ α) := by
      have h := add_le_add (mul_le_mul_of_nonneg_left (hDiff n).2 hSc)
        (mul_le_mul_of_nonneg_left (hDiff n).1 hSc)
      convert h using 1
      ring
    _ ≤ 2 * ((du : ℝ) / (m * Real.exp (-ε₁ * n))) *
        (H * Real.exp (ε₂ * n) * (C ^ α * Real.exp ((-κ * n) * α) * dist x y ^ α)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hDist (mul_nonneg hH (Real.exp_pos _).le))
        (mul_nonneg (by norm_num) hSc)
    _ = _ := by
      rw [show -(κ * α - (ε₁ + ε₂)) * (n : ℝ) =
        ((-κ * n) * α + ε₂ * n) + ε₁ * n by ring,
        Real.exp_add, Real.exp_add, neg_mul, Real.exp_neg]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
