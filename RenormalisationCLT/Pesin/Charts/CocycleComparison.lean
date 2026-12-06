import RenormalisationCLT.Pesin.Charts.LyapunovNorm

/-! Perturbation bounds for products of matrices along finite orbit segments. -/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} {d : ℕ}

/-- A uniform one-step bound gives an exponential bound for every orbit segment. -/
theorem norm_cocycle_le_pow (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    {K : ℝ} (hK : 1 ≤ K) (hA : ∀ x, ‖A x‖ ≤ K) (n : ℕ) (x : X) :
    ‖ErgodicTheory.cocycle A T n x‖ ≤ K ^ n := by
  induction n generalizing x with
  | zero =>
    rw [ErgodicTheory.cocycle_zero, pow_zero, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [ErgodicTheory.cocycle_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (ih (T x)) (hA x) (norm_nonneg _) (by positivity))

/-- If two orbit segments see generators within distance `e` at each time, their
`n`-step matrices differ by at most `n K^n e`. -/
theorem norm_cocycle_sub_le (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    {K e : ℝ} (hK : 1 ≤ K) (hA : ∀ x, ‖A x‖ ≤ K) (he : 0 ≤ e)
    (n : ℕ) (x y : X)
    (hd : ∀ j < n, ‖A (T^[j] x) - A (T^[j] y)‖ ≤ e) :
    ‖ErgodicTheory.cocycle A T n x - ErgodicTheory.cocycle A T n y‖ ≤ n * K ^ n * e := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [ErgodicTheory.cocycle_succ, ErgodicTheory.cocycle_succ]
    let M := ErgodicTheory.cocycle A T n (T x)
    let N := ErgodicTheory.cocycle A T n (T y)
    have hshift : ∀ j < n, ‖A (T^[j] (T x)) - A (T^[j] (T y))‖ ≤ e := by
      intro j hj
      simpa only [Function.iterate_succ_apply] using hd (j + 1) (Nat.succ_lt_succ hj)
    have h0 : ‖A x - A y‖ ≤ e := by simpa using hd 0 (Nat.succ_pos n)
    have heq : M * A x - N * A y = (M - N) * A x + N * (A x - A y) := by
      rw [sub_mul, mul_sub]
      abel
    have hM : ‖M - N‖ ≤ n * K ^ n * e := ih (T x) (T y) hshift
    have hN : ‖N‖ ≤ K ^ n := norm_cocycle_le_pow A T hK hA n (T y)
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    change ‖M * A x - N * A y‖ ≤ _
    calc
      ‖M * A x - N * A y‖ ≤ ‖M - N‖ * ‖A x‖ + ‖N‖ * ‖A x - A y‖ := by
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (n * K ^ n * e) * K + K ^ n * e := by
        exact add_le_add (mul_le_mul hM (hA _) (norm_nonneg _) (by positivity))
          (mul_le_mul hN h0 (norm_nonneg _) (pow_nonneg hK0 _))
      _ ≤ (n + 1 : ℕ) * K ^ (n + 1) * e := by
        rw [Nat.cast_succ, pow_succ]
        have hh := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK0 n) he)
        nlinarith only [hh]

/-- A backward segment is the ordinary forward cocycle for the inverse map
and the inverse generator at the preceding point. -/
theorem bwdIt_eq_cocycle_symm [MeasurableSpace X]
    (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (hA : ∀ x, (A x).det ≠ 0) (n : ℕ) (x : X) :
    bwdIt A T n x = ErgodicTheory.cocycle (fun y => (A (T.symm y))⁻¹) T.symm n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [ErgodicTheory.cocycle_succ, ← ih]
    have h := bwdIt_succ_mul (T := T) (x := T.symm x) (hA (T.symm x)) n
    rw [T.apply_symm_apply] at h
    have hInv := Matrix.mul_nonsing_inv (A (T.symm x)) (isUnit_iff_ne_zero.mpr (hA _))
    rw [← h, mul_assoc, hInv, mul_one]

end RenormalisationCLT.PesinCharts
