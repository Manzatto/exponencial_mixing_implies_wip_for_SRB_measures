import RenormalisationCLT.Pesin.Charts.AmbientOrbitBounds
import RenormalisationCLT.Pesin.Charts.ProjectionComparison
import RenormalisationCLT.Pesin.Charts.ExponentialApproximation

/-! The invariant projections are Hölder on blocks with bounded Lyapunov comparison. -/

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {d : ℕ}
  {A P : X → Matrix (Fin d) (Fin d) ℝ} {T : X ≃ᵐ X}
  {lam ε : ℝ} {R : Set X} {K : X → ℝ}

/-- Exponentially growing Hölder estimates for orbit products imply a Hölder
estimate for the unstable projection on every regular block. -/
theorem holder_projection_on_block (hR : MapsTo T R R) (hR' : MapsTo T.symm R R)
    (hA : ∀ x, (A x).det ≠ 0) (hP : ∀ x ∈ R, P x * P x = P x)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    (hEst : ∀ x ∈ R, LyapEstimates A P T lam ε x (K x))
    (hε : 0 ≤ ε) (hgap : 3 * ε < lam)
    {K₀ β c B : ℝ} (hK₀ : 0 ≤ K₀) (hβ : 0 < β) (hc : 0 < c) (hB : 0 ≤ B)
    (hKF : ∀ x ∈ R, K x ≤ K₀ → ∀ n : ℕ, K ((⇑T)^[n] x) ≤ K₀ * Real.exp (ε * n))
    (hKB : ∀ x ∈ R, K x ≤ K₀ → ∀ n : ℕ, K ((⇑T.symm)^[n] x) ≤ K₀ * Real.exp (ε * n))
    (hF : ∀ x ∈ R, K x ≤ K₀ → ∀ y ∈ R, K y ≤ K₀ → ∀ n : ℕ,
      ‖fwdIt A T n x - fwdIt A T n y‖ ≤ B * Real.exp (c * n) * dist x y ^ β)
    (hBwd : ∀ x ∈ R, K x ≤ K₀ → ∀ y ∈ R, K y ≤ K₀ → ∀ n : ℕ,
      ‖bwdIt A T n x - bwdIt A T n y‖ ≤ B * Real.exp (c * n) * dist x y ^ β) :
    let α := min ((lam - 3 * ε) * (β / (2 * (c + 2 * ε)))) (β / 2)
    let U := Real.sqrt 2 * K₀
    let D := 2 * U ^ 3 * Real.exp (lam - 3 * ε) + 2 * U ^ 2 * B
    ∀ x ∈ R, K x ≤ K₀ → ∀ y ∈ R, K y ≤ K₀ →
      dist x y ≤ 1 → ‖P x - P y‖ ≤ D * dist x y ^ α := by
  intro α U C
  let Q := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) hK₀
  have hError (n : ℕ) (x : X) (hx : x ∈ {x ∈ R | K x ≤ K₀})
      (y : X) (hy : y ∈ {x ∈ R | K x ≤ K₀}) :
      ‖P x - P y‖ ≤ 2 * U ^ 3 * Real.exp (-((lam - 3 * ε) * n)) +
        (2 * U ^ 2 * B) * Real.exp ((c + 2 * ε) * n) * dist x y ^ β := by
    let E (t : ℝ) := Real.exp (t * n)
    have hEn (t : ℝ) : 0 ≤ E t := (Real.exp_pos _).le
    have hEm : Monotone E := fun _ _ h => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    have hEadd (a b : ℝ) : E a * E b = E (a + b) := by
      dsimp [E]
      rw [add_mul, Real.exp_add]
    have hEneg (a : ℝ) : E (-a) = Real.exp (-(a * n)) := by simp [E]
    have hxBounds := ambient_orbit_bounds hR hR' hA hP hComm hEst
      hx.1 n hx.2 (hKF x hx.1 hx.2 n) (hKB x hx.1 hx.2 n)
    have hyBounds := ambient_orbit_bounds hR hR' hA hP hComm hEst
      hy.1 n hy.2 (hKF y hy.1 hy.2 n) (hKB y hy.1 hy.2 n)
    have hyZero := ambient_orbit_bounds hR hR' hA hP hComm hEst
      hy.1 0 hy.2 (hKF y hy.1 hy.2 0) (hKB y hy.1 hy.2 0)
    have hnormQ : ‖Q (P y)‖ ≤ U := by
      apply (Q (P y)).opNorm_le_bound hU
      intro v
      simpa [Q, act, U] using hyZero.1 v
    have hnormCompl : ‖ContinuousLinearMap.id ℝ _ - Q (P y)‖ ≤ U := by
      apply ContinuousLinearMap.opNorm_le_bound _ hU
      intro v
      simpa [Q, act, U] using hyZero.2.2.1 v
    have hIdem (v : EuclideanSpace ℝ (Fin d)) : Q (P y) (Q (P y) v) = Q (P y) v := by
      change act (P y) (act (P y) v) = act (P y) v
      rw [← act_mul, hP y hy.1]
    have hnorm_diff (D D' : Matrix (Fin d) (Fin d) ℝ) : ‖Q D - Q D'‖ = ‖D - D'‖ := by
      rw [← map_sub]
      exact Matrix.l2_opNorm_toEuclideanCLM _
    have hsub := norm_sub_projection_le (Q (P x)) (Q (P y))
      (Q (fwdIt A T n x)) (Q (fwdIt A T n y)) (Q (bwdIt A T n x)) (Q (bwdIt A T n y)) hIdem
      (a := U * E (-(lam - 2 * ε))) (b := U * E ε)
      (c := U * E (2 * ε)) (d := U * E (-(lam - ε)))
      (mul_nonneg hU (hEn _)) (mul_nonneg hU (hEn _))
      (mul_nonneg hU (hEn _)) (mul_nonneg hU (hEn _))
      (by simpa only [U, hEneg] using hxBounds.1) hyBounds.2.1 hxBounds.2.2.1
      (by simpa only [U, hEneg] using hyBounds.2.2.2)
    rw [hnorm_diff, hnorm_diff, hnorm_diff] at hsub
    let D := B * E c * dist x y ^ β
    have hD : 0 ≤ D := by positivity
    have hf : ‖fwdIt A T n x - fwdIt A T n y‖ ≤ D := hF x hx.1 hx.2 y hy.1 hy.2 n
    have hb : ‖bwdIt A T n x - bwdIt A T n y‖ ≤ D := hBwd x hx.1 hx.2 y hy.1 hy.2 n
    have hExp : E (-(lam - 2 * ε)) ≤ E (2 * ε) := hEm (by linarith)
    have hdF : E (-(lam - 2 * ε)) * E ε = E (-(lam - 3 * ε)) := by
      rw [hEadd]
      congr 1
      ring
    have hdB : E (2 * ε) * E (-(lam - ε)) = E (-(lam - 3 * ε)) := by
      rw [hEadd]
      congr 1
      ring
    calc
      ‖P x - P y‖ ≤ _ := hsub
      _ ≤ U * E (-(lam - 2 * ε)) * (D + U * E ε) * U +
          U * E (2 * ε) * (D + U * E (-(lam - ε))) * U := by
        gcongr
      _ = U ^ 2 * E (-(lam - 2 * ε)) * D + U ^ 2 * E (2 * ε) * D +
          U ^ 3 * (E (-(lam - 2 * ε)) * E ε) +
          U ^ 3 * (E (2 * ε) * E (-(lam - ε))) := by ring
      _ ≤ 2 * U ^ 2 * E (2 * ε) * D + 2 * U ^ 3 * E (-(lam - 3 * ε)) := by
        rw [hdF, hdB]
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (sq_nonneg U)) hD
        linarith only [h]
      _ = 2 * U ^ 3 * Real.exp (-((lam - 3 * ε) * n)) +
          (2 * U ^ 2 * B) * Real.exp ((c + 2 * ε) * n) * dist x y ^ β := by
        change _ = 2 * U ^ 3 * Real.exp (-((lam - 3 * ε) * n)) +
          (2 * U ^ 2 * B) * E (c + 2 * ε) * dist x y ^ β
        rw [hEneg, ← hEadd]
        dsimp only [D]
        ring

  intro x hx hxK y hy hyK hxy
  exact holder_of_exponential_error_at
    (f := P) (S := {x ∈ R | K x ≤ K₀}) (a := lam - 3 * ε) (b := c + 2 * ε)
    (A := 2 * U ^ 3) (B := 2 * U ^ 2 * B) (by linarith) (by linarith) hβ
    (by positivity) (by positivity) (fun n x hx y hy _ => hError n x hx y hy)
    x ⟨hx, hxK⟩ y ⟨hy, hyK⟩ hxy

end RenormalisationCLT.PesinCharts
