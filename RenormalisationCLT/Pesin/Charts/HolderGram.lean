import RenormalisationCLT.Pesin.Charts.LyapunovGram
import RenormalisationCLT.Pesin.Charts.HolderSeries

/-! Hölder regularity of the adapted quadratic form on regular blocks. -/

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] {d : ℕ}
  {A P : X → Matrix (Fin d) (Fin d) ℝ} {T : X ≃ᵐ X}
  {lam ε : ℝ} {R : Set X} {K : X → ℝ}

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private theorem norm_mul_sub_mul_le (F G U V : Mat d) :
    ‖F * U - G * V‖ ≤ ‖F‖ * ‖U - V‖ + ‖F - G‖ * ‖V‖ := by
  rw [show F * U - G * V = F * (U - V) + (F - G) * V by rw [mul_sub, sub_mul]; abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

private theorem norm_gram_sub_le (U V : Mat d) :
    ‖Uᴴ * U - Vᴴ * V‖ ≤ (‖U‖ + ‖V‖) * ‖U - V‖ := by
  have h := norm_mul_sub_mul_le Uᴴ Vᴴ U V
  rw [Matrix.l2_opNorm_conjTranspose, ← Matrix.conjTranspose_sub,
    Matrix.l2_opNorm_conjTranspose] at h
  exact h.trans_eq (by ring)

/-- The same estimate applies to the two projected cocycles entering the form.
Here all constants concern one block and one finite orbit length. -/
private theorem weighted_gram_difference_le (F G U V : Mat d)
    {B C D E W : ℝ} (hW : 0 ≤ W)
    (hF : ‖F‖ ≤ B) (hG : ‖G‖ ≤ B) (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C)
    (hFG : ‖F - G‖ ≤ D) (hUV : ‖U - V‖ ≤ E) :
    ‖W • ((F * U)ᴴ * (F * U)) - W • ((G * V)ᴴ * (G * V))‖ ≤
      W * ((2 * B * C) * (B * E + D * C)) := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hW]
  apply mul_le_mul_of_nonneg_left ((norm_gram_sub_le _ _).trans ?_) hW
  have hB : 0 ≤ B := (norm_nonneg _).trans hF
  have hC : 0 ≤ C := (norm_nonneg _).trans hV
  have hNorm (D₁ D₂ : Mat d) (h₁ : ‖D₁‖ ≤ B) (h₂ : ‖D₂‖ ≤ C) : ‖D₁ * D₂‖ ≤ B * C :=
    (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) hB)
  have hSum : ‖F * U‖ + ‖G * V‖ ≤ 2 * B * C :=
    (add_le_add (hNorm F U hF hU) (hNorm G V hG hV)).trans_eq (by ring)
  have hDiff : ‖F * U - G * V‖ ≤ B * E + D * C :=
    (norm_mul_sub_mul_le F G U V).trans (add_le_add (mul_le_mul hF hUV (norm_nonneg _) hB)
      (mul_le_mul hFG hV (norm_nonneg _) ((norm_nonneg _).trans hFG)))
  exact mul_le_mul hSum hDiff (norm_nonneg _) (by positivity)

/-- The matrix of the Lyapunov norm is Hölder on a block on which the projection
is Hölder and the finite cocycles have exponentially growing Hölder constants. -/
theorem holder_lyapGram_on_block (hR : MapsTo T R R) (hR' : MapsTo T.symm R R)
    (hA : ∀ x, (A x).det ≠ 0) (hP : ∀ x ∈ R, P x * P x = P x)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    (hEst : ∀ x ∈ R, LyapEstimates A P T lam (ε / 2) x (K x))
    (hε : 0 < ε) {K₀ α β c B D g : ℝ} (hK₀ : 0 ≤ K₀)
    (hα : 0 < α) (hαβ : α ≤ β) (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hg : 0 ≤ g)
    (hNorm : ∀ x ∈ R, K x ≤ K₀ → ∀ n : ℕ, ‖fwdIt A T n x‖ ≤ Real.exp (g * n) ∧
      ‖bwdIt A T n x‖ ≤ Real.exp (g * n))
    (hOrbit : ∀ x ∈ R, K x ≤ K₀ → ∀ y ∈ R, K y ≤ K₀ → ∀ n : ℕ,
      ‖fwdIt A T n x - fwdIt A T n y‖ ≤ B * Real.exp (c * n) * dist x y ^ β ∧
      ‖bwdIt A T n x - bwdIt A T n y‖ ≤ B * Real.exp (c * n) * dist x y ^ β)
    (hHolderP : ∀ x ∈ R, K x ≤ K₀ → ∀ y ∈ R, K y ≤ K₀ → dist x y ≤ 1 →
      ‖P x - P y‖ ≤ D * dist x y ^ α) :
    let c' := 2 * g + c + 2 * |lam - ε| + 2 * ε
    let θ := min (ε * (α / (2 * (c' + Real.log 2)))) (α / 2)
    ∃ H ≥ (0 : ℝ), ∀ x ∈ R, K x ≤ K₀ → ∀ y ∈ R, K y ≤ K₀ → dist x y ≤ 1 →
      ‖lyapGram A P T lam ε x - lyapGram A P T lam ε y‖ ≤ H * dist x y ^ θ := by
  intro c' θ
  let Q := Real.sqrt 2 * K₀
  have hQ : 0 ≤ Q := by positivity
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hdenom : 0 < 1 - Real.exp (-ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε))
  let H₀ := 2 * (2 * Q * (D + B * Q))
  let H := 2 * ((2 * Q ^ 2) / (1 - Real.exp (-ε))) * Real.exp ε + H₀
  have hH₀ : 0 ≤ H₀ := by positivity
  refine ⟨H, by positivity, ?_⟩
  intro x hx hxK y hy hyK hxy
  have hTail (n : ℕ) (z : X) (hz : z ∈ {x ∈ R | K x ≤ K₀}) :
      ‖lyapGramTerm A P T lam ε z n‖ ≤ 2 * Q ^ 2 * Real.exp (-(ε * n)) :=
    norm_lyapGramTerm_le hR hR' hA hP hComm hEst hz.1 hK₀ hz.2 n
  have hDiff (n : ℕ) (z : X) (hz : z ∈ {x ∈ R | K x ≤ K₀}) (w : X)
      (hw : w ∈ {x ∈ R | K x ≤ K₀}) (hzw : dist z w ≤ 1) :
      ‖lyapGramTerm A P T lam ε z n - lyapGramTerm A P T lam ε w n‖ ≤
        H₀ * Real.exp (c' * n) * dist z w ^ α := by
    have hNormP (a : X) (ha : a ∈ {x ∈ R | K x ≤ K₀}) :
        ‖P a‖ ≤ Q ∧ ‖(1 : Mat d) - P a‖ ≤ Q := by
      have h := norm_projected_orbit_le hR hR' hA hP hComm hEst ha.1 hK₀ ha.2 0
      simpa [Q] using h
    let W := 2 * |lam - ε| + 2 * ε
    have hW₁ : Real.exp (2 * (lam - ε) * n) ≤ Real.exp (W * n) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp [W]
      linarith [le_abs_self (lam - ε)]
    have hW₂ : Real.exp (-(2 * ε * n)) ≤ Real.exp (W * n) := by
      apply Real.exp_le_exp.mpr
      dsimp [W]
      rw [← neg_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [abs_nonneg (lam - ε)]
    have hPdiff := hHolderP z hz.1 hz.2 w hw.1 hw.2 hzw
    have hCdiff : ‖((1 : Mat d) - P z) - (1 - P w)‖ ≤ D * dist z w ^ α := by
      rwa [show ((1 : Mat d) - P z) - (1 - P w) = P w - P z by abel, norm_sub_rev]
    have hdist : dist z w ^ β ≤ dist z w ^ α := by
      rcases (dist_nonneg (x := z) (y := w)).eq_or_lt with heq | hp
      · rw [← heq, Real.zero_rpow hα.ne', Real.zero_rpow (hα.trans_le hαβ).ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hp hzw hαβ
    have hFB := hOrbit z hz.1 hz.2 w hw.1 hw.2 n
    have hFg : ‖fwdIt A T n z - fwdIt A T n w‖ ≤ B * Real.exp (c * n) * dist z w ^ α :=
      hFB.1.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    have hBg : ‖bwdIt A T n z - bwdIt A T n w‖ ≤ B * Real.exp (c * n) * dist z w ^ α :=
      hFB.2.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    have hh (w' : ℝ) (hw' : 0 ≤ w') (hW' : w' ≤ Real.exp (W * n)) :
        w' * ((2 * Real.exp (g * n) * Q) *
          (Real.exp (g * n) * (D * dist z w ^ α) + (B * Real.exp (c * n) * dist z w ^ α) * Q)) ≤
          (2 * Q * (D + B * Q)) * Real.exp (c' * n) * dist z w ^ α := by
      have he : Real.exp (g * n) ≤ Real.exp ((g + c) * n) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.le) (Nat.cast_nonneg _))
      have he' : Real.exp (c * n) ≤ Real.exp ((g + c) * n) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hg) (Nat.cast_nonneg _))
      calc
        _ ≤ Real.exp (W * n) * ((2 * Real.exp (g * n) * Q) *
            (Real.exp ((g + c) * n) * (D * dist z w ^ α) +
              (B * Real.exp ((g + c) * n) * dist z w ^ α) * Q)) := by
          gcongr
        _ = _ := by
          have heq : Real.exp (c' * n) = Real.exp (W * n) * Real.exp (g * n) * Real.exp ((g + c) * n) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            dsimp [c', W]
            ring
          rw [heq]
          ring
    let Fz := fwdIt A T n z
    let Fw := fwdIt A T n w
    let Bz := bwdIt A T n z
    let Bw := bwdIt A T n w
    let Uz := P z
    let Uw := P w
    let Sz := (1 : Mat d) - P z
    let Sw := (1 : Mat d) - P w
    let wU := Real.exp (2 * (lam - ε) * n)
    let wS := Real.exp (-(2 * ε * n))
    have hU := weighted_gram_difference_le Bz Bw Uz Uw (Real.exp_pos _).le
      (hNorm z hz.1 hz.2 n).2 (hNorm w hw.1 hw.2 n).2 (hNormP z hz).1 (hNormP w hw).1 hBg hPdiff
      (W := wU)
    have hS := weighted_gram_difference_le Fz Fw Sz Sw (Real.exp_pos _).le
      (hNorm z hz.1 hz.2 n).1 (hNorm w hw.1 hw.2 n).1 (hNormP z hz).2 (hNormP w hw).2 hFg hCdiff
      (W := wS)
    change ‖(wU • ((Bz * Uz)ᴴ * (Bz * Uz)) + wS • ((Fz * Sz)ᴴ * (Fz * Sz))) -
      (wU • ((Bw * Uw)ᴴ * (Bw * Uw)) + wS • ((Fw * Sw)ᴴ * (Fw * Sw)))‖ ≤ _
    rw [add_sub_add_comm]
    apply (norm_add_le _ _).trans
    exact (add_le_add (hU.trans (hh wU (Real.exp_pos _).le hW₁))
      (hS.trans (hh wS (Real.exp_pos _).le hW₂))).trans_eq (by dsimp [H₀]; ring)
  exact holder_tsum_of_geometric_bounds (fun n z => lyapGramTerm A P T lam ε z n)
    hε hc' hα (by positivity) hH₀ hTail hDiff x ⟨hx, hxK⟩ y ⟨hy, hyK⟩ hxy

end RenormalisationCLT.PesinCharts
