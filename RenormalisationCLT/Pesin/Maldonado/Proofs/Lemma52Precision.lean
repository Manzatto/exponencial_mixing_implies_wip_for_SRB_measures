import RenormalisationCLT.Pesin.Maldonado.ScaleConditions

/-! The effective precision dominates the error budgets at the two box scales. -/

open Set Filter Topology
open scoped Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

attribute [local irreducible] deltaOf

private theorem inv_pow_pos_real {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 < (b ^ n)⁻¹ :=
  inv_pos.mpr (pow_pos hb n)

private theorem delta_pos {ε : ℝ} (hε : 0 < ε) : 0 < deltaOf ε := by
  rw [deltaOf]
  generalize bigN = n
  exact pow_pos hε n

private theorem mul_pow_add_lt {A c ε : ℝ} {p q : ℕ} (hε : 0 < ε)
    (h : A * ε ^ p < c) : A * ε ^ (p + q) < c * ε ^ q := by
  rw [pow_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h (pow_pos hε q)

private theorem precision_quarter_eq (ε : ℝ) (n : ℕ) :
    (ε ^ (8 : ℕ) / 128) ^ n / 32 / 4 =
      ((128 : ℝ) ^ (n + 1))⁻¹ * ε ^ ((8 : ℕ) * n) := by
  rw [div_div, div_pow, ← pow_mul, pow_succ]
  generalize ε ^ ((8 : ℕ) * n) = X
  generalize hD : (128 : ℝ) ^ n = D
  have hD₀ : D ≠ 0 := hD ▸ pow_ne_zero n (by norm_num)
  field_simp
  ring

private theorem quarter_le_half_log {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    η / 4 ≤ Real.log (1 + η) / 2 := by
  have h := Real.le_log_one_add_of_nonneg hη.le
  have hRatio : η / 2 ≤ 2 * η / (η + 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
  rw [show η / 4 = (η / 2) / 2 by ring]
  exact div_le_div_of_nonneg_right (hRatio.trans h) (by norm_num)

private theorem power_bounds_near_zero {A c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ s > 0, ∀ x ∈ Metric.ball (0 : ℝ) s, A * x ^ p < c ∧ x ^ q < d := by
  have hF : Continuous (fun x : ℝ => A * x ^ p) := continuous_const.mul (continuous_id.pow p)
  have hG : Continuous (fun x : ℝ => x ^ q) := continuous_id.pow q
  have hF₀ : A * (0 : ℝ) ^ p < c := by simpa only [zero_pow hp, mul_zero] using hc
  have hG₀ : (0 : ℝ) ^ q < d := by simpa only [zero_pow hq] using hd
  exact Metric.mem_nhds_iff.mp
    ((hF.continuousAt.eventually_lt continuousAt_const hF₀).and
      (hG.continuousAt.eventually_lt continuousAt_const hG₀))

private theorem exists_precision_budget_at_exponent {A δ₀ : ℝ} (hA : 0 ≤ A) (hδ₀ : 0 < δ₀)
    {n : ℕ} (hn : 0 < n) (hBig : 8 * n + 8 * n ≤ bigN) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      let e := ε ^ 8 / 128
      let η := e ^ n / 32
      ε < 1 ∧ e ∈ Ioo 0 (1 / 8 : ℝ) ∧ η > 0 ∧
      (1 + η) ^ 5 ≤ 1 + e ^ n ∧ deltaOf ε ∈ Ioo 0 δ₀ ∧
      A * deltaOf ε < Real.log (1 + η) / 2 := by
  let c := ((128 : ℝ) ^ (n + 1))⁻¹
  have hc : 0 < c := inv_pow_pos_real (show (0 : ℝ) < 128 by norm_num) (n + 1)
  obtain ⟨s, hs, hS⟩ := power_bounds_near_zero (A := A) hc hδ₀
    (p := 8 * n) (q := 8 * n + 8 * n) (by omega) (by omega)
  refine ⟨min s 1, lt_min hs one_pos, fun ε hε => ?_⟩
  let e := ε ^ 8 / 128
  let x := e ^ n
  let η := x / 32
  have hε₁ : ε < 1 := hε.2.trans_le (min_le_right _ _)
  have he : 0 < e := by dsimp [e]; exact div_pos (pow_pos hε.1 8) (by norm_num)
  have he' : e < 1 / 8 := by
    have hp := pow_le_one₀ hε.1.le hε₁.le (n := 8)
    dsimp [e]
    linarith only [hp]
  have hx : 0 ≤ x := pow_nonneg he.le _
  have hx₁ : x ≤ 1 := pow_le_one₀ he.le (he'.le.trans (by norm_num))
  have hη : 0 < η := div_pos (pow_pos he _) (by norm_num)
  have hη₁ : η ≤ 1 := (div_le_self hx (by norm_num)).trans hx₁
  have hPow (k : ℕ) (hk : 1 ≤ k) : x ^ k ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx hx₁ hk
  have hP8 : (1 + η) ^ 5 ≤ 1 + x := by
    dsimp only [η]
    generalize x = X at hPow hx ⊢
    nlinarith only [hPow 2 (by decide), hPow 3 (by decide), hPow 4 (by decide), hPow 5 (by decide), hx]
  have hεS : ε ∈ Metric.ball 0 s := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact hε.2.trans_le (min_le_left _ _)
  have hδ : deltaOf ε ≤ ε ^ ((8 : ℕ) * n + 8 * n) := by
    rw [deltaOf]
    exact pow_le_pow_of_le_one hε.1.le hε₁.le hBig
  have hδpos : 0 < deltaOf ε := delta_pos hε.1
  obtain ⟨hεA, hεD⟩ := hS ε hεS
  have hδlt : deltaOf ε < δ₀ := by
    generalize ε ^ ((8 : ℕ) * n + 8 * n) = z at hδ hεD
    exact hδ.trans_lt hεD
  have hδ₁ : deltaOf ε ∈ Ioo 0 δ₀ := ⟨hδpos, hδlt⟩
  refine ⟨hε₁, ⟨he, he'⟩, hη, hP8, hδ₁, ?_⟩
  have hSmall : A * ε ^ ((8 : ℕ) * n + 8 * n) < η / 4 := by
    rw [show η / 4 = c * ε ^ ((8 : ℕ) * n) from precision_quarter_eq ε n]
    exact mul_pow_add_lt (p := 8 * n) (q := 8 * n) hε.1 hεA
  have hLog : η / 4 ≤ Real.log (1 + η) / 2 := by
    generalize η = y at hη hη₁ ⊢
    exact quarter_le_half_log hη hη₁
  generalize ε ^ ((8 : ℕ) * n + 8 * n) = z at hδ hSmall
  exact ((mul_le_mul_of_nonneg_left hδ hA).trans_lt hSmall).trans_le hLog

/-- With `e = ε⁸ / 128` and the holonomy tolerance `η = e^2000 / 32`,
the precision `deltaOf ε` fits the fixed Jacobian budget required at each
time scale. The choice also absorbs the five factors of the product estimate. -/
theorem exists_lemma52_precision_budget {A δ₀ : ℝ} (hA : 0 ≤ A) (hδ₀ : 0 < δ₀) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      let e := ε ^ 8 / 128
      let η := e ^ 2000 / 32
      ε < 1 ∧ e ∈ Ioo 0 (1 / 8 : ℝ) ∧ η > 0 ∧
      (1 + η) ^ 5 ≤ 1 + e ^ 2000 ∧ deltaOf ε ∈ Ioo 0 δ₀ ∧
      A * deltaOf ε < Real.log (1 + η) / 2 :=
  exists_precision_budget_at_exponent hA hδ₀ (n := 2000) (by decide) (by unfold bigN; decide)

end RenormalisationCLT.Pesin.Maldonado
