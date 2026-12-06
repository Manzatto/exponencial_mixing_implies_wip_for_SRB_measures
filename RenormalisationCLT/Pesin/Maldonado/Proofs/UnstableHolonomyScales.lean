import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyTracking
import RenormalisationCLT.Pesin.Maldonado.ScaleConditions

/-! Exponential shrinking of patches and summability of the transverse distortion. -/

open Set Filter Topology Finset
open scoped BigOperators

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- An error at the end of a backward orbit, transported forward along a
transversal, remains bounded by the same exponential at each intermediate time. -/
theorem exp_error_at_intermediate_time {a δ L : ℝ} (hδ : 0 ≤ δ) (ha : 2 * δ ≤ a)
    (hL : 0 ≤ L) {i n : ℕ} (hi : i ≤ n) :
    (Real.exp δ + δ) ^ (n - i) * (L * Real.exp (-a * n)) ≤
      L * Real.exp (-a * i) := by
  have hk : Real.exp δ + δ ≤ Real.exp (2 * δ) := by
    rw [two_mul, Real.exp_add]
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (Real.exp_pos δ).le
    have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_exp hδ) hδ
    linarith
  calc
    _ ≤ Real.exp (2 * δ) ^ (n - i) * (L * Real.exp (-a * n)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk _) (by positivity)
    _ = L * Real.exp ((2 * δ) * (n - i : ℕ) - a * n) := by
      rw [← Real.exp_nat_mul, show (2 * δ) * (n - i : ℕ) - a * n =
        ((n - i : ℕ) : ℝ) * (2 * δ) + -a * n by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      rw [Nat.cast_sub hi]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (Nat.cast_le.mpr hi : (i : ℝ) ≤ n))])) hL

/-- Uniform summability of the Hölder powers of the geometric errors in the
two finite orbit segments. -/
theorem sum_rpow_le_of_exponential {α a L : ℝ} (hα : 0 < α) (ha : 0 < a) (hL : 0 ≤ L)
    (n : ℕ) {r : ℕ → ℝ}
    (h₀ : ∀ i < n, 0 ≤ r i) (h : ∀ i < n, r i ≤ L * Real.exp (-a * i)) :
    ∑ i ∈ range n, r i ^ α ≤ L ^ α / (1 - Real.exp (-a * α)) := by
  let q := Real.exp (-a * α)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hα)
  calc
    _ ≤ ∑ i ∈ range n, L ^ α * q ^ i := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      calc
        _ ≤ (L * Real.exp (-a * i)) ^ α :=
          Real.rpow_le_rpow (h₀ i hi') (h i hi') hα.le
        _ = _ := by
          rw [Real.mul_rpow hL (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_nat_mul]
          congr 2
          ring
    _ = L ^ α * (∑ i ∈ range n, q ^ i) := (mul_sum _ _ _).symm
    _ ≤ L ^ α * (1 / (1 - q)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hL α)
      simpa only [Nat.Ico_zero_eq_range, pow_zero] using
        (geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq₀ hq)
    _ = _ := by ring

/-- The radius-dependent metric normalization and the return tube can use
one common exponential scale. -/
theorem exponential_transverse_parameter_radius
    {δ β τ c r₀ : ℝ} (hδ : 0 ≤ δ) (hβ : β ∈ Set.Ioc 0 1) (hτ : 0 < τ) (hc : 0 < c)
    (_hr₀ : 0 < r₀) (hrc : r₀ ≤ c * τ ^ (2 * β⁻¹)) (hrτ : r₀ ≤ τ / 4)
    {n : ℕ} {R : ℝ} (hR : τ * Real.exp (-δ * n) ≤ R) :
    let a := (4 + 2 * β⁻¹) * δ
    let s := r₀ * Real.exp (-a * n)
    s ≤ c * R ^ (2 * β⁻¹) ∧
      (Real.exp δ + δ) ^ n * s ≤ Real.exp (-δ * n) * R / 4 := by
  intro a s
  have hβ' : 0 < β⁻¹ := inv_pos.mpr hβ.1
  have hR' : 0 < R := (mul_pos hτ (Real.exp_pos _)).trans_le hR
  have h₀ : 0 ≤ 2 * β⁻¹ := by positivity
  constructor
  · calc
      s ≤ (c * τ ^ (2 * β⁻¹)) * Real.exp (-(δ * (2 * β⁻¹)) * n) := by
        apply mul_le_mul hrc _ (Real.exp_pos _).le (by positivity)
        apply Real.exp_le_exp.mpr
        dsimp [a]
        nlinarith only [mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) n),
          mul_nonneg (mul_nonneg hβ'.le hδ) (Nat.cast_nonneg (α := ℝ) n)]
      _ = c * (τ * Real.exp (-δ * n)) ^ (2 * β⁻¹) := by
        rw [Real.mul_rpow hτ.le (Real.exp_pos _).le, ← Real.exp_mul]
        have he : -(δ * (2 * β⁻¹)) * (n : ℝ) = (-δ * n) * (2 * β⁻¹) := by ring
        rw [he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hR h₀) hc.le
  · have ha : 4 * δ ≤ a := by dsimp [a]; nlinarith only [mul_nonneg hδ hβ'.le]
    have hRate : (Real.exp δ + δ) ^ n * Real.exp (-a * n) ≤ Real.exp (-(2 * δ) * n) := by
      have hk : Real.exp δ + δ ≤ Real.exp (2 * δ) := by
        rw [two_mul, Real.exp_add]
        have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (Real.exp_pos δ).le
        have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_exp hδ) hδ
        linarith
      calc
        _ ≤ Real.exp (2 * δ) ^ n * Real.exp (-a * n) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk _) (Real.exp_pos _).le
        _ ≤ _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg (α := ℝ) n)]
    calc
      _ = r₀ * ((Real.exp δ + δ) ^ n * Real.exp (-a * n)) := by dsimp [s]; ring
      _ ≤ (τ / 4) * Real.exp (-(2 * δ) * n) := mul_le_mul hrτ hRate (by positivity) (by positivity)
      _ = Real.exp (-δ * n) * (τ * Real.exp (-δ * n)) / 4 := by
        rw [show -(2 * δ) * (n : ℝ) = -δ * n + -δ * n by ring, Real.exp_add]
        ring
      _ ≤ _ := by gcongr

/-- The error of the exact holonomy in the backward parameter is eventually
smaller than the intrinsic patch radius when its exponent is larger. -/
theorem eventually_exp_mul_lt_of_rate_lt {a b K R : ℝ}
    (hab : a < b) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, K * Real.exp (-b * n) < R * Real.exp (-a * n) := by
  have hSmall : Tendsto (fun n : ℕ => K * Real.exp (-((b - a) * n))) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hab))
    simpa only [Function.comp_def, mul_zero] using ht.const_mul K
  filter_upwards [hSmall.eventually_lt_const hR] with n hn
  have h := mul_lt_mul_of_pos_right hn (Real.exp_pos (-a * n))
  rw [mul_assoc, ← Real.exp_add,
    show -((b - a) * (n : ℝ)) + -a * n = -b * n by ring] at h
  exact h

/-- A single time works for every centre in the Pesin block: the source
patches shrink in the reference chart and exact holonomy errors fit inside
the reserve between the two intrinsic radii. -/
theorem eventually_transverse_model_patch_scales
    {δ β τ m c r₀ B D P σ r : ℝ} (hδ : 0 < δ) (hβ : β ∈ Set.Ioc 0 1)
    (hτ : 0 < τ) (hm : 0 < m) (hc : 0 < c) (hr₀ : 0 < r₀)
    (hrc : r₀ ≤ c * τ ^ (2 * β⁻¹)) (hrτ : r₀ ≤ τ / 4)
    (hr : 0 < r) (hσ : (4 + 2 * β⁻¹) * δ + 2 * δ < σ) :
    let a := (4 + 2 * β⁻¹) * δ
    ∀ᶠ n : ℕ in atTop,
      let s := r₀ * Real.exp (-a * n)
      let ρ := (m * τ * r₀ / 24) * Real.exp (-(a + δ) * n)
      0 < s ∧ 0 < ρ ∧
      (∀ R, τ * Real.exp (-δ * n) ≤ R → s ≤ c * R ^ (2 * β⁻¹) ∧
        (Real.exp δ + δ) ^ n * s ≤ Real.exp (-δ * n) * R / 4 ∧ 24 * ρ ≤ m * R * s) ∧
      2 * (Real.exp δ + δ) ^ n * s < r ∧
      B * ((τ⁻¹ * D) * Real.exp (-(σ - δ) * n)) ≤ ρ / 4 ∧
      P * Real.exp (-σ * n) ≤ s / 3 := by
  intro a
  have hβ' : 0 < β⁻¹ := inv_pos.mpr hβ.1
  have ha : 2 * δ < a := by dsimp [a]; nlinarith only [hδ, mul_pos hβ' hδ]
  have hRho : 0 < m * τ * r₀ / 24 := by positivity
  have hRateShift : a + δ < σ - δ := by dsimp [a] at *; linarith
  have hσ' : a < σ := by dsimp [a] at *; linarith
  have hGrow : Real.exp δ + δ ≤ Real.exp (2 * δ) := by
    rw [two_mul, Real.exp_add]
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (Real.exp_pos δ).le
    have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_exp hδ.le) hδ.le
    linarith
  filter_upwards [eventually_exp_mul_lt_of_rate_lt (a := 0) (b := a - 2 * δ) (K := 2 * r₀)
      (sub_pos.mpr ha) hr,
    eventually_exp_mul_lt_of_rate_lt (K := B * (τ⁻¹ * D)) hRateShift (div_pos hRho (by norm_num : (0 : ℝ) < 4)),
    eventually_exp_mul_lt_of_rate_lt (K := P) hσ' (div_pos hr₀ (by norm_num : (0 : ℝ) < 3))]
    with n hn hShift hAnchor
  refine ⟨mul_pos hr₀ (Real.exp_pos _), mul_pos hRho (Real.exp_pos _), ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨hS, hT⟩ := exponential_transverse_parameter_radius hδ.le hβ hτ hc hr₀ hrc hrτ hR
    refine ⟨hS, hT, ?_⟩
    calc
      _ = m * (τ * Real.exp (-δ * n)) * (r₀ * Real.exp (-a * n)) := by
        rw [show -(a + δ) * (n : ℝ) = -δ * n + -a * n by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hm.le) (by positivity)
  · calc
      _ ≤ 2 * Real.exp (2 * δ) ^ n * (r₀ * Real.exp (-a * n)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hGrow _) (by norm_num))
          (by positivity)
      _ = (2 * r₀) * Real.exp (-(a - 2 * δ) * n) := by
        rw [← Real.exp_nat_mul, show -(a - 2 * δ) * (n : ℝ) = (n : ℝ) * (2 * δ) + -a * n by ring, Real.exp_add]
        ring
      _ < _ := by simpa using hn
  · convert hShift.le using 1 <;> ring
  · convert hAnchor.le using 1
    ring

/-- The box-scale hypotheses admit exponential choices at every positive
Hölder exponent. -/
theorem exists_boxScales_of_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ l r ξ : ℕ → ℝ, BoxScales γ l r ξ := by
  let e (a : ℝ) (n : ℕ) := Real.exp (-(a * n))
  have hT {a : ℝ} (ha : 0 < a) : Tendsto (e a) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have hO {a b : ℝ} (hab : a < b) : SmallO (e b) (e a) := by
    unfold SmallO
    convert hT (sub_pos.mpr hab) using 1
    funext n
    simp only [e, ← Real.exp_sub]
    congr 1
    ring
  refine ⟨e (1 + 2 * γ / 3), e (1 + γ / 3), e 1, fun n => ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩,
    hT zero_lt_one, ?_, hO (by linarith), hO (by linarith)⟩
  have hEq : (fun n => e 1 n ^ (1 + γ)) = e (1 + γ) := by
    funext n
    simp only [e, ← Real.exp_mul]
    congr 1
    ring
  rw [hEq]
  exact hO (by linarith)

end RenormalisationCLT.Pesin.Maldonado
