import Mathlib

/-! Hölder estimates from finite approximations with exponential errors. -/

open Set Metric Filter Topology

namespace RenormalisationCLT.PesinCharts

variable {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]

/-- An estimate with a decreasing error and an increasing Hölder constant gives a
Hölder estimate by choosing the length of the approximation from the distance. -/
theorem holder_of_exponential_error_at {S : Set X} {f : X → V}
    {a b β A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (herror : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 →
      ‖f x - f y‖ ≤ A * Real.exp (-(a * n)) + B * Real.exp (b * n) * dist x y ^ β) :
    ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 →
      ‖f x - f y‖ ≤ (A * Real.exp a + B) * dist x y ^ min (a * (β / (2 * b))) (β / 2) := by
  let s := β / (2 * b)
  let α := min (a * s) (β / 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α ≤ a * s := min_le_left _ _
  have hα₂ : α ≤ β / 2 := min_le_right _ _
  intro x hx y hy hd₁
  let d := dist x y
  have hd₀ : 0 ≤ d := dist_nonneg
  rcases hd₀.eq_or_lt with heq | hd
  · have hdEq : d = 0 := heq.symm
    have hlim : Tendsto (fun n : ℕ => A * Real.exp (-(a * n))) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => a * n) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop ha
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul A
    have hbound (n : ℕ) : ‖f x - f y‖ ≤ A * Real.exp (-(a * n)) := by
      have h := herror n x hx y hy hd₁
      change ‖f x - f y‖ ≤ _ + B * Real.exp (b * n) * d ^ β at h
      rwa [hdEq, Real.zero_rpow hβ.ne', mul_zero, add_zero] at h
    have hz : ‖f x - f y‖ ≤ 0 := ge_of_tendsto' hlim hbound
    change ‖f x - f y‖ ≤ (A * Real.exp a + B) * d ^ α
    rwa [hdEq, Real.zero_rpow hα.ne', mul_zero]
  · let t := -(Real.log d) * s
    let n := ⌊t⌋₊
    have ht : 0 ≤ t := mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hd₀ hd₁)) hs.le
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
    have htn : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hsprod : b * s = β / 2 := by
      dsimp [s]
      field_simp
    have hdecay : Real.exp (-(a * n)) ≤ Real.exp a * d ^ (a * s) := by
      rw [Real.rpow_def_of_pos hd, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left htn.le ha.le
      dsimp [t] at hh
      nlinarith
    have hgrowth : Real.exp (b * n) * d ^ β ≤ d ^ (β / 2) := by
      rw [Real.rpow_def_of_pos hd, Real.rpow_def_of_pos hd, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        b * (n : ℝ) + Real.log d * β ≤ b * t + Real.log d * β :=
          add_le_add (mul_le_mul_of_nonneg_left hnt hb.le) le_rfl
        _ = Real.log d * (β / 2) := by
          dsimp [t]
          rw [show b * (-Real.log d * s) = -Real.log d * (b * s) by ring, hsprod]
          ring
    have hA' : A * Real.exp (-(a * n)) ≤ A * (Real.exp a * d ^ α) :=
      mul_le_mul_of_nonneg_left (hdecay.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hα₁) (Real.exp_pos _).le)) hA
    have hB' : B * Real.exp (b * n) * d ^ β ≤ B * d ^ α := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hgrowth.trans (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hα₂)) hB
    calc
      ‖f x - f y‖ ≤ A * Real.exp (-(a * n)) + B * Real.exp (b * n) * d ^ β :=
        herror n x hx y hy hd₁
      _ ≤ A * (Real.exp a * d ^ α) + B * d ^ α := add_le_add hA' hB'
      _ = _ := by ring

/-- An exponentially improving approximation supplies a positive Hölder exponent
at most the exponent of the approximants. -/
theorem holder_of_exponential_error {S : Set X} {f : X → V}
    {a b β A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (herror : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S,
      ‖f x - f y‖ ≤ A * Real.exp (-(a * n)) + B * Real.exp (b * n) * dist x y ^ β) :
    ∃ α > 0, α ≤ β ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 →
      ‖f x - f y‖ ≤ (A * Real.exp a + B) * dist x y ^ α :=
  ⟨min (a * (β / (2 * b))) (β / 2), by positivity,
    (min_le_right _ _).trans (by linarith),
    holder_of_exponential_error_at ha hb hβ hA hB (fun n x hx y hy _ => herror n x hx y hy)⟩

/-- Uniform exponential approximation gives a Hölder estimate when the Hölder
constants of the approximants grow at most exponentially. -/
theorem holder_of_exponential_approximation {S : Set X} {f : X → V} (g : ℕ → X → V)
    {a b β A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (happrox : ∀ n : ℕ, ∀ x ∈ S, ‖f x - g n x‖ ≤ A * Real.exp (-(a * n)))
    (hholder : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S,
      ‖g n x - g n y‖ ≤ B * Real.exp (b * n) * dist x y ^ β) :
    ∃ α > 0, α ≤ β ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 →
      ‖f x - f y‖ ≤ (2 * A * Real.exp a + B) * dist x y ^ α := by
  apply holder_of_exponential_error ha hb hβ (by positivity : 0 ≤ 2 * A) hB
  intro n x hx y hy
  have htriangle : ‖f x - f y‖ ≤ ‖f x - g n x‖ + ‖g n x - g n y‖ + ‖f y - g n y‖ := by
    simpa only [dist_eq_norm, norm_sub_rev (g n y) (f y)] using
      dist_triangle4 (f x) (g n x) (g n y) (f y)
  linarith only [htriangle, happrox n x hx, happrox n y hy, hholder n x hx y hy]

end RenormalisationCLT.PesinCharts
