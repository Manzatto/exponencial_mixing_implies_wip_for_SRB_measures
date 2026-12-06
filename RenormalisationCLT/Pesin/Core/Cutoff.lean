import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Lipschitz extension by radial retraction (the "cutoff" step of Pesin theory)

In a real normed space `E`, the radial retraction onto the closed ball of radius `ρ`
is `2`-Lipschitz.  Composing with it extends a map which is `δ`-Lipschitz on the ball
(e.g. a `C¹` map whose derivative has norm `≤ δ` on the ball, by the mean value
theorem) to a globally `2δ`-Lipschitz map agreeing with it on the ball.  This replaces
the usual smooth bump-function cutoff.
-/

noncomputable section
namespace RenormalisationCLT.PesinCore
open scoped NNReal
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial retraction onto the closed ball of radius `ρ`. -/
def radialRetraction (ρ : ℝ) (x : E) : E :=
  if ‖x‖ ≤ ρ then x else (ρ / ‖x‖) • x

theorem radialRetraction_of_le {ρ : ℝ} {x : E} (hx : ‖x‖ ≤ ρ) : radialRetraction ρ x = x := by
  simp [radialRetraction, hx]

theorem norm_radialRetraction_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    ‖radialRetraction ρ x‖ ≤ ρ := by
  unfold radialRetraction
  split_ifs with h
  · exact h
  · push Not at h
    have hx : 0 < ‖x‖ := hρ.trans_lt h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ hx.le),
      div_mul_cancel₀ _ hx.ne']

theorem radialRetraction_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : radialRetraction ρ (0 : E) = 0 :=
  radialRetraction_of_le (by simpa using hρ)

private theorem radialRetraction_aux {ρ : ℝ} (hρ : 0 ≤ ρ) {x y : E} (hxy : ‖y‖ ≤ ‖x‖) :
    ‖radialRetraction ρ x - radialRetraction ρ y‖ ≤ 2 * ‖x - y‖ := by
  have hdiff : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  by_cases hx : ‖x‖ ≤ ρ
  · rw [radialRetraction_of_le hx, radialRetraction_of_le (hxy.trans hx)]
    linarith [norm_nonneg (x - y)]
  push Not at hx
  have hX : 0 < ‖x‖ := hρ.trans_lt hx
  set t := ρ / ‖x‖ with ht
  have ht0 : 0 ≤ t := div_nonneg hρ hX.le
  have ht1 : t ≤ 1 := (div_le_one hX).2 hx.le
  have htX : t * ‖x‖ = ρ := div_mul_cancel₀ _ hX.ne'
  have hrx : radialRetraction ρ x = t • x := by simp [radialRetraction, not_le.2 hx, ht]
  -- `radialRetraction ρ y = c • y`
  obtain ⟨c, hry, hc⟩ : ∃ c : ℝ, radialRetraction ρ y = c • y ∧ |t - c| * ‖y‖ ≤ ‖x‖ - ‖y‖ := by
    by_cases hy : ‖y‖ ≤ ρ
    · refine ⟨1, by simp [radialRetraction_of_le hy], ?_⟩
      rw [abs_of_nonpos (by linarith)]
      nlinarith [norm_nonneg y]
    · push Not at hy
      have hY : 0 < ‖y‖ := hρ.trans_lt hy
      refine ⟨ρ / ‖y‖, by simp [radialRetraction, not_le.2 hy], ?_⟩
      have hcY : ρ / ‖y‖ * ‖y‖ = ρ := div_mul_cancel₀ _ hY.ne'
      have htc : t ≤ ρ / ‖y‖ := div_le_div_of_nonneg_left hρ hY hxy
      rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, hcY]
      -- ρ - t * ‖y‖ ≤ ‖x‖ - ‖y‖
      nlinarith [norm_nonneg y]
  rw [hrx, hry]
  calc ‖t • x - c • y‖ = ‖t • (x - y) + (t - c) • y‖ := by
        congr 1; rw [smul_sub, sub_smul]; abel
    _ ≤ ‖t • (x - y)‖ + ‖(t - c) • y‖ := norm_add_le _ _
    _ = t * ‖x - y‖ + |t - c| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0]
    _ ≤ 1 * ‖x - y‖ + (‖x‖ - ‖y‖) :=
        add_le_add (mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)) hc
    _ ≤ 2 * ‖x - y‖ := by linarith

/-- The radial retraction is `2`-Lipschitz. -/
theorem lipschitzWith_radialRetraction {ρ : ℝ} (hρ : 0 ≤ ρ) :
    LipschitzWith 2 (radialRetraction (E := E) ρ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact radialRetraction_aux hρ h
  · rw [← norm_neg, neg_sub, ← norm_neg (x - y), neg_sub]
    exact radialRetraction_aux hρ h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- **Cutoff/extension lemma.** A map that is `δ`-Lipschitz on the closed ball of radius
`ρ` agrees on that ball with a globally `2δ`-Lipschitz map, namely `g ∘ radialRetraction ρ`. -/
theorem lipschitz_extension {ρ : ℝ} (hρ : 0 ≤ ρ) {δ : ℝ≥0} {g : E → F}
    (hg : LipschitzOnWith δ g (closedBall 0 ρ)) :
    LipschitzWith (2 * δ) (g ∘ radialRetraction ρ) ∧
      ∀ x, ‖x‖ ≤ ρ → (g ∘ radialRetraction ρ) x = g x := by
  refine ⟨?_, fun x hx => by simp [radialRetraction_of_le hx]⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have mem : ∀ z : E, radialRetraction ρ z ∈ closedBall (0 : E) ρ := fun z => by
    simpa using norm_radialRetraction_le hρ z
  calc dist (g (radialRetraction ρ x)) (g (radialRetraction ρ y))
      ≤ δ * dist (radialRetraction ρ x) (radialRetraction ρ y) :=
        hg.dist_le_mul _ (mem x) _ (mem y)
    _ ≤ δ * (2 * dist x y) := by
        refine mul_le_mul_of_nonneg_left ?_ δ.coe_nonneg
        simpa using (lipschitzWith_radialRetraction hρ).dist_le_mul x y
    _ = ((2 * δ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- `C¹`-version of the cutoff: if `g` is differentiable on the closed ball of radius `ρ`
with `‖Dg‖ ≤ δ` there, then `g ∘ radialRetraction ρ` is globally `2δ`-Lipschitz and agrees
with `g` on the ball. -/
theorem lipschitz_extension_of_fderiv {ρ : ℝ} (hρ : 0 ≤ ρ) {δ : ℝ≥0} {g : E → F}
    (hdiff : ∀ x ∈ closedBall (0 : E) ρ, DifferentiableAt ℝ g x)
    (hbound : ∀ x ∈ closedBall (0 : E) ρ, ‖fderiv ℝ g x‖₊ ≤ δ) :
    LipschitzWith (2 * δ) (g ∘ radialRetraction ρ) ∧
      ∀ x, ‖x‖ ≤ ρ → (g ∘ radialRetraction ρ) x = g x :=
  lipschitz_extension hρ ((convex_closedBall (0 : E) ρ).lipschitzOnWith_of_nnNorm_fderiv_le
    hdiff hbound)

end RenormalisationCLT.PesinCore
