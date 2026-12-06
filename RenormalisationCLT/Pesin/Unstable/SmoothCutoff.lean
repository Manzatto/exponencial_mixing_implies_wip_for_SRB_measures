import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smooth cutoff (the `C¹` / `C^{1+β}` version of the cutoff step of Pesin theory)

`Core/Cutoff.lean` globalises a map controlled on a ball by composing with the radial
retraction; the result is only Lipschitz.  Here we globalise by multiplying with a smooth bump:
`h = ψ • g`, where `ψ = 1` on the closed `ρ`-ball and `ψ = 0` outside the open `2ρ`-ball.

* `IsCutoffProfile ψ ρ c₁ c₂`: the properties of a cutoff profile at scale `ρ`:
  `C¹`, values in `[0,1]`, `ψ = 1` on `‖x‖ ≤ ρ`, `ψ = 0` on `‖x‖ ≥ 2ρ`, `‖Dψ‖ ≤ c₁/ρ` and
  `‖Dψ x - Dψ y‖ ≤ c₂/ρ² ‖x - y‖`.
* Generic estimates (`IsCutoffProfile.*`): if `g` is `C¹` near the closed `2ρ`-ball, `g 0 = 0`,
  `‖Dg‖ ≤ δ` and `Dg` is `β`-Hölder with constant `H` on that ball (`0 ≤ β ≤ 1`), then
  `ψ • g` is `C¹` on the whole space, `‖D(ψ • g)‖ ≤ (1 + 2c₁) δ` everywhere and
  `D(ψ • g)` is globally `β`-Hölder with constant `H + 8 (c₁ + c₂) δ / ρ^β`.
* `stdBump E`: a fixed smooth bump on the finite-dimensional normed space `E` (for its own
  norm, e.g. the max norm on a product; no smoothness of the norm is needed, we use Mathlib's
  `ContDiffBump`), equal to `1` on the closed unit ball and `0` off the open `2`-ball.
  Its constants are `bumpC1 E = sup ‖Dφ‖` and `bumpC2 E = sup ‖D²φ‖`.
* `bumpScaled E ρ x = stdBump E (ρ⁻¹ • x)` is a cutoff profile at scale `ρ` with constants
  `bumpC1 E`, `bumpC2 E` (`isCutoffProfile_bumpScaled`).
* `smoothCutoff ρ g = bumpScaled E ρ • g` with the main statements `smoothCutoff_eq`,
  `contDiff_smoothCutoff`, `norm_fderiv_smoothCutoff_le`, `lipschitzWith_smoothCutoff`,
  `holder_fderiv_smoothCutoff`.
-/

noncomputable section
namespace RenormalisationCLT.PesinCore
open scoped NNReal Topology
open Metric Filter

/-- An elementary inequality: for `0 ≤ X ≤ 4` and `0 ≤ β ≤ 1`, `X ≤ 4 X^β`. -/
theorem le_four_mul_rpow {X β : ℝ} (hX0 : 0 ≤ X) (hX4 : X ≤ 4) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    X ≤ 4 * X ^ β := by
  rcases le_or_gt X 1 with h1 | h1
  · rcases hX0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : X ^ (1 : ℝ) ≤ X ^ β := Real.rpow_le_rpow_of_exponent_ge h0 h1 hβ1
      rw [Real.rpow_one] at this
      have : 0 ≤ X ^ β := Real.rpow_nonneg hX0 β
      linarith
  · have : 1 ≤ X ^ β := Real.one_le_rpow h1.le hβ0
    linarith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A cutoff profile at scale `ρ` with derivative constants `c₁, c₂`. -/
structure IsCutoffProfile (ψ : E → ℝ) (ρ c₁ c₂ : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 ψ
  nonneg : ∀ x, 0 ≤ ψ x
  le_one : ∀ x, ψ x ≤ 1
  eq_one : ∀ x, ‖x‖ ≤ ρ → ψ x = 1
  eq_zero : ∀ x, 2 * ρ ≤ ‖x‖ → ψ x = 0
  fderiv_le : ∀ x, ‖fderiv ℝ ψ x‖ ≤ c₁ / ρ
  fderiv_sub_le : ∀ x y, ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ ≤ c₂ / ρ ^ 2 * ‖x - y‖
  c₁_nonneg : 0 ≤ c₁
  c₂_nonneg : 0 ≤ c₂

namespace IsCutoffProfile

variable {ψ : E → ℝ} {ρ c₁ c₂ : ℝ} (hψ : IsCutoffProfile ψ ρ c₁ c₂)
include hψ

theorem differentiable : Differentiable ℝ ψ := hψ.contDiff.differentiable one_ne_zero

theorem c₁_div_nonneg : 0 ≤ c₁ / ρ := (norm_nonneg _).trans (hψ.fderiv_le 0)

theorem abs_le_one (x : E) : ‖ψ x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg x)]; exact hψ.le_one x

theorem norm_sub_le (x y : E) : ‖ψ x - ψ y‖ ≤ c₁ / ρ * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hψ.differentiable z)
    (fun z _ => hψ.fderiv_le z) (Set.mem_univ y) (Set.mem_univ x)

/-- `Dψ = 0` where `ψ = 0` (a global minimum). -/
theorem fderiv_eq_zero {x : E} (hx : 2 * ρ ≤ ‖x‖) : fderiv ℝ ψ x = 0 := by
  refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  rw [hψ.eq_zero x hx]; exact hψ.nonneg y

variable {g : E → F} {δ : ℝ}

omit hψ in
/-- On the closed ball, `‖g x‖ ≤ δ ‖x‖`. -/
theorem norm_le_of_fderiv {R : ℝ} (hg : ∀ x ∈ closedBall (0 : E) R, DifferentiableAt ℝ g x)
    (hg0 : g 0 = 0) (hgD : ∀ x ∈ closedBall (0 : E) R, ‖fderiv ℝ g x‖ ≤ δ) {x : E}
    (hx : x ∈ closedBall (0 : E) R) : ‖g x‖ ≤ δ * ‖x‖ := by
  have h0 : (0 : E) ∈ closedBall (0 : E) R := mem_closedBall_self (dist_nonneg.trans hx)
  have := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le hg hgD h0 hx
  simpa [hg0] using this

/-- Away from the closed `2ρ`-ball, `ψ • g` vanishes near every point. -/
theorem eventuallyEq_zero {x : E} (hx : 2 * ρ < ‖x‖) : (fun y => ψ y • g y) =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  simp [hψ.eq_zero y (le_of_lt hy)]

theorem fderiv_eq_zero_of_lt {x : E} (hx : 2 * ρ < ‖x‖) :
    fderiv ℝ (fun y => ψ y • g y) x = 0 := by
  rw [(hψ.eventuallyEq_zero hx).fderiv_eq]; exact fderiv_const_apply _

theorem hasFDerivAt_smul {x : E} (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun y => ψ y • g y) (ψ x • fderiv ℝ g x + (fderiv ℝ ψ x).smulRight (g x)) x :=
  (hψ.differentiable x).hasFDerivAt.smul hg.hasFDerivAt

variable (hg : ∀ x ∈ closedBall (0 : E) (2 * ρ), ContDiffAt ℝ 1 g x)
include hg

theorem fderiv_smul_of_mem {x : E} (hx : x ∈ closedBall (0 : E) (2 * ρ)) :
    fderiv ℝ (fun y => ψ y • g y) x = ψ x • fderiv ℝ g x + (fderiv ℝ ψ x).smulRight (g x) :=
  (hψ.hasFDerivAt_smul ((hg x hx).differentiableAt one_ne_zero)).fderiv

/-- `ψ • g` is `C¹` on the whole space. -/
theorem contDiff_smul : ContDiff ℝ 1 (fun y => ψ y • g y) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ closedBall (0 : E) (2 * ρ)
  · exact hψ.contDiff.contDiffAt.smul (hg x hx)
  · rw [mem_closedBall, dist_zero_right, not_le] at hx
    exact contDiffAt_const.congr_of_eventuallyEq (hψ.eventuallyEq_zero hx)

theorem differentiable_smul : Differentiable ℝ (fun y => ψ y • g y) :=
  (hψ.contDiff_smul hg).differentiable one_ne_zero

variable (hρ : 0 < ρ) (hg0 : g 0 = 0) (hgD : ∀ x ∈ closedBall (0 : E) (2 * ρ), ‖fderiv ℝ g x‖ ≤ δ)
include hρ hg0 hgD

omit hψ in
theorem norm_le_two_rho {x : E} (hx : x ∈ closedBall (0 : E) (2 * ρ)) :
    ‖g x‖ ≤ 2 * ρ * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hgD 0 (by simp; linarith))
  have h := norm_le_of_fderiv (fun y hy => (hg y hy).differentiableAt one_ne_zero) hg0 hgD hx
  rw [mem_closedBall, dist_zero_right] at hx
  nlinarith

/-- **Global derivative bound** `‖D(ψ • g)‖ ≤ (1 + 2 c₁) δ`. -/
theorem norm_fderiv_smul_le (x : E) :
    ‖fderiv ℝ (fun y => ψ y • g y) x‖ ≤ (1 + 2 * c₁) * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hgD 0 (by simp; linarith))
  have hc₁ := hψ.c₁_nonneg
  by_cases hx : x ∈ closedBall (0 : E) (2 * ρ)
  · rw [hψ.fderiv_smul_of_mem hg hx]
    have h1 : ‖ψ x • fderiv ℝ g x‖ ≤ δ := by
      rw [norm_smul]
      calc ‖ψ x‖ * ‖fderiv ℝ g x‖ ≤ 1 * δ :=
            mul_le_mul (hψ.abs_le_one x) (hgD x hx) (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    have h2 : ‖(fderiv ℝ ψ x).smulRight (g x)‖ ≤ 2 * c₁ * δ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ ψ x‖ * ‖g x‖ ≤ c₁ / ρ * (2 * ρ * δ) :=
            mul_le_mul (hψ.fderiv_le x) (norm_le_two_rho hg hρ hg0 hgD hx) (norm_nonneg _)
              hψ.c₁_div_nonneg
        _ = 2 * c₁ * δ := by field_simp
    calc _ ≤ ‖ψ x • fderiv ℝ g x‖ + ‖(fderiv ℝ ψ x).smulRight (g x)‖ := norm_add_le _ _
      _ ≤ δ + 2 * c₁ * δ := add_le_add h1 h2
      _ = (1 + 2 * c₁) * δ := by ring
  · rw [mem_closedBall, dist_zero_right, not_le] at hx
    rw [hψ.fderiv_eq_zero_of_lt hx, norm_zero]; positivity

variable {H β : ℝ} (hH0 : 0 ≤ H) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
  (hH : ∀ x ∈ closedBall (0 : E) (2 * ρ), ∀ y ∈ closedBall (0 : E) (2 * ρ),
    ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x - y‖ ^ β)
include hβ0 hβ1 hH

/-- Hölder estimate for `D(ψ • g)` on the closed `2ρ`-ball. -/
theorem holder_fderiv_smul_of_mem {x y : E} (hx : x ∈ closedBall (0 : E) (2 * ρ))
    (hy : y ∈ closedBall (0 : E) (2 * ρ)) :
    ‖fderiv ℝ (fun z => ψ z • g z) x - fderiv ℝ (fun z => ψ z • g z) y‖ ≤
      (H + 8 * (c₁ + c₂) * δ / ρ ^ β) * ‖x - y‖ ^ β := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hgD 0 (by simp; linarith))
  have hc₁ := hψ.c₁_nonneg
  rw [hψ.fderiv_smul_of_mem hg hx, hψ.fderiv_smul_of_mem hg hy]
  set d := ‖x - y‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd4 : d ≤ 4 * ρ := by
    rw [mem_closedBall, dist_zero_right] at hx hy
    calc d ≤ ‖x‖ + ‖y‖ := _root_.norm_sub_le x y
      _ ≤ 4 * ρ := by linarith
  -- the second-derivative constant is nonnegative as soon as it is used
  have hc₂d : 0 ≤ c₂ / ρ ^ 2 * d := (norm_nonneg _).trans (hψ.fderiv_sub_le x y)
  have e : (ψ x • fderiv ℝ g x + (fderiv ℝ ψ x).smulRight (g x)) -
      (ψ y • fderiv ℝ g y + (fderiv ℝ ψ y).smulRight (g y)) =
      ψ x • (fderiv ℝ g x - fderiv ℝ g y) + (ψ x - ψ y) • fderiv ℝ g y +
        (fderiv ℝ ψ x - fderiv ℝ ψ y).smulRight (g x) +
        (fderiv ℝ ψ y).smulRight (g x - g y) := by
    ext v
    simp only [sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, smul_sub, sub_smul]
    abel
  rw [e]
  have t1 : ‖ψ x • (fderiv ℝ g x - fderiv ℝ g y)‖ ≤ H * d ^ β := by
    rw [norm_smul]
    calc _ ≤ 1 * (H * d ^ β) :=
          mul_le_mul (hψ.abs_le_one x) (hH x hx y hy) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have t2 : ‖(ψ x - ψ y) • fderiv ℝ g y‖ ≤ c₁ / ρ * d * δ := by
    rw [norm_smul]
    exact mul_le_mul (hψ.norm_sub_le x y) (hgD y hy) (norm_nonneg _)
      (mul_nonneg hψ.c₁_div_nonneg hd0)
  have t3 : ‖(fderiv ℝ ψ x - fderiv ℝ ψ y).smulRight (g x)‖ ≤ c₂ / ρ ^ 2 * d * (2 * ρ * δ) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hψ.fderiv_sub_le x y) (norm_le_two_rho hg hρ hg0 hgD hx)
      (norm_nonneg _) hc₂d
  have t4 : ‖(fderiv ℝ ψ y).smulRight (g x - g y)‖ ≤ c₁ / ρ * (δ * d) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine mul_le_mul (hψ.fderiv_le y) ?_ (norm_nonneg _) hψ.c₁_div_nonneg
    exact (convex_closedBall (0 : E) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hg z hz).differentiableAt one_ne_zero) hgD hy hx
  -- combine
  have hsum : c₁ / ρ * d * δ + c₂ / ρ ^ 2 * d * (2 * ρ * δ) + c₁ / ρ * (δ * d) =
      2 * (c₁ + c₂) * δ * (d / ρ) := by
    field_simp; ring
  have hX : d / ρ ≤ 4 * (d ^ β / ρ ^ β) := by
    rw [← Real.div_rpow hd0 hρ.le]
    exact le_four_mul_rpow (div_nonneg hd0 hρ.le) ((div_le_iff₀ hρ).2 (by linarith)) hβ0 hβ1
  have hc₁₂ : 0 ≤ 2 * (c₁ + c₂) * δ := by have := hψ.c₂_nonneg; positivity
  calc _ ≤ ‖ψ x • (fderiv ℝ g x - fderiv ℝ g y) + (ψ x - ψ y) • fderiv ℝ g y +
          (fderiv ℝ ψ x - fderiv ℝ ψ y).smulRight (g x)‖ +
          ‖(fderiv ℝ ψ y).smulRight (g x - g y)‖ := norm_add_le _ _
    _ ≤ ‖ψ x • (fderiv ℝ g x - fderiv ℝ g y)‖ + ‖(ψ x - ψ y) • fderiv ℝ g y‖ +
          ‖(fderiv ℝ ψ x - fderiv ℝ ψ y).smulRight (g x)‖ +
          ‖(fderiv ℝ ψ y).smulRight (g x - g y)‖ := by
        gcongr; exact norm_add₃_le
    _ ≤ H * d ^ β + c₁ / ρ * d * δ + c₂ / ρ ^ 2 * d * (2 * ρ * δ) + c₁ / ρ * (δ * d) := by
        gcongr
    _ = H * d ^ β + 2 * (c₁ + c₂) * δ * (d / ρ) := by rw [← hsum]; ring
    _ ≤ H * d ^ β + 2 * (c₁ + c₂) * δ * (4 * (d ^ β / ρ ^ β)) := by gcongr
    _ = (H + 8 * (c₁ + c₂) * δ / ρ ^ β) * d ^ β := by ring

include hH0 in
/-- **Global Hölder estimate** for `D(ψ • g)`: constant `H + 8 (c₁ + c₂) δ / ρ^β`. -/
theorem holder_fderiv_smul (x y : E) :
    ‖fderiv ℝ (fun z => ψ z • g z) x - fderiv ℝ (fun z => ψ z • g z) y‖ ≤
      (H + 8 * (c₁ + c₂) * δ / ρ ^ β) * ‖x - y‖ ^ β := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hgD 0 (by simp; linarith))
  have hK : 0 ≤ H + 8 * (c₁ + c₂) * δ / ρ ^ β := by
    have := hψ.c₁_nonneg; have := hψ.c₂_nonneg; positivity
  set K := H + 8 * (c₁ + c₂) * δ / ρ ^ β with hKdef
  have mixed : ∀ p q : E, p ∈ closedBall (0 : E) (2 * ρ) → 2 * ρ < ‖q‖ →
      ‖fderiv ℝ (fun z => ψ z • g z) p - fderiv ℝ (fun z => ψ z • g z) q‖ ≤
        K * ‖p - q‖ ^ β := by
    intro p q hp hq
    have hp' : ‖p‖ ≤ 2 * ρ := by simpa using hp
    obtain ⟨t, ht, hteq⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖p + t • (q - p)‖ = 2 * ρ := by
      have hc : ContinuousOn (fun t : ℝ => ‖p + t • (q - p)‖) (Set.Icc 0 1) := by fun_prop
      have := intermediate_value_Icc zero_le_one hc
      exact this ⟨by simpa using hp', by simpa using hq.le⟩
    set q' := p + t • (q - p) with hq'def
    have hq' : q' ∈ closedBall (0 : E) (2 * ρ) := by
      rw [mem_closedBall, dist_zero_right, hteq]
    have hDq' : fderiv ℝ (fun z => ψ z • g z) q' = 0 := by
      rw [hψ.fderiv_smul_of_mem hg hq', hψ.eq_zero q' hteq.ge, hψ.fderiv_eq_zero hteq.ge]
      simp
    rw [hψ.fderiv_eq_zero_of_lt hq, ← hDq']
    calc _ ≤ K * ‖p - q'‖ ^ β := hψ.holder_fderiv_smul_of_mem hg hρ hg0 hgD hβ0 hβ1 hH hp hq'
      _ ≤ K * ‖p - q‖ ^ β := by
        gcongr
        have : p - q' = t • (p - q) := by
          rw [hq'def, smul_sub, smul_sub]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  by_cases hx : x ∈ closedBall (0 : E) (2 * ρ) <;> by_cases hy : y ∈ closedBall (0 : E) (2 * ρ)
  · exact hψ.holder_fderiv_smul_of_mem hg hρ hg0 hgD hβ0 hβ1 hH hx hy
  · exact mixed x y hx (by simpa using hy)
  · rw [norm_sub_rev, norm_sub_rev x y]; exact mixed y x hy (by simpa using hx)
  · rw [hψ.fderiv_eq_zero_of_lt (by simpa using hx), hψ.fderiv_eq_zero_of_lt (by simpa using hy),
      sub_zero, norm_zero]
    positivity

end IsCutoffProfile

/-! ### The standard bump and its rescalings -/

section Bump

variable (E) [FiniteDimensional ℝ E]

/-- The standard smooth bump on `E` (for the given norm of `E`): `1` on the closed unit ball,
`0` off the open ball of radius `2`, values in `[0, 1]`. -/
def stdBump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

theorem contDiff_stdBump : ContDiff ℝ 2 (stdBump E) := by
  simpa using (stdBump E).contDiff (n := 2)

theorem contDiff_fderiv_stdBump : ContDiff ℝ 1 (fderiv ℝ (stdBump E)) :=
  (contDiff_stdBump E).fderiv_right (by norm_num)

theorem bddAbove_fderiv_stdBump :
    BddAbove (Set.range fun x => ‖fderiv ℝ (stdBump E) x‖) := by
  obtain ⟨C, hC⟩ := ((contDiff_stdBump E).continuous_fderiv two_ne_zero).bounded_above_of_compact_support
    ((stdBump E).hasCompactSupport.fderiv ℝ)
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

theorem bddAbove_fderiv_fderiv_stdBump :
    BddAbove (Set.range fun x => ‖fderiv ℝ (fderiv ℝ (stdBump E)) x‖) := by
  obtain ⟨C, hC⟩ := ((contDiff_fderiv_stdBump E).continuous_fderiv one_ne_zero
    ).bounded_above_of_compact_support (((stdBump E).hasCompactSupport.fderiv ℝ).fderiv ℝ)
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

/-- First-derivative constant of the standard bump: `sup ‖Dφ‖`. -/
def bumpC1 : ℝ := ⨆ x, ‖fderiv ℝ (stdBump E) x‖

/-- Second-derivative constant of the standard bump: `sup ‖D²φ‖`. -/
def bumpC2 : ℝ := ⨆ x, ‖fderiv ℝ (fderiv ℝ (stdBump E)) x‖

theorem norm_fderiv_stdBump_le (x : E) : ‖fderiv ℝ (stdBump E) x‖ ≤ bumpC1 E :=
  le_ciSup (bddAbove_fderiv_stdBump E) x

theorem norm_fderiv_fderiv_stdBump_le (x : E) :
    ‖fderiv ℝ (fderiv ℝ (stdBump E)) x‖ ≤ bumpC2 E :=
  le_ciSup (bddAbove_fderiv_fderiv_stdBump E) x

theorem bumpC1_nonneg : 0 ≤ bumpC1 E := (norm_nonneg _).trans (norm_fderiv_stdBump_le E 0)

theorem bumpC2_nonneg : 0 ≤ bumpC2 E := by
  have := norm_fderiv_fderiv_stdBump_le E 0
  exact le_trans (by positivity) this

/-- `bumpC1` as a nonnegative real. -/
def bumpC1nn : ℝ≥0 := ⟨bumpC1 E, bumpC1_nonneg E⟩

@[simp] theorem coe_bumpC1nn : (bumpC1nn E : ℝ) = bumpC1 E := rfl

theorem norm_fderiv_stdBump_sub_le (x y : E) :
    ‖fderiv ℝ (stdBump E) x - fderiv ℝ (stdBump E) y‖ ≤ bumpC2 E * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (contDiff_fderiv_stdBump E).differentiable one_ne_zero z)
    (fun z _ => norm_fderiv_fderiv_stdBump_le E z) (Set.mem_univ y) (Set.mem_univ x)

/-- The standard bump rescaled to `ρ`: `1` on the closed `ρ`-ball, `0` off the open
`2ρ`-ball. -/
def bumpScaled (ρ : ℝ) (x : E) : ℝ := stdBump E (ρ⁻¹ • x)

theorem hasFDerivAt_bumpScaled (ρ : ℝ) (x : E) :
    HasFDerivAt (bumpScaled E ρ) (ρ⁻¹ • fderiv ℝ (stdBump E) (ρ⁻¹ • x)) x := by
  have h1 : HasFDerivAt (fun y : E => ρ⁻¹ • y) (ρ⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul ρ⁻¹
  have h2 := ((contDiff_stdBump E).differentiable two_ne_zero (ρ⁻¹ • x)).hasFDerivAt.comp x h1
  refine HasFDerivAt.congr_fderiv (f := bumpScaled E ρ) h2 ?_
  ext v
  simp

theorem fderiv_bumpScaled (ρ : ℝ) (x : E) :
    fderiv ℝ (bumpScaled E ρ) x = ρ⁻¹ • fderiv ℝ (stdBump E) (ρ⁻¹ • x) :=
  (hasFDerivAt_bumpScaled E ρ x).fderiv

/-- The rescaled standard bump is a cutoff profile at scale `ρ` with constants
`bumpC1 E`, `bumpC2 E`. -/
theorem isCutoffProfile_bumpScaled {ρ : ℝ} (hρ : 0 < ρ) :
    IsCutoffProfile (bumpScaled E ρ) ρ (bumpC1 E) (bumpC2 E) where
  contDiff := ((contDiff_stdBump E).of_le (by norm_num)).comp (contDiff_id.const_smul ρ⁻¹)
  nonneg _ := (stdBump E).nonneg
  le_one _ := (stdBump E).le_one
  eq_one x hx := by
    refine (stdBump E).one_of_mem_closedBall ?_
    show dist (ρ⁻¹ • x) 0 ≤ 1
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← div_eq_inv_mul,
      div_le_one hρ]
    exact hx
  eq_zero x hx := by
    refine (stdBump E).zero_of_le_dist ?_
    show 2 ≤ dist (ρ⁻¹ • x) 0
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← div_eq_inv_mul,
      le_div_iff₀ hρ]
    linarith
  fderiv_le x := by
    rw [fderiv_bumpScaled, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (norm_fderiv_stdBump_le E _) hρ.le
  fderiv_sub_le x y := by
    rw [fderiv_bumpScaled, fderiv_bumpScaled, ← smul_sub, norm_smul, norm_inv,
      Real.norm_of_nonneg hρ.le]
    calc ρ⁻¹ * ‖fderiv ℝ (stdBump E) (ρ⁻¹ • x) - fderiv ℝ (stdBump E) (ρ⁻¹ • y)‖
        ≤ ρ⁻¹ * (bumpC2 E * ‖ρ⁻¹ • x - ρ⁻¹ • y‖) := by
          gcongr; exact norm_fderiv_stdBump_sub_le E _ _
      _ = bumpC2 E / ρ ^ 2 * ‖x - y‖ := by
          rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
          field_simp
  c₁_nonneg := bumpC1_nonneg E
  c₂_nonneg := bumpC2_nonneg E

end Bump

/-! ### The smooth cutoff -/

section SmoothCutoff

variable [FiniteDimensional ℝ E]

/-- **Smooth cutoff** of `g` at scale `ρ`: `x ↦ φ(x/ρ) • g x`, with `φ = stdBump E`. -/
def smoothCutoff (ρ : ℝ) (g : E → F) (x : E) : F := bumpScaled E ρ x • g x

variable {ρ : ℝ} {g : E → F}

theorem smoothCutoff_eq (hρ : 0 < ρ) {x : E} (hx : ‖x‖ ≤ ρ) : smoothCutoff ρ g x = g x := by
  simp [smoothCutoff, (isCutoffProfile_bumpScaled E hρ).eq_one x hx]

theorem smoothCutoff_zero (hg0 : g 0 = 0) : smoothCutoff ρ g 0 = 0 := by
  simp [smoothCutoff, hg0]

theorem smoothCutoff_eq_zero (hρ : 0 < ρ) {x : E} (hx : 2 * ρ ≤ ‖x‖) :
    smoothCutoff ρ g x = 0 := by
  simp [smoothCutoff, (isCutoffProfile_bumpScaled E hρ).eq_zero x hx]

variable (hρ : 0 < ρ) (hg : ∀ x ∈ closedBall (0 : E) (2 * ρ), ContDiffAt ℝ 1 g x)
include hρ hg

/-- The smooth cutoff is `C¹` on the whole space. -/
theorem contDiff_smoothCutoff : ContDiff ℝ 1 (smoothCutoff ρ g) :=
  (isCutoffProfile_bumpScaled E hρ).contDiff_smul hg

theorem differentiable_smoothCutoff : Differentiable ℝ (smoothCutoff ρ g) :=
  (contDiff_smoothCutoff hρ hg).differentiable one_ne_zero

variable {δ : ℝ} (hg0 : g 0 = 0) (hgD : ∀ x ∈ closedBall (0 : E) (2 * ρ), ‖fderiv ℝ g x‖ ≤ δ)
include hg0 hgD

/-- **Global derivative bound** for the smooth cutoff: `‖D(smoothCutoff ρ g)‖ ≤ (1 + 2c₁) δ`,
`c₁ = bumpC1 E`. -/
theorem norm_fderiv_smoothCutoff_le (x : E) :
    ‖fderiv ℝ (smoothCutoff ρ g) x‖ ≤ (1 + 2 * bumpC1 E) * δ :=
  (isCutoffProfile_bumpScaled E hρ).norm_fderiv_smul_le hg hρ hg0 hgD x

/-- **Global Hölder bound** for the derivative of the smooth cutoff, with constant
`H + 8 (c₁ + c₂) δ / ρ^β`, `c₁ = bumpC1 E`, `c₂ = bumpC2 E`. -/
theorem holder_fderiv_smoothCutoff {H β : ℝ} (hH0 : 0 ≤ H) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hH : ∀ x ∈ closedBall (0 : E) (2 * ρ), ∀ y ∈ closedBall (0 : E) (2 * ρ),
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x - y‖ ^ β) (x y : E) :
    ‖fderiv ℝ (smoothCutoff ρ g) x - fderiv ℝ (smoothCutoff ρ g) y‖ ≤
      (H + 8 * (bumpC1 E + bumpC2 E) * δ / ρ ^ β) * ‖x - y‖ ^ β :=
  (isCutoffProfile_bumpScaled E hρ).holder_fderiv_smul hg hρ hg0 hgD hH0 hβ0 hβ1 hH x y

omit hg0 hgD in
/-- The smooth cutoff is globally `(1 + 2c₁) δ`-Lipschitz. -/
theorem lipschitzWith_smoothCutoff {δ : ℝ≥0} (hg0 : g 0 = 0)
    (hgD : ∀ x ∈ closedBall (0 : E) (2 * ρ), ‖fderiv ℝ g x‖ ≤ δ) :
    LipschitzWith ((1 + 2 * bumpC1nn E) * δ) (smoothCutoff ρ g) :=
  lipschitzWith_of_nnNorm_fderiv_le (differentiable_smoothCutoff hρ hg) fun x => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]; push_cast
    exact norm_fderiv_smoothCutoff_le hρ hg hg0 hgD x

end SmoothCutoff

end RenormalisationCLT.PesinCore
