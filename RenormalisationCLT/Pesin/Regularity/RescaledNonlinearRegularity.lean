import RenormalisationCLT.Pesin.Core.DominatedUnstable
import RenormalisationCLT.Pesin.Regularity.LyapunovPerronRegularity
import Mathlib.Analysis.Calculus.MeanValue

/-! Exponential rescaling of the higher derivatives in backward Lyapunov–Perron coordinates. -/

open Set Function Metric
open scoped ContDiff NNReal

namespace RenormalisationCLT.PesinCore

private theorem norm_fderiv_le_of_second_deriv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {B : ℝ} (hf : ContDiff ℝ 2 f)
    (hzero : fderiv ℝ f 0 = 0)
    (hB : ∀ y ∈ closedBall 0 ‖x‖, ‖iteratedFDeriv ℝ 2 f y‖ ≤ B) :
    ‖fderiv ℝ f x‖ ≤ B * ‖x‖ := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
  have hx : x ∈ closedBall (0 : E) ‖x‖ := mem_closedBall_zero_iff.mpr le_rfl
  have hz : (0 : E) ∈ closedBall (0 : E) ‖x‖ := mem_closedBall_self (norm_nonneg x)
  have h := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ f) (fun y _ => hd.differentiable one_ne_zero y)
    (fun y hy => by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]
      exact hB y hy) hz hx
  simpa only [hzero, sub_zero] using h

private theorem norm_le_of_second_deriv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {B : ℝ} (hf : ContDiff ℝ 2 f)
    (hzero : f 0 = 0) (hDzero : fderiv ℝ f 0 = 0)
    (hB : ∀ y ∈ closedBall 0 ‖x‖, ‖iteratedFDeriv ℝ 2 f y‖ ≤ B) :
    ‖f x‖ ≤ B * ‖x‖ ^ 2 := by
  have hx : x ∈ closedBall (0 : E) ‖x‖ := mem_closedBall_zero_iff.mpr le_rfl
  have hz : (0 : E) ∈ closedBall (0 : E) ‖x‖ := mem_closedBall_self (norm_nonneg x)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 hz)
  have h := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (f := f) (fun y _ => hf.differentiable (by decide) y)
    (C := B * ‖x‖) (fun y hy =>
      (norm_fderiv_le_of_second_deriv_bound hf hDzero
        (fun z hz' => hB z (closedBall_subset_closedBall
          (mem_closedBall_zero_iff.mp hy) hz'))).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hB₀)) hz hx
  simpa only [hzero, sub_zero, mul_assoc, ← pow_two] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The remainders vanish to first order at the origin. Their higher
derivatives may grow at rate `ε` in the backward index. Rescaling at a
larger rate `γ` gives summable bounds on derivatives of every order up to `k`
on bounded balls. -/
theorem exists_summable_expRescale_derivatives {k : ℕ} (hk : 2 ≤ k)
    (f : ℕ → E → E) (hf : ∀ i, ContDiff ℝ k (f i))
    (h0 : ∀ i, f i 0 = 0) (hD0 : ∀ i, fderiv ℝ (f i) 0 = 0)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : ε < γ)
    (hTemp : ∀ R > 0, ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
      ∀ j, 2 ≤ j → j ≤ k → ∀ i, ∀ x : E, ‖x‖ < R →
        ‖iteratedFDeriv ℝ j (f i) x‖ ≤ H j * Real.exp (ε * i)) :
    let g (i : ℕ) (x : E) := Real.exp (γ * i) • f i (Real.exp (-(γ * (i + 1))) • x)
    (∀ i, ContDiff ℝ k (g i)) ∧
      ∀ R > 0, ∃ b : ℕ → ℕ → ℝ, (∀ j ≤ k, Summable (b j)) ∧
        ∀ j ≤ k, ∀ i, ∀ x : E, ‖x‖ < R → ‖iteratedFDeriv ℝ j (g i) x‖ ≤ b j i := by
  let g (i : ℕ) (x : E) := Real.exp (γ * i) • f i (Real.exp (-(γ * (i + 1))) • x)
  let c (i : ℕ) := Real.exp (-(γ * (i + 1)))
  have hc0 (i : ℕ) : 0 < c i := Real.exp_pos _
  have hc1 (i : ℕ) : c i ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hcSmall (i : ℕ) (x : E) : ‖c i • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 i)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc1 i)
  have hg (i : ℕ) : ContDiff ℝ k (g i) :=
    contDiff_const.smul ((hf i).comp (contDiff_const.smul contDiff_id))
  refine ⟨hg, fun R hR => ?_⟩
  obtain ⟨H, hH, hBound⟩ := hTemp R hR
  let C : ℕ → ℝ
    | 0 => H 2 * R ^ 2
    | 1 => H 2 * R
    | j + 2 => H (j + 2)
  let b (j i : ℕ) := C j * Real.exp (-(γ - ε) * i)
  have hsum : Summable (fun i : ℕ => Real.exp (-(γ - ε) * i)) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-(γ - ε))).le
      (Real.exp_lt_one_iff.mpr (by linarith))).congr (fun i => ?_)
    rw [mul_comm (-(γ - ε)) (i : ℝ), Real.exp_nat_mul]
  have hExp (i : ℕ) : Real.exp (γ * i) * c i ^ 2 * Real.exp (ε * i) ≤
      Real.exp (-(γ - ε) * i) := by
    dsimp [c]
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hf₂ (i : ℕ) : ContDiff ℝ 2 (f i) := (hf i).of_le (by exact_mod_cast hk)
  refine ⟨b, fun j _ => hsum.mul_left (C j), fun j hj i x hx => ?_⟩
  have hx' : ‖c i • x‖ < R := (hcSmall i x).trans_lt hx
  have hHigher :
      ∀ w ∈ closedBall (0 : E) ‖c i • x‖,
        ‖iteratedFDeriv ℝ 2 (f i) w‖ ≤ H 2 * Real.exp (ε * i) :=
    fun w hw => hBound 2 le_rfl hk i w ((mem_closedBall_zero_iff.mp hw).trans_lt hx')
  have hDeriv : ‖iteratedFDeriv ℝ j (g i) x‖ =
      Real.exp (γ * i) * c i ^ j * ‖iteratedFDeriv ℝ j (f i) (c i • x)‖ := by
    have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
    have hF := (hf i).of_le hj'
    change ‖iteratedFDeriv ℝ j (fun w => Real.exp (γ * i) • f i (c i • w)) x‖ = _
    have hInner : ContDiff ℝ j (fun w : E => f i (c i • w)) :=
      hF.comp (contDiff_id.const_smul (c i))
    rw [iteratedFDeriv_const_smul_apply' hInner.contDiffAt, iteratedFDeriv_comp_const_smul _ hF]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_pow,
      abs_of_pos (hc0 i), mul_assoc]
  rw [hDeriv]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    have h := norm_le_of_second_deriv_bound (hf₂ i) (h0 i) (hD0 i) hHigher
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 i), mul_pow] at h
    calc
      _ ≤ Real.exp (γ * i) * (H 2 * Real.exp (ε * i) * (c i ^ 2 * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = (H 2 * ‖x‖ ^ 2) * (Real.exp (γ * i) * c i ^ 2 * Real.exp (ε * i)) := by ring
      _ ≤ b 0 i := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx.le _) (hH _))
        (hExp i) (by positivity) (mul_nonneg (hH 2) (sq_nonneg R))
  | succ j =>
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_one, pow_one]
      have h := norm_fderiv_le_of_second_deriv_bound (hf₂ i) (hD0 i) hHigher
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 i)] at h
      calc
        _ ≤ Real.exp (γ * i) * c i * (H 2 * Real.exp (ε * i) * (c i * ‖x‖)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = (H 2 * ‖x‖) * (Real.exp (γ * i) * c i ^ 2 * Real.exp (ε * i)) := by ring
        _ ≤ b 1 i := mul_le_mul (mul_le_mul_of_nonneg_left hx.le (hH _))
          (hExp i) (by positivity) (mul_nonneg (hH 2) hR.le)
    | succ j =>
      have hpow : c i ^ (j + 2) ≤ c i ^ 2 := by
        rw [pow_add]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hc0 i).le (hc1 i))
      have h := hBound (j + 2) (by omega) hj i _ hx'
      calc
        _ ≤ (Real.exp (γ * i) * c i ^ 2) * (H (j + 2) * Real.exp (ε * i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le) h
            (norm_nonneg _) (by positivity)
        _ = H (j + 2) * (Real.exp (γ * i) * c i ^ 2 * Real.exp (ε * i)) := by ring
        _ ≤ b (j + 2) i := mul_le_mul_of_nonneg_left (hExp i) (hH _)

namespace DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]

/-- The dominated unstable graph has class `C^k` when the nonlinear
remainders in the adapted coordinates have the indicated tempered
derivative bounds. The graph is the existing Lipschitz graph. -/
theorem contDiff_graphMap_of_tempered_derivatives {k : ℕ} (hk : 2 ≤ k)
    {sys : DominatedSystem U S} (r : sys.Rate) (n : ℤ)
    (hγ : 0 < r.γ) {ε : ℝ} (hε : ε < r.γ)
    (hf : ∀ m, ContDiff ℝ k (sys.h m)) (hD0 : ∀ m, fderiv ℝ (sys.h m) 0 = 0)
    (hTemp : ∀ R > 0, ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
      ∀ j, 2 ≤ j → j ≤ k → ∀ i : ℕ, ∀ x : U × S, ‖x‖ < R →
        ‖iteratedFDeriv ℝ j (sys.h (n - i - 1)) x‖ ≤ H j * Real.exp (ε * i)) :
    ContDiff ℝ k (graphMap r n) := by
  obtain ⟨hScaled, hBound⟩ := exists_summable_expRescale_derivatives hk
    (fun i : ℕ => sys.h (n - i - 1)) (fun i => hf _) (fun i => sys.h_zero _)
    (fun i => hD0 _) hγ hε hTemp
  exact (sys.rescaled r n).contDiff_graph_of_summable_derivatives
    ((by decide : 1 ≤ 2).trans hk) hScaled hBound

end DominatedSystem

end RenormalisationCLT.PesinCore
