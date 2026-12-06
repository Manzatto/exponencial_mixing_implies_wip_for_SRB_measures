import RenormalisationCLT.Pesin.Regularity.RescaledNonlinearRegularity
import RenormalisationCLT.Pesin.Regularity.LyapunovPerronHolder

/-! Preservation of the fractional derivative exponent by exponential rescaling. -/

open Set Function
open scoped ContDiff

namespace RenormalisationCLT.PesinCore

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A tempered Hölder bound on the highest derivative becomes uniform
after the same backward rescaling as the integer derivative bounds. -/
theorem exists_uniform_expRescale_holder {k : ℕ} (hk : 2 ≤ k)
    (f : ℕ → E → E) (hf : ∀ i, ContDiff ℝ k (f i))
    {γ ε α : ℝ} (hγ : 0 < γ) (hε : ε < γ) (hα : 0 ≤ α)
    (hTemp : ∀ R > 0, ∃ H ≥ (0 : ℝ), ∀ i, ∀ x y : E, ‖x‖ < R → ‖y‖ < R →
      ‖iteratedFDeriv ℝ k (f i) x - iteratedFDeriv ℝ k (f i) y‖ ≤ H * Real.exp (ε * i) * ‖x - y‖ ^ α) :
    let g (i : ℕ) (x : E) := Real.exp (γ * i) • f i (Real.exp (-(γ * (i + 1))) • x)
    ∀ R > 0, ∃ H ≥ (0 : ℝ), ∀ i, ∀ x y : E, ‖x‖ < R → ‖y‖ < R →
      ‖iteratedFDeriv ℝ k (g i) x - iteratedFDeriv ℝ k (g i) y‖ ≤ H * ‖x - y‖ ^ α := by
  let g (i : ℕ) (x : E) := Real.exp (γ * i) • f i (Real.exp (-(γ * (i + 1))) • x)
  let c (i : ℕ) := Real.exp (-(γ * (i + 1)))
  have hc0 (i : ℕ) : 0 < c i := Real.exp_pos _
  have hc1 (i : ℕ) : c i ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hcSmall (i : ℕ) (x : E) : ‖c i • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 i)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc1 i)
  have hDeriv (i : ℕ) (x : E) : iteratedFDeriv ℝ k (g i) x =
      (Real.exp (γ * i) * c i ^ k) • iteratedFDeriv ℝ k (f i) (c i • x) := by
    have hInner : ContDiff ℝ k (fun w : E => f i (c i • w)) :=
      (hf i).comp (contDiff_id.const_smul (c i))
    change iteratedFDeriv ℝ k (fun w : E => Real.exp (γ * i) • f i (c i • w)) x = _
    rw [iteratedFDeriv_const_smul_apply' hInner.contDiffAt, iteratedFDeriv_comp_const_smul _ (hf i),
      smul_smul]
  have hSlow (i : ℕ) : (Real.exp (γ * i) * c i ^ k) * Real.exp (ε * i) ≤ 1 := by
    have hp : c i ^ k ≤ c i ^ 2 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (hc0 i).le _) (pow_le_one₀ (hc0 i).le (hc1 i))
    calc
      _ ≤ (Real.exp (γ * i) * c i ^ 2) * Real.exp (ε * i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ _ := by
        dsimp [c]
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
        push_cast
        nlinarith only [hγ, mul_nonneg (sub_nonneg.mpr hε.le) (Nat.cast_nonneg (α := ℝ) i)]
  intro g₀ R hR
  obtain ⟨H, hH, hB⟩ := hTemp R hR
  refine ⟨H, hH, fun i x y hx hy => ?_⟩
  have hBound := hB i _ _ ((hcSmall i x).trans_lt hx) ((hcSmall i y).trans_lt hy)
  have hPow := Real.rpow_le_rpow (norm_nonneg _) (hcSmall i (x - y)) hα
  rw [smul_sub] at hPow
  rw [hDeriv, hDeriv, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (Real.exp (γ * i) * c i ^ k) * (H * Real.exp (ε * i) * ‖c i • x - c i • y‖ ^ α) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = H * ((Real.exp (γ * i) * c i ^ k) * Real.exp (ε * i)) * ‖c i • x - c i • y‖ ^ α := by ring
    _ ≤ H * ‖x - y‖ ^ α :=
      (mul_le_mul (mul_le_of_le_one_right hH (hSlow i)) hPow
        (Real.rpow_nonneg (norm_nonneg _) _) hH)

namespace DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]

/-- Integer derivative bounds and a tempered Hölder bound for the
derivative of order `k+1` give the full `C^{k+1,α}` unstable graph. -/
theorem contDiffLocHolderAt_graphMap_of_tempered_derivatives {k : ℕ} (hk : 1 ≤ k)
    {sys : DominatedSystem U S} (r : sys.Rate) (n : ℤ)
    (hγ : 0 < r.γ) {ε α : ℝ} (hε : ε < r.γ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hf : ∀ m, ContDiff ℝ (k + 1 : ℕ) (sys.h m)) (hD0 : ∀ m, fderiv ℝ (sys.h m) 0 = 0)
    (hTemp : ∀ R > 0, ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
      ∀ j, 2 ≤ j → j ≤ k + 1 → ∀ i : ℕ, ∀ x : U × S, ‖x‖ < R →
        ‖iteratedFDeriv ℝ j (sys.h (n - i - 1)) x‖ ≤ H j * Real.exp (ε * i))
    (hHolder : ∀ R > 0, ∃ H ≥ (0 : ℝ), ∀ i : ℕ, ∀ x y : U × S, ‖x‖ < R → ‖y‖ < R →
      ‖iteratedFDeriv ℝ (k + 1) (sys.h (n - i - 1)) x -
        iteratedFDeriv ℝ (k + 1) (sys.h (n - i - 1)) y‖ ≤ H * Real.exp (ε * i) * ‖x - y‖ ^ α)
    (u : U) : ContDiffLocHolderAt (k + 1) α (graphMap r n) u := by
  let f (i : ℕ) := sys.h (n - i - 1)
  have hm : 2 ≤ k + 1 := Nat.succ_le_succ hk
  obtain ⟨hScaled, hBound⟩ := exists_summable_expRescale_derivatives hm f
    (fun i => hf _) (fun i => sys.h_zero _) (fun i => hD0 _) hγ hε hTemp
  have hHolder' := exists_uniform_expRescale_holder hm f (fun i => hf _) hγ hε hα.1 hHolder
  let d := sys.rescaled r n
  obtain ⟨N, hN, he⟩ := exists_contDiff_coordinatewise d.nonlinear hScaled hBound
  have hNholder (z : _) : ContDiffLocHolderAt (k + 1) α N z :=
    ⟨hN.contDiffAt, locHolder_iteratedFDeriv_coordinatewise hα.1 hScaled hN he hHolder' z⟩
  exact d.contDiffLocHolderAt_graph_of_coordinatewise hα hNholder he u

end DominatedSystem

end RenormalisationCLT.PesinCore
