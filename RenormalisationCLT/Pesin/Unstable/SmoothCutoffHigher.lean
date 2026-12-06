import RenormalisationCLT.Pesin.Unstable.SmoothCutoff
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Higher derivatives of the same smooth cutoff used in the Lyapunov charts. -/

open Set Filter Metric Topology Function
open scoped ContDiff

namespace RenormalisationCLT.PesinCore

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ} {g : E → F}

theorem contDiff_bumpScaled (ρ : ℝ) {k : ℕ∞} : ContDiff ℝ k (bumpScaled E ρ) :=
  ((stdBump E).contDiff (n := k)).comp (contDiff_id.const_smul ρ⁻¹)

/-- The existing cutoff construction preserves each finite integer order of
differentiability of the map on the support of the cutoff. -/
theorem contDiff_smoothCutoff_of_contDiffAt {k : ℕ∞} (hρ : 0 < ρ)
    (hg : ∀ x ∈ closedBall (0 : E) (2 * ρ), ContDiffAt ℝ k g x) :
    ContDiff ℝ k (smoothCutoff ρ g) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ closedBall (0 : E) (2 * ρ)
  · exact (contDiff_bumpScaled ρ).contDiffAt.smul (hg x hx)
  · have hlt : 2 * ρ < ‖x‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hx)
    exact contDiffAt_const.congr_of_eventuallyEq
      ((isCutoffProfile_bumpScaled E hρ).eventuallyEq_zero hlt)

/-- The (i)-th derivative of the cutoff profile has the usual
`ρ⁻ⁱ` scaling, uniformly in the evaluation point. -/
theorem exists_uniform_iteratedFDeriv_bumpScaled_bound (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ ρ > 0, ∀ i ≤ k, ∀ x : E,
      ‖iteratedFDeriv ℝ i (bumpScaled E ρ) x‖ ≤ C * ρ⁻¹ ^ i := by
  obtain ⟨C, hC, hB⟩ := (stdBump E).hasCompactSupport.exists_bound_iteratedFDeriv
    ((stdBump E).contDiff (n := (⊤ : ℕ∞))) k
  refine ⟨C, hC, fun ρ hρ i hi x => ?_⟩
  change ‖iteratedFDeriv ℝ i (fun y => stdBump E (ρ⁻¹ • y)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul ρ⁻¹ ((stdBump E).contDiff (n := i)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB i hi _) (pow_nonneg (inv_nonneg.mpr hρ.le) _)

/-- Inside the support, the higher cutoff derivatives satisfy the
binomial Leibniz bound. -/
theorem norm_iteratedFDeriv_smoothCutoff_le_of_contDiffAt {k : ℕ} {x : E}
    (hg : ContDiffAt ℝ k g x) :
    ‖iteratedFDeriv ℝ k (smoothCutoff ρ g) x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (bumpScaled E ρ) x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖ := by
  obtain ⟨s, hs, hgOn⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨t, ht, hOpen, hx⟩ := _root_.mem_nhds_iff.mp hs
  have hUniq := hOpen.uniqueDiffOn (𝕜 := ℝ)
  have hgOn' := hgOn.mono ht
  have hBump := (contDiff_bumpScaled (E := E) (k := k) ρ).contDiffOn (s := t)
  have h := norm_iteratedFDerivWithin_smul_le hBump hgOn' hUniq hx (n := k) le_rfl
  have hProd : ContDiffAt ℝ k (fun y : E => bumpScaled E ρ y • g y) x :=
    (contDiff_bumpScaled ρ).contDiffAt.smul hg
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hUniq hProd hx] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hUniq
      ((contDiff_bumpScaled (E := E) (k := i) ρ).contDiffAt) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hUniq (hg.of_le (by exact_mod_cast Nat.sub_le k i)) hx]

/-- Every derivative of the cutoff vanishes at points outside the closed
supporting ball. -/
theorem iteratedFDeriv_smoothCutoff_of_lt {x : E} (hρ : 0 < ρ) (hx : 2 * ρ < ‖x‖) (k : ℕ) :
    iteratedFDeriv ℝ k (smoothCutoff ρ g) x = 0 := by
  have hEq := (isCutoffProfile_bumpScaled E hρ).eventuallyEq_zero (g := g) hx
  unfold smoothCutoff
  rw [(hEq.iteratedFDeriv ℝ k).self_of_nhds]
  simp

/-- The cutoff costs at most `ρ⁻ᵏ` in the bounds on all derivatives through
order `k`. The constant is independent of the radius and the cut-off map. -/
theorem exists_iteratedFDeriv_smoothCutoff_bound (k : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ g : E → F,
      (∀ x ∈ closedBall (0 : E) (2 * ρ), ContDiffAt ℝ k g x) →
      ∀ B ≥ (0 : ℝ),
        (∀ m ≤ k, ∀ x ∈ closedBall (0 : E) (2 * ρ), ‖iteratedFDeriv ℝ m g x‖ ≤ B) →
        ∀ m ≤ k, ∀ x, ‖iteratedFDeriv ℝ m (smoothCutoff ρ g) x‖ ≤ K * B * ρ⁻¹ ^ k := by
  obtain ⟨C, hC, hBump⟩ := exists_uniform_iteratedFDeriv_bumpScaled_bound (E := E) k
  refine ⟨C * 2 ^ k, by positivity, fun ρ hρ g hg B hB hD m hm x => ?_⟩
  have hρinv : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ.1).mpr hρ.2
  by_cases hx : x ∈ closedBall (0 : E) (2 * ρ)
  · have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
    refine (norm_iteratedFDeriv_smoothCutoff_le_of_contDiffAt ((hg x hx).of_le hm')).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C * ρ⁻¹ ^ k) * B := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hΦ := (hBump ρ hρ.1 i (hi'.trans hm) x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρinv (hi'.trans hm)) hC)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΦ (Nat.cast_nonneg _))
          (hD (m - i) (le_trans (Nat.sub_le _ _) hm) x hx) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ m * (C * ρ⁻¹ ^ k) * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
        norm_num
      _ ≤ _ := by
        calc
          (2 : ℝ) ^ m * (C * ρ⁻¹ ^ k) * B ≤ (2 : ℝ) ^ k * (C * ρ⁻¹ ^ k) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hm) (by positivity)) hB
          _ = _ := by ring
  · rw [iteratedFDeriv_smoothCutoff_of_lt hρ.1 (not_le.mp (mem_closedBall_zero_iff.not.mp hx)),
      norm_zero]
    positivity

end RenormalisationCLT.PesinCore
