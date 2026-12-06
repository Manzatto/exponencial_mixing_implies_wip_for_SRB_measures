import RenormalisationCLT.Pesin.Charts.RegularSet
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! An invariant set with tempered clearance from boundaries of small mass. -/

open Set Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem tsum_thin_tail_ne_top {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    {s : ℕ → Set X} (hs : ∀ n, μ (s n) ≤ ENNReal.ofReal (C * Real.exp (-(a * n)))) :
    (∑' n, μ (s n)) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs)
  let q := Real.exp (-a)
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hsum : Summable (fun n : ℕ => C * Real.exp (-(a * n))) := by
    have h := (summable_geometric_of_norm_lt_one hq).mul_left C
    simpa only [q, ← Real.exp_nat_mul, mul_neg, mul_comm] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (Real.exp_pos _).le) hsum]
  exact ENNReal.ofReal_ne_top

private theorem ae_avoid_thin_tail {T : X → X} (hT : MeasurePreserving T μ μ)
    {w : X → ℝ} (hw : Measurable w) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hTail : ∀ t > 0, μ {x | w x < t} ≤ ENNReal.ofReal (C * t)) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, Real.exp (-(a * n)) ≤ w (T^[n] x) := by
  let s := fun n : ℕ => (T^[n]) ⁻¹' {x | w x < Real.exp (-(a * n))}
  have hs (n : ℕ) : μ (s n) ≤ ENNReal.ofReal (C * Real.exp (-(a * n))) := by
    rw [(hT.iterate n).measure_preimage (measurableSet_lt hw measurable_const).nullMeasurableSet]
    exact hTail _ (Real.exp_pos _)
  simpa only [s, mem_preimage, mem_ofPred_eq, not_lt] using
    (ae_eventually_notMem (μ := μ) (tsum_thin_tail_ne_top hC ha hs))

/-- If the sets where a measurable clearance function is below `t` have mass `O(t)`,
its reciprocal admits a two-sided tempered majorant on a measurable invariant conull set. -/
theorem exists_tempered_clearance (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {w : X → ℝ} (hw : Measurable w) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hTail : ∀ t > 0, μ {x | w x < t} ≤ ENNReal.ofReal (C * t)) :
    ∃ (R : Set X) (K : X → ℝ), MeasurableSet R ∧ μ Rᶜ = 0 ∧
      (∀ x, T x ∈ R ↔ x ∈ R) ∧ Measurable K ∧ (∀ x, 1 ≤ K x) ∧
      (∀ x, K (T x) ≤ Real.exp ε * K x) ∧ (∀ x, K (T.symm x) ≤ Real.exp ε * K x) ∧
      ∀ x ∈ R, (K x)⁻¹ ≤ w x := by
  have hSub {S : X → X} (hS : MeasurePreserving S μ μ) :
      ∀ᵐ x ∂μ, SubexpAlong S (fun x => (w x)⁻¹) x := by
    have hseq : ∀ᵐ x ∂μ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
        Real.exp (-(1 / ((k : ℝ) + 1) * n)) ≤ w (S^[n] x) :=
      ae_all_iff.mpr (fun k => ae_avoid_thin_tail hS hw hC (by positivity) hTail)
    filter_upwards [hseq] with x hx
    intro σ hσ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hσ
    filter_upwards [hx k] with n hn
    have hinv := inv_anti₀ (Real.exp_pos _) hn
    rw [Real.exp_neg, inv_inv] at hinv
    exact hinv.trans <| Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))
  have hpos : ∀ᵐ x ∂μ, 0 < w x := by
    have h := ae_avoid_thin_tail (MeasurePreserving.id μ) hw hC (a := 1) zero_lt_one hTail
    filter_upwards [h] with x hx
    obtain ⟨n, hn⟩ := hx.exists
    exact (Real.exp_pos _).trans_le (by simpa using hn)
  obtain ⟨K, hKm, hKone, hKT, hKS, _, hK⟩ :=
    exists_tempered_kernel T hw.inv ((hSub hT).and (hSub (hT.symm T))) hε
  have hInv : ∀ᵐ x ∂μ, (K x)⁻¹ ≤ w x := by
    filter_upwards [hpos, hK] with x hp h
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hp) h
  obtain ⟨R, hR, hμR, hTR, hwR⟩ := exists_invariant_conull_subset hT hInv
  exact ⟨R, K, hR, hμR, hTR, hKm, hKone, hKT, hKS, hwR⟩

end RenormalisationCLT.PesinCharts
