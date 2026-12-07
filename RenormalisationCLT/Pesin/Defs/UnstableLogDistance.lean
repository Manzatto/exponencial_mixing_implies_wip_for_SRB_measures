import RenormalisationCLT.Pesin.Defs.Unstable
import Mathlib.Topology.Instances.EReal.Lemmas

/-! The logarithmic characterization of the global unstable set. -/

open Filter

namespace RenormalisationCLT.Pesin

variable {M : Type*} [MetricSpace M]

/-- Normalized logarithmic backward distance, with value `-∞` when the
distance vanishes. -/
noncomputable def backwardLogDistanceRate (T : M ≃ₜ M) (x y : M) (n : ℕ) : EReal :=
  let d := dist (T.symm^[n] x) (T.symm^[n] y)
  if d = 0 then ⊥ else ((Real.log d / n : ℝ) : EReal)

/-- Definition 5.3 in its logarithmic form. -/
theorem mem_globalUnstable_iff_limsup_logDistance (T : M ≃ₜ M) (x y : M) :
    y ∈ globalUnstable T x ↔ limsup (backwardLogDistanceRate T x y) atTop < (0 : EReal) := by
  constructor
  · rintro ⟨c, hc, hBound⟩
    have hLog : ∀ᶠ n : ℕ in atTop, backwardLogDistanceRate T x y n ≤ ((-c : ℝ) : EReal) := by
      filter_upwards [hBound, eventually_gt_atTop 0] with n h hn
      let d := dist (T.symm^[n] x) (T.symm^[n] y)
      change (if d = 0 then ⊥ else ((Real.log d / n : ℝ) : EReal)) ≤ ((-c : ℝ) : EReal)
      split
      · exact bot_le
      · rename_i hd
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hn').mpr ((Real.log_le_iff_le_exp
          (lt_of_le_of_ne (by exact dist_nonneg) (Ne.symm hd))).mpr h))
    exact (limsup_le_of_le (h := hLog)).trans_lt (EReal.coe_neg'.mpr (neg_lt_zero.mpr hc))
  · intro hLim
    obtain ⟨a, ha, ha₀⟩ := EReal.lt_iff_exists_real_btwn.mp hLim
    have ha' : a < 0 := EReal.coe_lt_coe_iff.mp ha₀
    refine ⟨-a, neg_pos.mpr ha', ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt ha, eventually_gt_atTop 0] with n h hn
    let d := dist (T.symm^[n] x) (T.symm^[n] y)
    change d ≤ Real.exp (- -a * n)
    change (if d = 0 then ⊥ else ((Real.log d / n : ℝ) : EReal)) < (a : EReal) at h
    by_cases hd : d = 0
    · rw [hd]
      exact (Real.exp_pos _).le
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [ite_eq_right hd] at h
      rw [neg_neg]
      exact ((Real.log_lt_iff_lt_exp (lt_of_le_of_ne (by exact dist_nonneg) (Ne.symm hd))).mp
        ((div_lt_iff₀ hn').mp (EReal.coe_lt_coe_iff.mp h))).le

end RenormalisationCLT.Pesin
