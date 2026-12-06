import RenormalisationCLT.CitedProofs.Tightness

/-! Compact sets of paths controlled at all sufficiently fine levels. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal unitInterval

noncomputable section

namespace RenormalisationCLT.CitedProofs

/-- Bounds at all levels from `m₀` onward control the modulus and the
deviation from the initial value. The initial values may range over a
bounded interval. -/
def dyadicCompactSet (R q : ℝ) (m₀ : ℕ) : Set PathSpace :=
  {w | |w 0| ≤ R ∧ ∀ m i : ℕ, m₀ ≤ m → i < 2 ^ m → |incr m i w| ≤ q ^ m}

private theorem dyadic_approx_of_tail_bounds {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {w : PathSpace} {m : ℕ} (hw : ∀ k i : ℕ, m ≤ k → i < 2 ^ k → |incr k i w| ≤ q ^ k)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |ev w t - ev w (dyad m t)| ≤ (q / (1 - q)) * q ^ m := by
  let B := q / (1 - q)
  have hBn : 0 ≤ B := div_nonneg hq (sub_nonneg.mpr hq₁.le)
  have hTel (n : ℕ) : |ev w (dyad (m + n) t) - ev w (dyad m t)| ≤
      B * (q ^ m - q ^ (m + n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hStep' : |ev w (dyad (m + n + 1) t) - ev w (dyad (m + n) t)| ≤ q ^ (m + n + 1) := by
        -- Earlier grid levels can be bounded arbitrarily. This step uses level m+n+1.
        let a (j : ℕ) := if m ≤ j then q ^ j else ∑ i ∈ Finset.range (2 ^ j), |incr j i w|
        have ha (j : ℕ) : 0 ≤ a j := by
          dsimp [a]
          split
          · positivity
          · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hAa (j i : ℕ) (hi : i < 2 ^ j) : |incr j i w| ≤ a j := by
          dsimp [a]
          split
          · exact hw j i ‹m ≤ j› hi
          · exact Finset.single_le_sum (f := fun k => |incr j k w|)
              (fun k _ => abs_nonneg _) (Finset.mem_range.mpr hi)
        have h := dyadic_step_of_bounds ha hAa ht₀ ht₁ (m + n)
        simpa only [a, ite_eq_left (by omega : m ≤ m + n + 1)] using h
      rw [← add_assoc]
      calc
        _ ≤ |ev w (dyad (m + n + 1) t) - ev w (dyad (m + n) t)| +
              |ev w (dyad (m + n) t) - ev w (dyad m t)| := abs_sub_le _ _ _
        _ ≤ q ^ (m + n + 1) + B * (q ^ m - q ^ (m + n)) := add_le_add hStep' ih
        _ = _ := by
          rw [pow_succ q (m + n)]
          dsimp [B]
          field_simp
          ring
  have hlim : Tendsto (fun n : ℕ => |ev w (dyad (m + n) t) - ev w (dyad m t)|) atTop
      (𝓝 (|ev w t - ev w (dyad m t)|)) := by
    have h1 : Tendsto (fun n : ℕ => dyad (m + n) t) atTop (𝓝 t) :=
      (tendsto_dyad ht₀).comp (tendsto_atTop_mono (fun n => Nat.le_add_left n m) tendsto_id)
    exact (((continuous_ev_time w).tendsto t).comp h1).sub_const _ |>.abs
  exact le_of_tendsto' hlim fun n => (hTel n).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hBn)

private theorem dyadic_modulus_of_tail_bounds {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {R : ℝ} {m₀ m : ℕ} {w : PathSpace} (hw : w ∈ dyadicCompactSet R q m₀) (hm : m₀ ≤ m)
    {s t : I} (hd : dist s t ≤ (1 / 2 : ℝ) ^ m) :
    |w s - w t| ≤ (1 + 2 * (q / (1 - q))) * q ^ m := by
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact this (by rwa [dist_comm]) (le_of_not_ge hst)
  let a (j : ℕ) := if m₀ ≤ j then q ^ j else ∑ i ∈ Finset.range (2 ^ j), |incr j i w|
  have ha (j : ℕ) : 0 ≤ a j := by
    dsimp [a]
    split
    · positivity
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAa (j i : ℕ) (hi : i < 2 ^ j) : |incr j i w| ≤ a j := by
    dsimp [a]
    split
    · exact hw.2 j i ‹m₀ ≤ j› hi
    · exact Finset.single_le_sum (f := fun k => |incr j k w|)
        (fun k _ => abs_nonneg _) (Finset.mem_range.mpr hi)
  have hTail (k i : ℕ) (hk : m ≤ k) (hi : i < 2 ^ k) : |incr k i w| ≤ q ^ k :=
    hw.2 k i (hm.trans hk) hi
  have hS := dyadic_approx_of_tail_bounds hq hq₁ hTail s.2.1 s.2.2
  have hT := dyadic_approx_of_tail_bounds hq hq₁ hTail t.2.1 t.2.2
  have hDist : (t : ℝ) - s ≤ (1 / 2 : ℝ) ^ m :=
    (le_abs_self _).trans (by simpa only [dist_comm s t, Subtype.dist_eq, Real.dist_eq] using hd)
  have hM := dyadic_middle_of_bounds ha hAa s.2.1 t.2.2 hst m hDist
  rw [show a m = q ^ m from ite_eq_left hm] at hM
  rw [ev_coe] at hS hT
  have he : w s - w t = (w s - ev w (dyad m s)) -
      (ev w (dyad m t) - ev w (dyad m s)) - (w t - ev w (dyad m t)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by
    have h := (abs_sub (w s - ev w (dyad m s)) (ev w (dyad m t) - ev w (dyad m s))).trans
      (add_le_add hS hM)
    linarith only [h, hT])

private theorem dyadicCompactSet_bound {R q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {m : ℕ} {w : PathSpace} (hw : w ∈ dyadicCompactSet R q m) (x : I) :
    |w x| ≤ R + ((2 : ℝ) ^ m + q / (1 - q)) * q ^ m := by
  have hGrid (j : ℕ) (hj : j ≤ 2 ^ m) : |ev w (j / (2 : ℝ) ^ m) - w 0| ≤ j * q ^ m := by
    induction j with
    | zero =>
      have hzero : ev w 0 = w 0 := ev_coe w 0
      simp [hzero]
    | succ j ih =>
      have h₀ := ih (Nat.le_of_succ_le hj)
      have h₁ := hw.2 m j le_rfl (Nat.lt_of_succ_le hj)
      change |ev w ((j + 1 : ℝ) / 2 ^ m) - ev w (j / (2 : ℝ) ^ m)| ≤ q ^ m at h₁
      push_cast
      refine (abs_sub_le _ (ev w (j / (2 : ℝ) ^ m)) _).trans ?_
      linarith only [add_le_add h₁ h₀]
  let j := ⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊
  have hj : j ≤ 2 ^ m := by
    have hj' : (j : ℝ) ≤ (2 : ℝ) ^ m :=
      (Nat.floor_le (mul_nonneg (by positivity) x.2.1)).trans
        (mul_le_of_le_one_right (by positivity) x.2.2)
    exact_mod_cast hj'
  have hG := hGrid j hj
  have ha := dyadic_approx_of_tail_bounds hq hq₁ hw.2 x.2.1 x.2.2
  rw [ev_coe, show dyad m x = j / (2 : ℝ) ^ m from rfl] at ha
  have hR := hw.1
  have hB := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ (2 : ℝ) ^ m by exact_mod_cast hj)
    (pow_nonneg hq m)
  calc
    |w x| ≤ |w x - w 0| + |w 0| := by
      simpa only [Real.norm_eq_abs, sub_add_cancel] using norm_add_le (w x - w 0) (w 0)
    _ ≤ |w x - ev w (j / (2 : ℝ) ^ m)| + |ev w (j / (2 : ℝ) ^ m) - w 0| + |w 0| :=
      add_le_add_left (abs_sub_le _ _ _) _
    _ ≤ _ := by linarith only [ha, hG, hB, hR]

theorem isCompact_dyadicCompactSet (R q : ℝ) (m₀ : ℕ) (hq : 0 ≤ q) (hq₁ : q < 1) :
    IsCompact (dyadicCompactSet R q m₀) := by
  let B := R + ((2 : ℝ) ^ m₀ + q / (1 - q)) * q ^ m₀
  let η (m : ℕ) := if m₀ ≤ m then (1 + 2 * (q / (1 - q))) * q ^ m else 2 * B
  have hClosed : IsClosed (dyadicCompactSet R q m₀) := by
    have hEq : dyadicCompactSet R q m₀ =
        {w : PathSpace | |w 0| ≤ R} ∩
          ⋂ m : ℕ, ⋂ i : ℕ, ⋂ (_ : m₀ ≤ m), ⋂ (_ : i < 2 ^ m), {w | |incr m i w| ≤ q ^ m} := by
      ext w
      simp [dyadicCompactSet]
    rw [hEq]
    refine (isClosed_le ((continuous_eval_const 0).abs) continuous_const).inter ?_
    refine isClosed_iInter fun m => isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le (((continuous_ev_apply _).sub (continuous_ev_apply _)).abs) continuous_const
  refine isCompact_of_modulus _ hClosed B (fun _ hw x => dyadicCompactSet_bound hq hq₁ hw x) η ?_ ?_
  · have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).const_mul (1 + 2 * (q / (1 - q)))
    rw [mul_zero] at hlim
    refine hlim.congr' ((eventually_ge_atTop m₀).mono fun m hm => ?_)
    exact (ite_eq_left hm).symm
  · intro w hw m s t hd
    by_cases hm : m₀ ≤ m
    · simpa only [η, ite_eq_left hm] using dyadic_modulus_of_tail_bounds hq hq₁ hw hm hd
    · rw [show η m = 2 * B from ite_eq_right hm]
      exact (abs_sub _ _).trans (by
        have hs : |w s| ≤ B := dyadicCompactSet_bound hq hq₁ hw s
        have ht : |w t| ≤ B := dyadicCompactSet_bound hq hq₁ hw t
        linarith only [hs, ht])

end RenormalisationCLT.CitedProofs
