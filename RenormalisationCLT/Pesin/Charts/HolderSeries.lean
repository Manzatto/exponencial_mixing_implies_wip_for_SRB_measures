import RenormalisationCLT.Pesin.Charts.ExponentialApproximation

/-! Hölder regularity of series with geometric tails and controlled finite sums. -/

open Set Metric

namespace RenormalisationCLT.PesinCharts

variable {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [CompleteSpace V]

/-- The tail of a series with exponentially decaying term norms is bounded
by the corresponding geometric tail. -/
theorem norm_tsum_sub_sum_range_le {u : ℕ → V} {a A : ℝ} (ha : 0 < a) (_hA : 0 ≤ A)
    (h : ∀ j : ℕ, ‖u j‖ ≤ A * Real.exp (-(a * j))) (n : ℕ) :
    ‖(∑' j, u j) - ∑ j ∈ Finset.range n, u j‖ ≤
      (A / (1 - Real.exp (-a))) * Real.exp (-(a * n)) := by
  let q := Real.exp (-a)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have heq (j : ℕ) : Real.exp (-(a * j)) = q ^ j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hg : Summable (fun j : ℕ => A * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq).mul_left A
  have hm (j : ℕ) : ‖u j‖ ≤ A * q ^ j := by rw [← heq]; exact h j
  have hsum : Summable fun j : ℕ => ‖u j‖ := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hm
  have htail : Summable fun j : ℕ => ‖u (j + n)‖ := (summable_nat_add_iff n).mpr hsum
  have hsplit : (∑' j, u j) - ∑ j ∈ Finset.range n, u j = ∑' j, u (j + n) :=
    sub_eq_iff_eq_add.mpr ((hsum.of_norm.sum_add_tsum_nat_add n).symm.trans (add_comm _ _))
  rw [hsplit]
  calc
    _ ≤ ∑' j : ℕ, ‖u (j + n)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' j : ℕ, (A * q ^ n) * q ^ j := by
      apply htail.tsum_le_tsum _ ((summable_geometric_of_lt_one hq0 hq).mul_left _)
      intro j
      exact (hm (j + n)).trans_eq (by rw [pow_add]; ring)
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq, heq, div_eq_mul_inv]
      ring

/-- When terms decay exponentially and the individual Hölder constants grow
at most exponentially, the series is Hölder on the given set. -/
theorem holder_tsum_of_geometric_bounds {S : Set X} (u : ℕ → X → V)
    {a b β A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hDecay : ∀ j : ℕ, ∀ x ∈ S, ‖u j x‖ ≤ A * Real.exp (-(a * j)))
    (hDiff : ∀ j : ℕ, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 →
      ‖u j x - u j y‖ ≤ B * Real.exp (b * j) * dist x y ^ β) :
    let α := min (a * (β / (2 * (b + Real.log 2)))) (β / 2)
    let C := 2 * (A / (1 - Real.exp (-a))) * Real.exp a + B
    ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 →
      ‖(∑' j, u j x) - ∑' j, u j y‖ ≤ C * dist x y ^ α := by
  intro α C
  let f (x : X) := ∑' j, u j x
  let g (n : ℕ) (x : X) := ∑ j ∈ Finset.range n, u j x
  have hq : 0 < 1 - Real.exp (-a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hC : 0 ≤ A / (1 - Real.exp (-a)) := div_nonneg hA hq.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply holder_of_exponential_error_at ha (by linarith) hβ (by positivity) hB
  intro n x hx y hy hxy
  have hDiffSum (n : ℕ) :
      ‖g n x - g n y‖ ≤ B * Real.exp ((b + Real.log 2) * n) * dist x y ^ β := by
    have hd : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
    have hE (j : ℕ) (hj : j ∈ Finset.range n) :
        ‖u j x - u j y‖ ≤ B * Real.exp (b * n) * dist x y ^ β :=
      (hDiff j x hx y hy hxy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.mem_range.mp hj).le) hb.le)) hB) hd)
    have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    calc
      ‖g n x - g n y‖ ≤ ∑ j ∈ Finset.range n, ‖u j x - u j y‖ := by
        dsimp only [g]
        rw [← Finset.sum_sub_distrib]
        exact norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, B * Real.exp (b * n) * dist x y ^ β :=
        Finset.sum_le_sum hE
      _ = (n : ℝ) * (B * Real.exp (b * n) * dist x y ^ β) := by simp
      _ ≤ (2 : ℝ) ^ n * (B * Real.exp (b * n) * dist x y ^ β) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by
        rw [add_mul, Real.exp_add, mul_comm (Real.log 2), Real.exp_nat_mul,
          Real.exp_log (by norm_num : 0 < (2 : ℝ))]
        ring
  have hxA := norm_tsum_sub_sum_range_le ha hA (fun j => hDecay j x hx) n
  have hyA := norm_tsum_sub_sum_range_le ha hA (fun j => hDecay j y hy) n
  have htri : ‖f x - f y‖ ≤ ‖f x - g n x‖ + ‖g n x - g n y‖ + ‖f y - g n y‖ := by
    simpa only [dist_eq_norm, norm_sub_rev (g n y)] using
      dist_triangle4 (f x) (g n x) (g n y) (f y)
  exact htri.trans (by calc
    _ ≤ _ := add_le_add (add_le_add hxA (hDiffSum n)) hyA
    _ = _ := by ring)

end RenormalisationCLT.PesinCharts
