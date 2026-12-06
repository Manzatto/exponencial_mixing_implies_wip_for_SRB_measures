import Mathlib

/-!
# Billingsley's maximal inequality (constant weights)

Special case `u_l = u` of Billingsley, *Convergence of Probability Measures*, Theorem 10.2 with
`α = β = 1`, proved by dyadic chaining and a union bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace RenormalisationCLT.CitedProofs

/-- Deterministic dyadic chaining: if all dyadic block increments of `f` at level `p` (blocks of
length `2 ^ p` contained in `[0, n]`) are smaller than `τ p`, then `|f k| < ∑ τ p` for `k ≤ n`. -/
lemma maximal_chain (f : ℕ → ℝ) (hf0 : f 0 = 0) (n J : ℕ) (hJ : n < 2 ^ J) (hJ0 : 0 < J)
    (τ : ℕ → ℝ) (hτ : ∀ p, 0 < τ p)
    (h : ∀ p < J, ∀ i, (i + 1) * 2 ^ p ≤ n → |f ((i + 1) * 2 ^ p) - f (i * 2 ^ p)| < τ p)
    (k : ℕ) (hk : k ≤ n) : |f k| < ∑ p ∈ Finset.range J, τ p := by
  set g : ℕ → ℝ := fun p => f (k / 2 ^ p * 2 ^ p) with hg
  have h0 : g 0 = f k := by simp [g]
  have hJ' : g J = 0 := by
    simp only [g]
    rw [Nat.div_eq_of_lt (lt_of_le_of_lt hk hJ)]
    simp [hf0]
  have htel : f k = ∑ p ∈ Finset.range J, (g p - g (p + 1)) := by
    rw [Finset.sum_range_sub', h0, hJ', sub_zero]
  rw [htel]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hJ0.ne') ?_
  intro p hp
  have hp' : p < J := Finset.mem_range.mp hp
  have hb2 : k / 2 ^ (p + 1) = k / 2 ^ p / 2 := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have hgp1 : g (p + 1) = f ((2 * (k / 2 ^ p / 2)) * 2 ^ p) := by
    simp only [g]
    rw [hb2, pow_succ]
    congr 1
    ring
  have hgp : g p = f (k / 2 ^ p * 2 ^ p) := rfl
  have hbk : k / 2 ^ p * 2 ^ p ≤ n := le_trans (Nat.div_mul_le_self k _) hk
  rw [hgp, hgp1]
  rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ p) with h2 | h2
  · have hb' : 2 * (k / 2 ^ p / 2) = k / 2 ^ p := by omega
    rw [hb', sub_self, abs_zero]
    exact hτ p
  · have hb' : 2 * (k / 2 ^ p / 2) + 1 = k / 2 ^ p := by omega
    have key := h p hp' (2 * (k / 2 ^ p / 2)) (by rw [hb']; exact hbk)
    rwa [hb'] at key

/-- The chaining thresholds sum to at most `t`. -/
lemma maximal_tau_sum (t : ℝ) (ht : 0 ≤ t) (J : ℕ) :
    ∑ p ∈ Finset.range J, t / 9 * (10 / 9 : ℝ) ^ p / (10 / 9) ^ J ≤ t := by
  rw [← Finset.sum_div, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have hA : (1 : ℝ) ≤ (10 / 9) ^ J := one_le_pow₀ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have : t / 9 * (((10 / 9 : ℝ) ^ J - 1) / (10 / 9 - 1)) = t * ((10 / 9 : ℝ) ^ J - 1) := by
    field_simp
    ring
  rw [this]
  nlinarith

/-- The geometric bound on `∑ 2 ^ p / τ_p ^ 4`. -/
lemma maximal_tau_inv_sum (t : ℝ) (ht : 0 < t) (J : ℕ) :
    ∑ p ∈ Finset.range J, (2 : ℝ) ^ p / (t / 9 * (10 / 9 : ℝ) ^ p / (10 / 9) ^ J) ^ 4 ≤
      30000 * 2 ^ J / t ^ 4 := by
  set a : ℝ := 10 / 9 with ha
  have ha0 : 0 < a := by norm_num [a]
  set q : ℝ := 2 / a ^ 4 with hq
  have hterm : ∀ p : ℕ, (2 : ℝ) ^ p / (t / 9 * a ^ p / a ^ J) ^ 4 =
      6561 * (a ^ 4) ^ J / t ^ 4 * q ^ p := by
    intro p
    have hqp : q ^ p = 2 ^ p / (a ^ p) ^ 4 := by
      rw [hq, div_pow, ← pow_mul, ← pow_mul, mul_comm 4 p]
    rw [hqp]
    field_simp
    rw [← pow_mul, ← pow_mul, mul_comm J 4]
    norm_num
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hq1 : 1 < q := by norm_num [q, a]
  rw [geom_sum_eq hq1.ne']
  have hgeo : (q ^ J - 1) / (q - 1) ≤ q ^ J / (q - 1) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have hpos : 0 ≤ 6561 * (a ^ 4) ^ J / t ^ 4 := by positivity
  have h2 : (a ^ 4) ^ J * q ^ J = 2 ^ J := by
    rw [← mul_pow, hq]
    congr 1
    field_simp
  have hqv : q - 1 = 3122 / 10000 := by norm_num [q, a]
  calc 6561 * (a ^ 4) ^ J / t ^ 4 * ((q ^ J - 1) / (q - 1))
      ≤ 6561 * (a ^ 4) ^ J / t ^ 4 * (q ^ J / (q - 1)) := mul_le_mul_of_nonneg_left hgeo hpos
    _ = 6561 / (q - 1) * ((a ^ 4) ^ J * q ^ J) / t ^ 4 := by ring
    _ = 6561 / (3122 / 10000) * 2 ^ J / t ^ 4 := by rw [h2, hqv]
    _ ≤ 30000 * 2 ^ J / t ^ 4 := by gcongr; norm_num

/-- Billingsley's maximal inequality (*Convergence of Probability Measures*, Theorem 10.2 with
`α = β = 1`), in the special case of constant weights `u_l = v`. -/
theorem Theorem_3_1_special.{u} : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
      (ξ : ℕ → Ω → ℝ) (v : ℝ), (∀ l, Measurable (ξ l)) → 0 ≤ v →
      (∀ t : ℝ, 0 < t → ∀ i j : ℕ, i ≤ j → j ≤ n →
        P {ω | t ≤ |∑ l ∈ Finset.Ico i j, ξ l ω|} ≤
          ENNReal.ofReal ((∑ l ∈ Finset.Ico i j, (fun _ : ℕ => v) l) ^ 2 / t ^ 4)) →
      ∀ t : ℝ, 0 < t →
        P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun k => |∑ l ∈ Finset.range k, ξ l ω|)} ≤
          ENNReal.ofReal (K₀ * (∑ l ∈ Finset.range n, (fun _ : ℕ => v) l) ^ 2 / t ^ 4) := by
  refine ⟨60000, by norm_num, ?_⟩
  intro Ω _ P _ n ξ v _ hv hinc t ht
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {ω | t ≤ (Finset.range (0 + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |∑ l ∈ Finset.range k, ξ l ω|)} = ∅ := by
      ext ω
      simp only [zero_add, Finset.range_one, Finset.sup'_singleton, Finset.range_zero,
        Finset.sum_empty, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact ht
    rw [hempty, measure_empty]
    exact zero_le
  set J := Nat.log 2 n + 1 with hJdef
  have hJn : n < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) n
  have hJ2 : 2 ^ J ≤ 2 * n := by
    rw [hJdef, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')
  have hJ0 : 0 < J := Nat.succ_pos _
  set τ : ℕ → ℝ := fun p => t / 9 * (10 / 9 : ℝ) ^ p / (10 / 9) ^ J with hτdef
  have hτpos : ∀ p, 0 < τ p := fun p => by positivity
  have hτsum : ∑ p ∈ Finset.range J, τ p ≤ t := maximal_tau_sum t ht.le J
  have hsub : {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |∑ l ∈ Finset.range k, ξ l ω|)} ⊆
      ⋃ p ∈ Finset.range J, ⋃ i ∈ Finset.range (n / 2 ^ p),
        {ω | τ p ≤ |∑ l ∈ Finset.Ico (i * 2 ^ p) ((i + 1) * 2 ^ p), ξ l ω|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le, Finset.mem_range] at hcon
    simp only [Set.mem_ofPred_eq] at hω
    have hlt : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |∑ l ∈ Finset.range k, ξ l ω|) < t := by
      rw [Finset.sup'_lt_iff]
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine lt_of_lt_of_le (maximal_chain (fun k => ∑ l ∈ Finset.range k, ξ l ω) (by simp) n J
        hJn hJ0 τ hτpos ?_ k hk') hτsum
      intro p hp i hi
      have hi' : i < n / 2 ^ p := (Nat.le_div_iff_mul_le (by positivity)).mpr hi
      have key := hcon p hp i hi'
      rwa [Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right _ (Nat.le_succ i))] at key
    linarith
  calc P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |∑ l ∈ Finset.range k, ξ l ω|)}
      ≤ P (⋃ p ∈ Finset.range J, ⋃ i ∈ Finset.range (n / 2 ^ p),
        {ω | τ p ≤ |∑ l ∈ Finset.Ico (i * 2 ^ p) ((i + 1) * 2 ^ p), ξ l ω|}) := measure_mono hsub
    _ ≤ ∑ p ∈ Finset.range J, ∑ i ∈ Finset.range (n / 2 ^ p),
        P {ω | τ p ≤ |∑ l ∈ Finset.Ico (i * 2 ^ p) ((i + 1) * 2 ^ p), ξ l ω|} := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      gcongr with p hp
      exact measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ Finset.range J, ∑ i ∈ Finset.range (n / 2 ^ p),
        ENNReal.ofReal (((2 : ℝ) ^ p * v) ^ 2 / τ p ^ 4) := by
      gcongr with p hp i hi
      have hle : i * 2 ^ p ≤ (i + 1) * 2 ^ p := Nat.mul_le_mul_right _ (Nat.le_succ i)
      have hjn : (i + 1) * 2 ^ p ≤ n :=
        (Nat.le_div_iff_mul_le (by positivity)).mp (Finset.mem_range.mp hi)
      refine (hinc (τ p) (hτpos p) _ _ hle hjn).trans (le_of_eq ?_)
      have hcard : (i + 1) * 2 ^ p - i * 2 ^ p = 2 ^ p := by
        rw [add_mul, one_mul, Nat.add_sub_cancel_left]
      simp [Finset.sum_const, Nat.card_Ico, hcard]
    _ = ENNReal.ofReal (∑ p ∈ Finset.range J, ∑ i ∈ Finset.range (n / 2 ^ p),
        ((2 : ℝ) ^ p * v) ^ 2 / τ p ^ 4) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => Finset.sum_nonneg (fun i _ => by positivity))]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    _ ≤ ENNReal.ofReal (60000 * (∑ l ∈ Finset.range n, (fun _ : ℕ => v) l) ^ 2 / t ^ 4) := by
      apply ENNReal.ofReal_le_ofReal
      have hblock : ∀ p ∈ Finset.range J, ∑ i ∈ Finset.range (n / 2 ^ p),
          ((2 : ℝ) ^ p * v) ^ 2 / τ p ^ 4 ≤ (n * v ^ 2) * ((2 : ℝ) ^ p / τ p ^ 4) := by
        intro p _
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hc : ((n / 2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ p ≤ n := by
          exact_mod_cast Nat.div_mul_le_self n (2 ^ p)
        have hτ4 : 0 < τ p ^ 4 := by positivity
        calc ((n / 2 ^ p : ℕ) : ℝ) * (((2 : ℝ) ^ p * v) ^ 2 / τ p ^ 4)
            = (((n / 2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ p) * (v ^ 2 * ((2 : ℝ) ^ p / τ p ^ 4)) := by
              ring
          _ ≤ n * (v ^ 2 * ((2 : ℝ) ^ p / τ p ^ 4)) := by gcongr
          _ = (n * v ^ 2) * ((2 : ℝ) ^ p / τ p ^ 4) := by ring
      have h2J : (2 : ℝ) ^ J ≤ 2 * n := by exact_mod_cast hJ2
      have hsumv : (∑ l ∈ Finset.range n, (fun _ : ℕ => v) l) = n * v := by simp
      rw [hsumv]
      calc ∑ p ∈ Finset.range J, ∑ i ∈ Finset.range (n / 2 ^ p), ((2 : ℝ) ^ p * v) ^ 2 / τ p ^ 4
          ≤ ∑ p ∈ Finset.range J, (n * v ^ 2) * ((2 : ℝ) ^ p / τ p ^ 4) :=
            Finset.sum_le_sum hblock
        _ = (n * v ^ 2) * ∑ p ∈ Finset.range J, (2 : ℝ) ^ p / τ p ^ 4 := by
            rw [Finset.mul_sum]
        _ ≤ (n * v ^ 2) * (30000 * 2 ^ J / t ^ 4) := by
            gcongr
            exact maximal_tau_inv_sum t ht J
        _ ≤ (n * v ^ 2) * (30000 * (2 * n) / t ^ 4) := by gcongr
        _ = 60000 * (n * v) ^ 2 / t ^ 4 := by ring

end RenormalisationCLT.CitedProofs
