import Mathlib

/-!
# Couplings of two probabilities matched on finitely many pairs of sets

This is the measure-theoretic core of Step 2 of the proof of Proposition 4.8 of the paper
(the construction of the couplings `Π_{W,W'}`).

Let `ν, ν'` be probabilities on `X`, `(A j)_{j ∈ J}`, `(A' j)_{j ∈ J}` two finite families of
pairwise disjoint measurable sets and `a j ≤ min (ν (A j)) (ν' (A' j))` weights.  Then there is a
coupling `Q` of `ν` and `ν'` giving mass at least `∑ a j` to `⋃ⱼ A j × A' j`.

The paper takes subsets `B̂ⱼ ⊂ A j`, `B̂'ⱼ ⊂ A' j` of measure exactly `a j` (using that the
conditional measures have no atoms) and puts the normalised product measure on each
`B̂ⱼ × B̂'ⱼ`.  We use instead the scaled products `a j • ν[|A j] ⊗ ν'[|A' j]`, completed by the
normalised product of the two remainders.  This gives the same estimate and needs no
non-atomicity.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {X : Type*} [MeasurableSpace X] {ι : Type*}

/-- If `a ≤ ν s`, the factor `ν[|s] univ` (which is `1` unless `ν s = 0`) can be dropped after `a`:
`a * (x * ν[|s] univ) = a * x`. -/
lemma mul_mul_cond_univ (ν : Measure X) [IsFiniteMeasure ν] {s : Set X}
    (hs : MeasurableSet s) {a : ℝ≥0∞} (ha : a ≤ ν s) (x : ℝ≥0∞) :
    a * (x * ν[|s] univ) = a * x := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · have h0 : ν s ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 h) ha).ne'
    rw [cond_apply hs, inter_univ, ENNReal.inv_mul_cancel h0 (measure_ne_top ν s), mul_one]

lemma mul_cond_univ_mul (ν : Measure X) [IsFiniteMeasure ν] {s : Set X}
    (hs : MeasurableSet s) {a : ℝ≥0∞} (ha : a ≤ ν s) (y : ℝ≥0∞) :
    a * (ν[|s] univ * y) = a * y := by
  rw [mul_comm (ν[|s] univ) y, mul_mul_cond_univ ν hs ha]

lemma mul_cond_self (ν ν' : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {s s' : Set X}
    {a : ℝ≥0∞} (ha : a ≤ ν s) (ha' : a ≤ ν' s') :
    a * (ν[|s] s * ν'[|s'] s') = a := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · have h0 : ν s ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 h) ha).ne'
    have h0' : ν' s' ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 h) ha').ne'
    rw [cond_apply_self h0 (measure_ne_top ν s), cond_apply_self h0' (measure_ne_top ν' s'),
      mul_one, mul_one]

lemma smul_cond_apply_le (ν : Measure X) [IsFiniteMeasure ν] {s : Set X}
    (hs : MeasurableSet s) {a : ℝ≥0∞} (ha : a ≤ ν s) (t : Set X) :
    (a • ν[|s]) t ≤ ν (t ∩ s) := by
  rw [_root_.smul_apply, smul_eq_mul, cond_apply hs, ← mul_assoc, inter_comm s t]
  have : a * (ν s)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact ha)
  calc a * (ν s)⁻¹ * ν (t ∩ s) ≤ 1 * ν (t ∩ s) := by gcongr
    _ = ν (t ∩ s) := one_mul _

/-- The matched part `∑ⱼ a j • ν[|A j]` is dominated by `ν`. -/
lemma sum_smul_cond_le (ν : Measure X) [IsFiniteMeasure ν] (J : Finset ι) (A : ι → Set X)
    (hA : ∀ j, MeasurableSet (A j)) (hd : (J : Set ι).PairwiseDisjoint A) (a : ι → ℝ≥0∞)
    (ha : ∀ j ∈ J, a j ≤ ν (A j)) : ∑ j ∈ J, a j • ν[|A j] ≤ ν := by
  refine Measure.le_iff.2 fun t ht => ?_
  rw [_root_.sum_apply]
  calc ∑ j ∈ J, (a j • ν[|A j]) t ≤ ∑ j ∈ J, ν (t ∩ A j) :=
        Finset.sum_le_sum fun j hj => smul_cond_apply_le ν (hA j) (ha j hj) t
    _ = ν (⋃ j ∈ J, t ∩ A j) :=
        (measure_biUnion_finset (hd.mono fun _ => inter_subset_right)
          (fun j _ => ht.inter (hA j))).symm
    _ ≤ ν t := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)

lemma sum_smul_cond_apply (ν : Measure X) (J : Finset ι) (A : ι → Set X)
    (a : ι → ℝ≥0∞) (t : Set X) :
    (∑ j ∈ J, a j • ν[|A j]) t = ∑ j ∈ J, a j * ν[|A j] t := by
  rw [_root_.sum_apply]
  rfl

/-- The remainder `ν - ∑ⱼ a j • ν[|A j]` has mass `1 - ∑ⱼ a j`. -/
lemma remainder_univ (ν : Measure X) [IsProbabilityMeasure ν] (J : Finset ι) (A : ι → Set X)
    (hA : ∀ j, MeasurableSet (A j)) (hd : (J : Set ι).PairwiseDisjoint A) (a : ι → ℝ≥0∞)
    (ha : ∀ j ∈ J, a j ≤ ν (A j)) :
    (ν - ∑ j ∈ J, a j • ν[|A j]) univ = 1 - ∑ j ∈ J, a j ∧
      ν - ∑ j ∈ J, a j • ν[|A j] + ∑ j ∈ J, a j • ν[|A j] = ν ∧
      ∑ j ∈ J, a j ≤ 1 := by
  have hle := sum_smul_cond_le ν J A hA hd a ha
  have : IsFiniteMeasure (∑ j ∈ J, a j • ν[|A j]) := isFiniteMeasure_of_le ν hle
  have hadd := Measure.sub_add_cancel_of_le hle
  have hS : (∑ j ∈ J, a j • ν[|A j]) univ = ∑ j ∈ J, a j := by
    rw [sum_smul_cond_apply ν J A a]
    refine Finset.sum_congr rfl fun j hj => ?_
    simpa using mul_mul_cond_univ ν (hA j) (ha j hj) 1
  have h1 := congrArg (fun m : Measure X => m univ) hadd
  simp only [_root_.add_apply, measure_univ] at h1
  refine ⟨?_, hadd, ?_⟩
  · rw [← hS]
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h1
  · rw [← hS, ← h1]; exact le_add_self

/-- **Matched coupling.**  Two probabilities `ν, ν'` with finitely many pairwise disjoint
measurable sets `A j`, `A' j` and weights `a j ≤ ν (A j)`, `a j ≤ ν' (A' j)` admit a coupling `Q`
with `Q ((⋃ⱼ A j × A' j)ᶜ) ≤ 1 - ∑ⱼ a j`. -/
theorem exists_coupling_of_matched (ν ν' : Measure X) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (J : Finset ι) (A A' : ι → Set X)
    (hA : ∀ j, MeasurableSet (A j)) (hA' : ∀ j, MeasurableSet (A' j))
    (hd : (J : Set ι).PairwiseDisjoint A) (hd' : (J : Set ι).PairwiseDisjoint A')
    (a : ι → ℝ≥0∞) (ha : ∀ j ∈ J, a j ≤ ν (A j)) (ha' : ∀ j ∈ J, a j ≤ ν' (A' j)) :
    ∃ Q : Measure (X × X), IsProbabilityMeasure Q ∧ Q.map Prod.fst = ν ∧
      Q.map Prod.snd = ν' ∧ Q (⋃ j ∈ J, A j ×ˢ A' j)ᶜ ≤ 1 - ∑ j ∈ J, a j := by
  set S := ∑ j ∈ J, a j • ν[|A j] with hSdef
  set S' := ∑ j ∈ J, a j • ν'[|A' j] with hS'def
  set ρ := ν - S with hρ
  set ρ' := ν' - S' with hρ'
  obtain ⟨hρu, hρadd, hsum⟩ := remainder_univ ν J A hA hd a ha
  obtain ⟨hρ'u, hρ'add, -⟩ := remainder_univ ν' J A' hA' hd' a ha'
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le ν Measure.sub_le
  have : IsFiniteMeasure ρ' := isFiniteMeasure_of_le ν' Measure.sub_le
  set R := 1 - ∑ j ∈ J, a j with hR
  have hRtop : R ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  -- `R⁻¹ * (x * R) = x` for `x ≤ R`
  have hRcancel : ∀ x : ℝ≥0∞, x ≤ R → R⁻¹ * (x * R) = x := by
    intro x hx
    rcases eq_or_ne R 0 with h0 | h0
    · have : x = 0 := le_antisymm (h0 ▸ hx) bot_le
      simp [this]
    · rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel h0 hRtop, mul_one]
  set Q : Measure (X × X) :=
    (∑ j ∈ J, a j • (ν[|A j]).prod (ν'[|A' j])) + R⁻¹ • ρ.prod ρ' with hQ
  have hQapply : ∀ s t : Set X, Q (s ×ˢ t) =
      (∑ j ∈ J, a j * (ν[|A j] s * ν'[|A' j] t)) + R⁻¹ * (ρ s * ρ' t) := by
    intro s t
    simp only [hQ, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Measure.prod_prod]
  have hfst : Q.map Prod.fst = ν := by
    ext t ht
    rw [Measure.map_apply measurable_fst ht, ← prod_univ, hQapply, hρ'u]
    have h1 : ∑ j ∈ J, a j * (ν[|A j] t * ν'[|A' j] univ) = S t := by
      rw [hSdef, sum_smul_cond_apply ν J A a]
      exact Finset.sum_congr rfl fun j hj => mul_mul_cond_univ ν' (hA' j) (ha' j hj) _
    rw [h1, hRcancel _ (hρu ▸ measure_mono (subset_univ t)), add_comm]
    conv_rhs => rw [← hρadd]
    rfl
  have hsnd : Q.map Prod.snd = ν' := by
    ext t ht
    rw [Measure.map_apply measurable_snd ht, ← univ_prod, hQapply, hρu]
    have h1 : ∑ j ∈ J, a j * (ν[|A j] univ * ν'[|A' j] t) = S' t := by
      rw [hS'def, sum_smul_cond_apply ν' J A' a]
      exact Finset.sum_congr rfl fun j hj => mul_cond_univ_mul ν (hA j) (ha j hj) _
    rw [h1, mul_comm R, hRcancel _ (hρ'u ▸ measure_mono (subset_univ t)), add_comm]
    conv_rhs => rw [← hρ'add]
    rfl
  have hprob : IsProbabilityMeasure Q := by
    constructor
    have := congrArg (fun m : Measure X => m univ) hfst
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this
  refine ⟨Q, hprob, hfst, hsnd, ?_⟩
  have hU : MeasurableSet (⋃ j ∈ J, A j ×ˢ A' j) :=
    Finset.measurableSet_biUnion _ fun j _ => (hA j).prod (hA' j)
  rw [prob_compl_eq_one_sub hU]
  refine tsub_le_tsub_left ?_ 1
  calc ∑ j ∈ J, a j
      = ∑ j ∈ J, (a j • (ν[|A j]).prod (ν'[|A' j])) (A j ×ˢ A' j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [_root_.smul_apply, smul_eq_mul, Measure.prod_prod,
          mul_cond_self ν ν' (ha j hj) (ha' j hj)]
    _ ≤ ∑ j ∈ J, (a j • (ν[|A j]).prod (ν'[|A' j])) (⋃ j ∈ J, A j ×ˢ A' j) :=
        Finset.sum_le_sum fun j hj => measure_mono (subset_biUnion_of_mem (u := fun j =>
          A j ×ˢ A' j) hj)
    _ = (∑ j ∈ J, a j • (ν[|A j]).prod (ν'[|A' j])) (⋃ j ∈ J, A j ×ˢ A' j) :=
        (_root_.sum_apply _ _ _).symm
    _ ≤ Q (⋃ j ∈ J, A j ×ˢ A' j) := by
        rw [hQ, _root_.add_apply]; exact le_self_add

omit [MeasurableSpace X] in
/-- The orbit-diameter estimate in Step 1 of Proposition 4.8. Each point in a target cell
shadows a point in the corresponding subset of the reference plaque. The reference subset
has diameter at most `exp (-2 * ell * n)`, where `exp ell` bounds the expansion in one step. -/
theorem orbit_dist_le_of_shadowing_reference_cell [PseudoMetricSpace X] (T : X → X)
    {B C : Set X} {n m : ℕ} {ell c γ A r : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (hcellRate : c ≤ ell) (hm : m ≤ n) (hr : r ≤ Real.exp (-(c + γ) * n))
    (hexp : ∀ x y : X, ∀ k : ℕ,
      dist (T^[k] x) (T^[k] y) ≤ Real.exp (ell * k) * dist x y)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ Real.exp (-2 * ell * n))
    (hshadow : ∀ z ∈ B, ∃ y ∈ C, ∀ k ≤ n,
      dist (T^[k] z) (T^[k] y) ≤ A * r * Real.exp (γ * k)) :
    ∀ z ∈ B, ∀ z' ∈ B, ∀ k ≤ n,
      dist (T^[k] z) (T^[k] z') ≤ (2 * A + 1) * Real.exp (-c * m) := by
  intro z hz z' hz' k hk
  obtain ⟨y, hy, hzy⟩ := hshadow z hz
  obtain ⟨y', hy', hzy'⟩ := hshadow z' hz'
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hell : 0 ≤ ell := hc.trans hcellRate
  have hside : A * r * Real.exp (γ * k) ≤ A * Real.exp (-c * n) := by
    calc
      _ ≤ A * Real.exp (-(c + γ) * n) * Real.exp (γ * k) := by gcongr
      _ = A * Real.exp (-(c + γ) * n + γ * k) := by
        rw [mul_assoc, Real.exp_add]
      _ ≤ _ := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hkR hγ]
  have hmiddle : dist (T^[k] y) (T^[k] y') ≤ Real.exp (-c * n) := by
    calc
      _ ≤ Real.exp (ell * k) * dist y y' := hexp _ _ _
      _ ≤ Real.exp (ell * k) * Real.exp (-2 * ell * n) := by
        gcongr
        exact hdiam y hy y' hy'
      _ = Real.exp (ell * k + -2 * ell * n) := by rw [Real.exp_add]
      _ ≤ _ := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hkR hell,
          mul_le_mul_of_nonneg_right hcellRate (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  have hlast := (hzy' k hk).trans hside
  rw [dist_comm] at hlast
  calc
    _ ≤ dist (T^[k] z) (T^[k] y) + dist (T^[k] y) (T^[k] y') +
        dist (T^[k] y') (T^[k] z') := dist_triangle4 _ _ _ _
    _ ≤ A * Real.exp (-c * n) + Real.exp (-c * n) + A * Real.exp (-c * n) :=
      add_le_add (add_le_add ((hzy k hk).trans hside) hmiddle) hlast
    _ = (2 * A + 1) * Real.exp (-c * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmR (neg_nonpos.mpr hc))) (by positivity)

/-- Step 2 of Proposition 4.8. If each conditional measure sees the target cells with the
lower mass bound in (B1), and each cell satisfies the strengthened (B2), the conditional
measures can be coupled with exceptional mass at most `3 * ε`. Here `n₀` is the entrance
time into the cells, and `[b,m]` is the time window to be controlled. -/
theorem exists_orbit_coupling_of_good_cells [PseudoMetricSpace X] [DecidableEq ι] (T : X → X)
    (hT : Measurable T) (μ ν ν' : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (B : ι → Set X)
    (J J' : Finset ι) (hB : ∀ j, MeasurableSet (B j))
    (hd : (↑(J ∪ J') : Set ι).PairwiseDisjoint B)
    {ε : ℝ≥0∞} (hε : ε ≠ ∞) (n₀ n b m : ℕ) (R : ℝ)
    (hJ : μ (⋃ j ∈ J, B j)ᶜ ≤ ε) (hJ' : μ (⋃ j ∈ J', B j)ᶜ ≤ ε)
    (hν : ∀ j ∈ J, μ (B j) / (1 + ε) ≤ ν ((T^[n₀]) ⁻¹' B j))
    (hν' : ∀ j ∈ J', μ (B j) / (1 + ε) ≤ ν' ((T^[n₀]) ⁻¹' B j))
    (hb : n₀ ≤ b) (hm : m ≤ n₀ + n)
    (hclose : ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, ∀ k ≤ n,
      dist (T^[k] x) (T^[k] y) ≤ R) :
    ∃ Q : Measure (X × X), IsProbabilityMeasure Q ∧ Q.map Prod.fst = ν ∧ Q.map Prod.snd = ν' ∧
      Q {z | ∀ i : ℕ, b ≤ i → i ≤ m → dist (T^[i] z.1) (T^[i] z.2) ≤ R}ᶜ ≤ 3 * ε := by
  classical
  let I := J ∩ J'
  let A := fun j => (T^[n₀]) ⁻¹' B j
  let a := fun j => μ (B j) / (1 + ε)
  have hIJ : (↑I : Set ι) ⊆ (↑(J ∪ J') : Set ι) := by
    intro j hj
    exact Finset.mem_union_left _ ((Finset.mem_inter.mp hj).1)
  have hdI : (↑I : Set ι).PairwiseDisjoint B :=
    fun i hi j hj hij => hd (hIJ hi) (hIJ hj) hij
  have hdA : (↑I : Set ι).PairwiseDisjoint A :=
    fun i hi j hj hij => (hdI hi hj hij).preimage _
  have hA : ∀ j, MeasurableSet (A j) := fun j => hT.iterate _ (hB j)
  have ha : ∀ j ∈ I, a j ≤ ν (A j) :=
    fun j hj => hν j (Finset.mem_inter.mp hj).1
  have ha' : ∀ j ∈ I, a j ≤ ν' (A j) :=
    fun j hj => hν' j (Finset.mem_inter.mp hj).2
  obtain ⟨Q, hQ, hf, hs, hbad⟩ :=
    exists_coupling_of_matched ν ν' I A A hA hA hdA hdA a
      ha ha'
  have hgood : (⋃ j ∈ I, A j ×ˢ A j) ⊆
      {z | ∀ i : ℕ, b ≤ i → i ≤ m → dist (T^[i] z.1) (T^[i] z.2) ≤ R} := by
    intro z hz i hi him
    obtain ⟨j, _, hx, hy⟩ := mem_iUnion₂.mp hz
    have hle : n₀ ≤ i := hb.trans hi
    have hkn : i - n₀ ≤ n := by omega
    have heq : i = (i - n₀) + n₀ := by omega
    conv_lhs => rw [heq, Function.iterate_add_apply, Function.iterate_add_apply]
    exact hclose j _ hx _ hy _ hkn
  have hU : (⋃ j ∈ I, B j) = (⋃ j ∈ J, B j) ∩ (⋃ j ∈ J', B j) := by
    ext x
    simp only [mem_iUnion, exists_prop, mem_inter_iff]
    constructor
    · rintro ⟨j, hj, hx⟩
      obtain ⟨hjJ, hjJ'⟩ := Finset.mem_inter.mp hj
      exact ⟨⟨j, hjJ, hx⟩, ⟨j, hjJ', hx⟩⟩
    · rintro ⟨⟨j, hj, hx⟩, ⟨k, hk, hy⟩⟩
      have heq : j = k := by
        by_contra hne
        exact (Set.disjoint_left.mp
          (hd (Finset.mem_union_left _ hj) (Finset.mem_union_right _ hk) hne)) hx hy
      subst k
      exact ⟨j, Finset.mem_inter.mpr ⟨hj, hk⟩, hx⟩
  have hmiss : μ (⋃ j ∈ I, B j)ᶜ ≤ ε + ε := by
    rw [hU, compl_inter]
    exact (measure_union_le _ _).trans (add_le_add hJ hJ')
  have hfactor : (1 + ε : ℝ≥0∞) ≠ 0 := by positivity
  have hfactorTop : (1 + ε : ℝ≥0∞) ≠ ∞ := ENNReal.add_ne_top.2 ⟨by simp, hε⟩
  have hmass : (∑ j ∈ I, a j) * (1 + ε) = μ (⋃ j ∈ I, B j) := by
    rw [Finset.sum_mul, measure_biUnion_finset hdI (fun j _ => hB j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hfactor hfactorTop]
  have hMle : (∑ j ∈ I, a j) ≤ 1 := by
    calc
      (∑ j ∈ I, a j) ≤ (∑ j ∈ I, a j) * (1 + ε) := by simp [mul_add]
      _ ≤ 1 := hmass ▸ prob_le_one
  have hmeas : MeasurableSet (⋃ j ∈ I, B j) :=
    Finset.measurableSet_biUnion _ (fun j _ => hB j)
  have htotal : 1 ≤ (∑ j ∈ I, a j) + 3 * ε := by
    calc
      1 = μ (⋃ j ∈ I, B j) + μ (⋃ j ∈ I, B j)ᶜ := by
        rw [measure_add_measure_compl hmeas, measure_univ]
      _ ≤ (∑ j ∈ I, a j) * (1 + ε) + (ε + ε) := by
        rw [hmass]
        gcongr
      _ ≤ (∑ j ∈ I, a j) + 3 * ε := by
        rw [mul_add, mul_one, add_assoc, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num,
          add_mul, add_mul, one_mul, add_assoc]
        exact add_le_add_right (add_le_add_left (mul_le_of_le_one_left' hMle) _) _
  exact ⟨Q, hQ, hf, hs, (measure_mono (compl_subset_compl.mpr hgood)).trans
    (hbad.trans (tsub_le_iff_right.mpr (by simpa [add_comm] using htotal)))⟩

end RenormalisationCLT.Pesin.Maldonado
