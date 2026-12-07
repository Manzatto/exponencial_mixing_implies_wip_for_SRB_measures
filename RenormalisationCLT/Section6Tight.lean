import RenormalisationCLT.Paths
import RenormalisationCLT.Section3

/-!
# Section 4.2: tightness

Lemma 4.3 and Corollary 4.5.  Theorem 4.4 (Billingsley) is `Theorem_4_4` in
`RenormalisationCLT.Cited`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

noncomputable section

namespace RenormalisationCLT

section PolyG

variable {M : Type*} (T : M → M) (u : M → ℝ)

/-- The unnormalised polygonal function `q ↦ ∑_{i<n} u(T^i x) clamp01(q - i)`. -/
def tightPolyG (n : ℕ) (x : M) (q : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, u (T^[i] x) * clamp01 (q - i)

theorem polygonal_apply_eq_tightPolyG (n : ℕ) (x : M) (t : I) :
    polygonal T u n x t = tightPolyG T u n x (n * t) / Real.sqrt n := rfl

theorem tight_clamp01_natCast_sub (k i : ℕ) : clamp01 ((k : ℝ) - i) = if i < k then 1 else 0 := by
  unfold clamp01
  split_ifs with h
  · have h1 : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h
    push_cast at h1
    rw [min_eq_right (by linarith)]; simp
  · have h1 : (k : ℝ) ≤ i := by exact_mod_cast not_lt.1 h
    rw [min_eq_left (by linarith)]; exact max_eq_left (by linarith)

theorem tightPolyG_natCast (n : ℕ) (x : M) (k : ℕ) (hk : k ≤ n) :
    tightPolyG T u n x k = birkhoffSum T u k x := by
  unfold tightPolyG birkhoffSum
  simp_rw [tight_clamp01_natCast_sub, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem tight_clamp01_cell_sub (j i : ℕ) {p q : ℝ} (hp : (j : ℝ) ≤ p) (hpq : p ≤ q)
    (hq : q ≤ j + 1) :
    clamp01 (q - i) - clamp01 (p - i) = if i = j then q - p else 0 := by
  unfold clamp01
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [ite_eq_right h.ne, min_eq_right (by linarith), min_eq_right (by linarith)]; simp
  · rw [ite_eq_left rfl, min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [ite_eq_right h.ne', min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]; simp

theorem abs_tightPolyG_sub_le_cell (n : ℕ) (x : M) {a : ℝ} (ha : ∀ y, |u y| ≤ a) (j : ℕ) {p q : ℝ}
    (hp : (j : ℝ) ≤ p) (hpq : p ≤ q) (hq : q ≤ j + 1) :
    |tightPolyG T u n x q - tightPolyG T u n x p| ≤ a * (q - p) := by
  unfold tightPolyG
  rw [← Finset.sum_sub_distrib]
  have : ∀ i ∈ Finset.range n, u (T^[i] x) * clamp01 (q - i) - u (T^[i] x) * clamp01 (p - i)
      = if i = j then u (T^[i] x) * (q - p) else 0 := by
    intro i _
    rw [← mul_sub, tight_clamp01_cell_sub j i hp hpq hq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  have hd : 0 ≤ q - p := sub_nonneg.2 hpq
  split_ifs
  · rw [abs_mul, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_right (ha _) hd
  · simpa using mul_nonneg ((abs_nonneg _).trans (ha x)) hd

theorem tight_add3_pow_four_le (x y z : ℝ) : (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have h1 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have h2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≤ 3 * (x ^ 4 + y ^ 4 + z ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (x ^ 2 - z ^ 2)]
  calc (x + y + z) ^ 4 = ((x + y + z) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 9 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by ring
    _ ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by linarith

theorem tight_pow_four_le_of_abs_le {X a d D : ℝ} (hX : |X| ≤ a * d) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hdD : d ≤ D) : X ^ 4 ≤ a ^ 4 * D ^ 2 := by
  have h1 : X ^ 4 ≤ (a * d) ^ 4 := by
    rw [← Even.pow_abs ⟨2, rfl⟩ X]; exact pow_le_pow_left₀ (abs_nonneg _) hX 4
  have h2 : d ^ 4 ≤ d ^ 2 := pow_le_pow_of_le_one hd0 hd1 (by norm_num)
  have h3 : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hd0 hdD 2
  have ha4 : 0 ≤ a ^ 4 := by positivity
  calc X ^ 4 ≤ (a * d) ^ 4 := h1
    _ = a ^ 4 * d ^ 4 := by ring
    _ ≤ a ^ 4 * D ^ 2 := mul_le_mul_of_nonneg_left (h2.trans h3) ha4

/-- The pointwise estimate behind Lemma 4.3. -/
theorem tightPolyG_sub_pow_four_le (n : ℕ) (x : M) {a : ℝ} (ha : ∀ y, |u y| ≤ a)
    {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqn : q ≤ n) :
    (tightPolyG T u n x q - tightPolyG T u n x p) ^ 4 ≤
      27 * (2 * (a ^ 4 * (q - p) ^ 2) +
        birkhoffSum T u (⌊q⌋₊ - ⌈p⌉₊) (T^[⌈p⌉₊] x) ^ 4) := by
  have hq0 : 0 ≤ q := hp0.trans hpq
  set A := ⌈p⌉₊ with hA
  set B := ⌊q⌋₊ with hB
  have hBq : (B : ℝ) ≤ q := Nat.floor_le hq0
  have hqB : q ≤ B + 1 := (Nat.lt_floor_add_one q).le
  have hpA : p ≤ A := Nat.le_ceil p
  by_cases hAB : A ≤ B
  · have hBn : B ≤ n := Nat.floor_le_of_le hqn
    have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
    have hA1 : (A : ℝ) ≤ ⌊p⌋₊ + 1 := by exact_mod_cast Nat.ceil_le_floor_add_one p
    have hsplit : tightPolyG T u n x q - tightPolyG T u n x p =
        (tightPolyG T u n x q - tightPolyG T u n x B) + birkhoffSum T u (B - A) (T^[A] x) +
          (tightPolyG T u n x A - tightPolyG T u n x p) := by
      have h := birkhoffSum_add_right_apply T u A (B - A) x
      rw [Nat.add_sub_cancel' hAB] at h
      rw [tightPolyG_natCast T u n x B hBn, tightPolyG_natCast T u n x A (hAB.trans hBn)]
      linarith
    have e1 := abs_tightPolyG_sub_le_cell T u n x ha B le_rfl hBq hqB
    have e3 := abs_tightPolyG_sub_le_cell T u n x ha ⌊p⌋₊ (Nat.floor_le hp0) hpA hA1
    have f1 := tight_pow_four_le_of_abs_le e1 (by linarith) (by linarith) (by linarith : q - B ≤ q - p)
    have f3 := tight_pow_four_le_of_abs_le e3 (by linarith) (by linarith [Nat.floor_le hp0])
      (by linarith : (A : ℝ) - p ≤ q - p)
    rw [hsplit]
    refine (tight_add3_pow_four_le _ _ _).trans ?_
    linarith
  · have hBp : (B : ℝ) < p := Nat.lt_ceil.1 (not_le.1 hAB)
    have h0 : B - A = 0 := by omega
    rw [h0, birkhoffSum_zero_apply]
    have e := abs_tightPolyG_sub_le_cell T u n x ha B hBp.le hpq hqB
    have f := tight_pow_four_le_of_abs_le e (by linarith) (by linarith) le_rfl
    have : 0 ≤ a ^ 4 * (q - p) ^ 2 := by positivity
    norm_num
    linarith

end PolyG

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem Standing.tight_abs_f_le (S : Standing M) : ∃ a : ℝ, 0 ≤ a ∧ ∀ y, |S.f y| ≤ a := by
  obtain ⟨A, a, h, ha0, -, -, hfa, -⟩ := S.f_holder
  exact ⟨a, ha0, hfa⟩

theorem tight_continuous_birkhoffSum_iterate {X : Type*} [TopologicalSpace X] {T : X → X} {u : X → ℝ}
    (hT : Continuous T) (hu : Continuous u) (k j : ℕ) :
    Continuous (fun x => birkhoffSum T u k (T^[j] x)) := by
  unfold birkhoffSum
  exact continuous_finsetSum _ (fun i _ => hu.comp ((hT.iterate i).comp (hT.iterate j)))

theorem Standing.tight_integrable_of_continuous (S : Standing M) {g : M → ℝ} (hg : Continuous g) :
    Integrable g S.μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- Invariance and the fourth moment bound of Corollary 3.3. -/
theorem Standing.tight_integral_birkhoffSum_pow_four_le (S : Standing M) (M₄ : ℝ)
    (hM₄ : ∀ n : ℕ, 1 ≤ n → ∫ x, (S.Sn n x / Real.sqrt n) ^ 4 ∂S.μ ≤ M₄) (k j : ℕ) :
    ∫ x, birkhoffSum S.T S.f k (S.T^[j] x) ^ 4 ∂S.μ ≤ max M₄ 0 * (k : ℝ) ^ 2 := by
  have hT := S.T.continuous
  have hf := S.continuous_f
  have hinv : ∫ x, birkhoffSum S.T S.f k (S.T^[j] x) ^ 4 ∂S.μ =
      ∫ x, birkhoffSum S.T S.f k x ^ 4 ∂S.μ := by
    have hmp := S.inv.iterate j
    have hc : Continuous (fun x => birkhoffSum S.T S.f k x ^ 4) :=
      (by simpa using tight_continuous_birkhoffSum_iterate hT hf k 0 :
        Continuous (fun x => birkhoffSum S.T S.f k x)).pow 4
    rw [← integral_map (hT.iterate j).measurable.aemeasurable hc.aestronglyMeasurable,
      hmp.map_eq]
  rw [hinv]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := hM₄ k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have heq : ∀ x, (S.Sn k x / Real.sqrt k) ^ 4 = birkhoffSum S.T S.f k x ^ 4 / (k : ℝ) ^ 2 := by
      intro x
      rw [div_pow]
      congr 1
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hk'.le]
    simp_rw [heq, integral_div] at h
    rw [div_le_iff₀ (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- **Lemma 4.3**. -/
theorem Lemma_4_3 (S : Standing M) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ s t : I, s ≤ t →
      ∫ x, |S.W n x t - S.W n x s| ^ 4 ∂S.μ ≤ C * ((t : ℝ) - s) ^ 2 := by
  obtain ⟨a, ha0, ha⟩ := S.tight_abs_f_le
  obtain ⟨M₄, hM₄⟩ := (Corollary_3_3 S).2.2
  refine ⟨27 * (2 * a ^ 4 + max M₄ 0), fun n hn s t hst => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hst' : (s : ℝ) ≤ t := hst
  have hp0 : 0 ≤ (n : ℝ) * s := mul_nonneg hn'.le s.2.1
  have hpq : (n : ℝ) * s ≤ n * t := mul_le_mul_of_nonneg_left hst' hn'.le
  have hqn : (n : ℝ) * t ≤ n := by have := t.2.2; nlinarith
  have hk : ((⌊(n : ℝ) * t⌋₊ - ⌈(n : ℝ) * s⌉₊ : ℕ) : ℝ) ≤ n * (t - s) := by
    by_cases h : ⌈(n : ℝ) * s⌉₊ ≤ ⌊(n : ℝ) * t⌋₊
    · rw [Nat.cast_sub h]
      linarith [Nat.floor_le (hp0.trans hpq), Nat.le_ceil ((n : ℝ) * s)]
    · have : ⌊(n : ℝ) * t⌋₊ - ⌈(n : ℝ) * s⌉₊ = 0 := by omega
      rw [this]; simp; nlinarith
  set k := ⌊(n : ℝ) * t⌋₊ - ⌈(n : ℝ) * s⌉₊ with hk_def
  set j := ⌈(n : ℝ) * s⌉₊ with hj_def
  have hpt : ∀ x, |S.W n x t - S.W n x s| ^ 4 ≤ 27 * (2 * a ^ 4) * ((t : ℝ) - s) ^ 2 +
      27 / (n : ℝ) ^ 2 * birkhoffSum S.T S.f k (S.T^[j] x) ^ 4 := by
    intro x
    have h := tightPolyG_sub_pow_four_le S.T S.f n x ha hp0 hpq hqn
    rw [Even.pow_abs ⟨2, rfl⟩]
    simp only [Standing.W, polygonal_apply_eq_tightPolyG, ← sub_div, div_pow]
    have hsq : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hn'.le]
    rw [hsq, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have hint_B : Integrable (fun x => birkhoffSum S.T S.f k (S.T^[j] x) ^ 4) S.μ :=
    S.tight_integrable_of_continuous
      ((tight_continuous_birkhoffSum_iterate S.T.continuous S.continuous_f k j).pow 4)
  have hM : 0 ≤ max M₄ 0 := le_max_right _ _
  have hk2 : (k : ℝ) ^ 2 ≤ (n * ((t : ℝ) - s)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
  have hlast : 27 / (n : ℝ) ^ 2 * (max M₄ 0 * (k : ℝ) ^ 2) ≤ 27 * max M₄ 0 * ((t : ℝ) - s) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hk2 (by positivity : (0 : ℝ) ≤ 27 * max M₄ 0)
    linarith [show 27 * max M₄ 0 * (n * ((t : ℝ) - s)) ^ 2 =
      27 * max M₄ 0 * ((t : ℝ) - s) ^ 2 * (n : ℝ) ^ 2 by ring]
  calc ∫ x, |S.W n x t - S.W n x s| ^ 4 ∂S.μ
      ≤ ∫ x, (27 * (2 * a ^ 4) * ((t : ℝ) - s) ^ 2 +
          27 / (n : ℝ) ^ 2 * birkhoffSum S.T S.f k (S.T^[j] x) ^ 4) ∂S.μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          ((integrable_const _).add (hint_B.const_mul _)) (Eventually.of_forall hpt)
    _ = 27 * (2 * a ^ 4) * ((t : ℝ) - s) ^ 2 +
          27 / (n : ℝ) ^ 2 * ∫ x, birkhoffSum S.T S.f k (S.T^[j] x) ^ 4 ∂S.μ := by
        rw [integral_add (integrable_const _) (hint_B.const_mul _), integral_const,
          integral_const_mul]
        simp
    _ ≤ 27 * (2 * a ^ 4) * ((t : ℝ) - s) ^ 2 + 27 / (n : ℝ) ^ 2 * (max M₄ 0 * (k : ℝ) ^ 2) := by
        gcongr
        exact S.tight_integral_birkhoffSum_pow_four_le M₄ hM₄ k j
    _ ≤ 27 * (2 * a ^ 4 + max M₄ 0) * ((t : ℝ) - s) ^ 2 := by linarith

theorem Standing.tight_W_zero_eq (S : Standing M) (x : M) : S.W 0 x = 0 := by
  ext t; simp [Standing.W, polygonal]

theorem Standing.tight_P_map_eval_zero (S : Standing M) (n : ℕ) :
    (S.P n : Measure PathSpace).map (fun w => w 0) = Measure.dirac 0 := by
  rw [Standing.P, law_val,
    Measure.map_map (continuous_eval_const (0 : I)).measurable (S.measurable_W n)]
  have : ((fun w : PathSpace => w 0) ∘ S.W n) = fun _ => (0 : ℝ) := by
    funext x; exact polygonal_zero _ _ n x
  rw [this, Measure.map_const]
  simp

/-- Markov's inequality and Lemma 4.3: the increment hypothesis of Theorem 4.4. -/
theorem Standing.tight_meas_inc_le (S : Standing M) (C : ℝ)
    (hC : ∀ n : ℕ, 1 ≤ n → ∀ s t : I, s ≤ t →
      ∫ x, |S.W n x t - S.W n x s| ^ 4 ∂S.μ ≤ C * ((t : ℝ) - s) ^ 2)
    (n : ℕ) (s t : I) (hst : s ≤ t) (l : ℝ) (hl : 0 < l) :
    (S.P n : Measure PathSpace) {w | l ≤ |w t - w s|} ≤
      ENNReal.ofReal (C * ((t : ℝ) - s) ^ 2 / l ^ 4) := by
  have hev : Continuous (fun w : PathSpace => |w t - w s|) :=
    ((continuous_eval_const t).sub (continuous_eval_const s)).abs
  have hmeas : MeasurableSet {w : PathSpace | l ≤ |w t - w s|} :=
    (isClosed_le continuous_const hev).measurableSet
  rw [Standing.P, law_val, Measure.map_apply (S.measurable_W n) hmeas]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : S.W 0 ⁻¹' {w : PathSpace | l ≤ |w t - w s|} = ∅ := by
      ext x; simp [S.tight_W_zero_eq x, hl]
    rw [this, measure_empty]; exact zero_le
  · have hset : S.W n ⁻¹' {w : PathSpace | l ≤ |w t - w s|} =
        {x | l ^ 4 ≤ |S.W n x t - S.W n x s| ^ 4} := by
      ext x; simp only [mem_preimage, mem_ofPred_eq]
      exact (pow_le_pow_iff_left₀ hl.le (abs_nonneg _) (by norm_num)).symm
    rw [hset, ← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have hcont : Continuous (fun x => |S.W n x t - S.W n x s| ^ 4) :=
      (hev.comp (S.continuous_W n)).pow 4
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := S.μ)
      (Eventually.of_forall fun x => by positivity) (S.tight_integrable_of_continuous hcont) (l ^ 4)
    rw [le_div_iff₀ (by positivity)]
    linarith [hC n hn s t hst]

/-- Tightness of `{ℙ_n}` (first part of Corollary 4.5). -/
theorem Standing.isTight_P (S : Standing M) :
    IsTightMeasureSet (range fun n => (S.P n : Measure PathSpace)) := by
  obtain ⟨C, hC⟩ := Lemma_4_3 S
  set C' := max C 0 with hC'_def
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC' : ∀ n : ℕ, 1 ≤ n → ∀ s t : I, s ≤ t →
      ∫ x, |S.W n x t - S.W n x s| ^ 4 ∂S.μ ≤ C' * ((t : ℝ) - s) ^ 2 :=
    fun n hn s t hst => (hC n hn s t hst).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have key : ∀ (s t : ℝ) (l : ℝ), 0 < l →
      l ^ (-(4 : ℝ)) * |Real.sqrt C' * t - Real.sqrt C' * s| ^ (2 : ℝ) =
        C' * (t - s) ^ 2 / l ^ 4 := by
    intro s t l hl
    rw [Real.rpow_neg hl.le, Real.rpow_two, sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt hC'0]
    norm_num
    ring
  refine Theorem_4_4 (fun n => (S.P n : Measure PathSpace)) (Real.sqrt C') ?_ ?_
  · intro n
    show ∀ᵐ w ∂(S.μ.map (S.W n)), w 0 = 0
    rw [ae_map_iff (S.measurable_W n).aemeasurable
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet]
    exact Eventually.of_forall fun x => by simp [Standing.W, polygonal_zero]
  · intro n t₁ t₂ l hl
    show (S.P n : Measure PathSpace) {w | l ≤ |w t₂ - w t₁|} ≤
      ENNReal.ofReal (l ^ (-(4 : ℝ)) *
        |Real.sqrt C' * (t₂ : ℝ) - Real.sqrt C' * (t₁ : ℝ)| ^ (2 : ℝ))
    rcases le_total t₁ t₂ with h | h
    · rw [key _ _ _ hl]; exact S.tight_meas_inc_le C' hC' n t₁ t₂ h l hl
    · have e1 : {w : PathSpace | l ≤ |w t₂ - w t₁|} = {w | l ≤ |w t₁ - w t₂|} := by
        ext w; simp only [mem_ofPred_eq, abs_sub_comm]
      rw [e1, show |Real.sqrt C' * (t₂ : ℝ) - Real.sqrt C' * (t₁ : ℝ)| =
        |Real.sqrt C' * (t₁ : ℝ) - Real.sqrt C' * (t₂ : ℝ)| from abs_sub_comm _ _, key _ _ _ hl]
      exact S.tight_meas_inc_le C' hC' n t₂ t₁ h l hl

/-- Prokhorov: the closure of `{ℙ_n}` is compact. -/
theorem Standing.isCompact_closure_range_P (S : Standing M) : IsCompact (closure (range S.P)) := by
  apply isCompact_closure_of_isTightMeasureSet
  convert S.isTight_P using 1
  ext ν; simp

/-- **Corollary 4.5**. -/
theorem Corollary_4_5 (S : Standing M) :
    IsTightMeasureSet (range fun n => (S.P n : Measure PathSpace)) ∧
    ∀ k : ℕ → ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P' : ProbabilityMeasure PathSpace,
      Tendsto (fun l => S.P (k (φ l))) atTop (𝓝 P') := by
  refine ⟨S.isTight_P, fun k => ?_⟩
  obtain ⟨P', -, φ, hφ, hlim⟩ := S.isCompact_closure_range_P.tendsto_subseq
    (x := fun l => S.P (k l)) (fun l => subset_closure ⟨k l, rfl⟩)
  exact ⟨φ, hφ, P', hlim⟩

end RenormalisationCLT
