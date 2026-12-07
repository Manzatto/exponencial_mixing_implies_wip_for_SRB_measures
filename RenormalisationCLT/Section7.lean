import RenormalisationCLT.Section2EM

/-!
# Section 7: small balls and nondegenerate observables

Lemma 7.2, Lemma 7.3 and Proposition 7.4.  Here `μ` is any invariant probability without atoms
satisfying (EM); the SRB property is not used.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### Bump functions (Lemma 7.2) -/

/-- A function with values in `[0,1]` which is `2/ρ`-Lipschitz has `‖φ‖_{C^α} ≤ 3/ρ` for
`0 < ρ ≤ 1`. -/
theorem holderNormLE_of_lip_unit {α ρ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {φ : M → ℝ} (h01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hlip : ∀ x y, |φ x - φ y| ≤ 2 / ρ * dist x y) : HolderNormLE α φ (3 / ρ) := by
  have h2 : 1 ≤ 2 / ρ := by rw [le_div_iff₀ hρ]; linarith
  refine ⟨1, 2 / ρ, zero_le_one, by positivity, ?_, ?_, ?_⟩
  · have : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
    have e : (3 : ℝ) / ρ = 1 / ρ + 2 / ρ := by ring
    rw [e]; linarith
  · intro x; rw [abs_le]; constructor <;> linarith [h01 x]
  · intro x y
    rcases le_or_gt (dist x y) 1 with h | h
    · calc |φ x - φ y| ≤ 2 / ρ * dist x y := hlip x y
        _ ≤ 2 / ρ * dist x y ^ α := by
          gcongr; exact Real.self_le_rpow_of_le_one dist_nonneg h hα1
    · have h1 : 1 ≤ dist x y ^ α := Real.one_le_rpow h.le hα.le
      have : |φ x - φ y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h01 x, h01 y]
      calc |φ x - φ y| ≤ 1 := this
        _ ≤ 2 / ρ * 1 := by linarith
        _ ≤ 2 / ρ * dist x y ^ α := by gcongr

/-- The bump functions of Lemma 7.2, with continuity recorded. -/
theorem exists_bump (Mdl : ManifoldModel M) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (z : M) {ρ : ℝ}
    (hρ : 0 < ρ) (hρM : ρ ≤ Mdl.ρM) :
    ∃ φ ∈ Mdl.Smooth, (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ (∀ y ∈ Metric.ball z ρ, φ y = 1) ∧
      (∀ y ∉ Metric.ball z (2 * ρ), φ y = 0) ∧ Continuous φ ∧ HolderNormLE α φ (3 / ρ) := by
  obtain ⟨φ, hS, h01, h1, h0, hlip⟩ := Mdl.bump z ρ hρ hρM
  refine ⟨φ, hS, h01, h1, h0, ?_, holderNormLE_of_lip_unit hα hα1 hρ
    (hρM.trans Mdl.ρM_le_one) h01 hlip⟩
  exact (LipschitzWith.of_dist_le' (K := 2 / ρ) (fun x y => by
    rw [Real.dist_eq]; exact hlip x y)).continuous

/-! ### The function `m(r)` -/

/-- `m(r) = sup_z μ(B(z, r))`. -/
def smallBallSup (μ : Measure M) (r : ℝ) : ℝ := ⨆ z : M, (μ (Metric.ball z r)).toReal

theorem smallBallSup_bdd (μ : Measure M) [IsProbabilityMeasure μ] (r : ℝ) :
    BddAbove (Set.range fun z : M => (μ (Metric.ball z r)).toReal) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨z, rfl⟩
  show (μ _).toReal ≤ 1
  rw [← measureReal_def]; exact measureReal_le_one

theorem le_smallBallSup (μ : Measure M) [IsProbabilityMeasure μ] (z : M) (r : ℝ) :
    (μ (Metric.ball z r)).toReal ≤ smallBallSup μ r :=
  le_ciSup (smallBallSup_bdd μ r) z

theorem smallBallSup_nonneg (μ : Measure M) (r : ℝ) : 0 ≤ smallBallSup μ r :=
  Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg

theorem smallBallSup_le_one (μ : Measure M) [IsProbabilityMeasure μ] (r : ℝ) :
    smallBallSup μ r ≤ 1 :=
  Real.iSup_le (fun z => by show (μ _).toReal ≤ 1; rw [← measureReal_def]; exact measureReal_le_one)
    zero_le_one

theorem smallBallSup_mono (μ : Measure M) [IsProbabilityMeasure μ] {r r' : ℝ} (h : r ≤ r') :
    smallBallSup μ r ≤ smallBallSup μ r' :=
  Real.iSup_le (fun z => (le_smallBallSup μ z r').trans' (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Metric.ball_subset_ball h)))) (smallBallSup_nonneg μ r')

/-! ### Integrals of bump functions -/

theorem measureReal_le_integral_of_eq_one (μ : Measure M) {s : Set M} (hs : MeasurableSet s)
    {f : M → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f μ) (h1 : ∀ x ∈ s, 1 ≤ f x) :
    μ.real s ≤ ∫ x, f x ∂μ := by
  rw [← integral_indicator_one hs]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) hfi
    (Eventually.of_forall fun x => ?_)
  · by_cases hx : x ∈ s
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · by_cases hx : x ∈ s
    · simpa [Set.indicator_of_mem hx] using h1 x hx
    · simpa [Set.indicator_of_notMem hx] using hf0 x

theorem integral_le_measureReal_of_eq_zero (μ : Measure M) [IsFiniteMeasure μ] {s : Set M}
    (hs : MeasurableSet s) {f : M → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (h0 : ∀ x ∉ s, f x = 0) : ∫ x, f x ∂μ ≤ μ.real s := by
  rw [← integral_indicator_one hs]
  refine integral_mono_of_nonneg (Eventually.of_forall hf0)
    ((integrable_const (1 : ℝ)).indicator hs) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · simpa [Set.indicator_of_mem hx] using hf1 x
  · simp [Set.indicator_of_notMem hx, h0 x hx]

theorem dist_iterate_le (E : EMSystem M) (n : ℕ) (x y : M) :
    dist (E.T^[n] x) (E.T^[n] y) ≤ E.L ^ n * dist x y := by
  have hL : 0 ≤ E.L := by linarith [E.two_le_L]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    calc dist (E.T (E.T^[n] x)) (E.T (E.T^[n] y)) ≤ E.L * dist (E.T^[n] x) (E.T^[n] y) :=
          E.lip _ _
      _ ≤ E.L * (E.L ^ n * dist x y) := by gcongr
      _ = E.L ^ n * E.L * dist x y := by ring

/-- Step 1 of Lemma 7.3: `m(ρ L^{-n}) ≤ m(2ρ)² + 9 C₀ ρ^{-2} e^{-cn}`. -/
theorem ballsquare (E : EMSystem M) (Mdl : ManifoldModel M) {ρ : ℝ} (hρ : 0 < ρ)
    (hρM : ρ ≤ Mdl.ρM) {n : ℕ} (hn : 1 ≤ n) :
    smallBallSup E.μ (ρ * (E.L ^ n)⁻¹) ≤
      smallBallSup E.μ (2 * ρ) ^ 2 + 9 * |E.C₀| * (ρ ^ 2)⁻¹ * Real.exp (-E.c * n) := by
  have hL : 1 ≤ E.L := by linarith [E.two_le_L]
  have hLn : 0 < E.L ^ n := pow_pos (by linarith) n
  have hm := smallBallSup_nonneg E.μ (2 * ρ)
  refine Real.iSup_le (fun z => ?_) (by positivity)
  obtain ⟨φ₁, -, h01₁, h1₁, h0₁, hc₁, hH₁⟩ := exists_bump Mdl E.α_pos E.α_le_one z hρ hρM
  obtain ⟨φ₂, -, h01₂, h1₂, h0₂, hc₂, hH₂⟩ :=
    exists_bump Mdl E.α_pos E.α_le_one (E.T^[n] z) hρ hρM
  have hTn : Continuous (E.T^[n]) := E.T.continuous.iterate n
  have hint : Integrable (fun x => φ₁ x * φ₂ (E.T^[n] x)) E.μ :=
    (hc₁.mul (hc₂.comp hTn)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : (E.μ (Metric.ball z (ρ * (E.L ^ n)⁻¹))).toReal ≤
      ∫ x, φ₁ x * φ₂ (E.T^[n] x) ∂E.μ := by
    rw [← measureReal_def]
    refine measureReal_le_integral_of_eq_one E.μ measurableSet_ball
      (fun x => mul_nonneg (h01₁ x).1 (h01₂ _).1) hint (fun x hx => ?_)
    have hx' : dist x z < ρ * (E.L ^ n)⁻¹ := hx
    have hx1 : dist x z < ρ := lt_of_lt_of_le hx'
      (mul_le_of_le_one_right hρ.le (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))
    have hx2 : dist (E.T^[n] x) (E.T^[n] z) < ρ :=
      calc dist (E.T^[n] x) (E.T^[n] z) ≤ E.L ^ n * dist x z := dist_iterate_le E n x z
        _ < E.L ^ n * (ρ * (E.L ^ n)⁻¹) := mul_lt_mul_of_pos_left hx' hLn
        _ = ρ := by field_simp
    rw [h1₁ x hx1, h1₂ _ hx2]; norm_num
  have hem := E.em φ₁ φ₂ (3 / ρ) (3 / ρ) hH₁ hH₂ n hn
  have hi₁ : ∫ x, φ₁ x ∂E.μ ≤ smallBallSup E.μ (2 * ρ) :=
    (integral_le_measureReal_of_eq_zero E.μ measurableSet_ball (fun x => (h01₁ x).1)
      (fun x => (h01₁ x).2) h0₁).trans (le_smallBallSup E.μ z _)
  have hi₂ : ∫ x, φ₂ x ∂E.μ ≤ smallBallSup E.μ (2 * ρ) :=
    (integral_le_measureReal_of_eq_zero E.μ measurableSet_ball (fun x => (h01₂ x).1)
      (fun x => (h01₂ x).2) h0₂).trans (le_smallBallSup E.μ _ _)
  have hp : (∫ x, φ₁ x ∂E.μ) * (∫ x, φ₂ x ∂E.μ) ≤ smallBallSup E.μ (2 * ρ) ^ 2 := by
    rw [sq]
    exact mul_le_mul hi₁ hi₂ (integral_nonneg fun x => (h01₂ x).1) hm
  have hC : E.C₀ * Real.exp (-E.c * n) * (3 / ρ) * (3 / ρ) ≤
      9 * |E.C₀| * (ρ ^ 2)⁻¹ * Real.exp (-E.c * n) := by
    have hq : 0 ≤ Real.exp (-E.c * n) * (3 / ρ) * (3 / ρ) := by positivity
    calc E.C₀ * Real.exp (-E.c * n) * (3 / ρ) * (3 / ρ)
        = E.C₀ * (Real.exp (-E.c * n) * (3 / ρ) * (3 / ρ)) := by ring
      _ ≤ |E.C₀| * (Real.exp (-E.c * n) * (3 / ρ) * (3 / ρ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hq
      _ = 9 * |E.C₀| * (ρ ^ 2)⁻¹ * Real.exp (-E.c * n) := by field_simp; ring
  have := (abs_le.1 hem).2
  linarith

/-- Step 2 of Lemma 7.3: `m(r) → 0`, in a uniform form. -/
theorem exists_uniform_small_ball (μ : Measure M) [IsFiniteMeasure μ] (hatoms : ∀ x, μ {x} = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ > 0, ∀ z, μ (Metric.ball z δ) < ε := by
  have h1 : ∀ z, ∃ r > 0, μ (Metric.ball z r) < ε := by
    intro z
    have hanti : Antitone fun n : ℕ => Metric.ball z (1 / ((n : ℝ) + 1)) := by
      intro m n hmn
      apply Metric.ball_subset_ball
      gcongr
    have hT := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun n : ℕ => Metric.ball z (1 / ((n : ℝ) + 1)))
      (fun n => measurableSet_ball.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have hI : (⋂ n : ℕ, Metric.ball z (1 / ((n : ℝ) + 1))) = {z} := by
      ext y
      simp only [Set.mem_iInter, Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra hne
        have hd : 0 < dist y z := dist_pos.2 hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
        exact absurd (h n) (not_lt.2 hn.le)
      · rintro rfl n
        simp only [dist_self]
        positivity
    rw [hI, hatoms] at hT
    obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds hε)).exists
    exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩
  choose r hr hμ using h1
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (c := fun z => Metric.ball z (r z)) (fun z => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (hr x)⟩)
  refine ⟨δ, hδ, fun z => ?_⟩
  obtain ⟨w, hw⟩ := hcov z (Set.mem_univ _)
  exact (measure_mono hw).trans_lt (hμ w)

/-- **Lemma 7.2**. -/
theorem Lemma_7_2 (Mdl : ManifoldModel M) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (z : M) (ρ : ℝ)
    (hρ : 0 < ρ) (hρM : ρ ≤ Mdl.ρM) :
    ∃ φ ∈ Mdl.Smooth, (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ (∀ y ∈ Metric.ball z ρ, φ y = 1) ∧
      (∀ y ∉ Metric.ball z (2 * ρ), φ y = 0) ∧ HolderNormLE α φ (3 / ρ) := by
  obtain ⟨φ, hS, h01, h1, h0, -, hH⟩ := exists_bump Mdl hα hα1 z hρ hρM
  exact ⟨φ, hS, h01, h1, h0, hH⟩

/-! ### Step 3 of Lemma 7.3: the iteration -/

/-- The scales `ℓ_k` (playing the role of `log(1/ρ_k)`) of Step 3 of Lemma 7.3. -/
def ellSeq (ℓ₀ B c lL : ℝ) : ℕ → ℝ
  | 0 => ℓ₀
  | k + 1 => ellSeq ℓ₀ B c lL k +
      ((⌈(2 * ellSeq ℓ₀ B c lL k + B + 2 ^ (k + 1) * Real.log 2) / c⌉₊ + 1 : ℕ) : ℝ) * lL + 1

theorem ellSeq_succ (ℓ₀ B c lL : ℝ) (k : ℕ) : ellSeq ℓ₀ B c lL (k + 1) = ellSeq ℓ₀ B c lL k +
    ((⌈(2 * ellSeq ℓ₀ B c lL k + B + 2 ^ (k + 1) * Real.log 2) / c⌉₊ + 1 : ℕ) : ℝ) * lL + 1 :=
  rfl

theorem ellSeq_succ_ge {ℓ₀ B c lL : ℝ} (hlL : 0 ≤ lL) (k : ℕ) :
    ellSeq ℓ₀ B c lL k + 1 ≤ ellSeq ℓ₀ B c lL (k + 1) := by
  rw [ellSeq_succ]
  have : 0 ≤ ((⌈(2 * ellSeq ℓ₀ B c lL k + B + 2 ^ (k + 1) * Real.log 2) / c⌉₊ + 1 : ℕ) : ℝ) * lL :=
    mul_nonneg (Nat.cast_nonneg _) hlL
  linarith

theorem ellSeq_ge {ℓ₀ B c lL : ℝ} (hlL : 0 ≤ lL) (k : ℕ) : ℓ₀ + k ≤ ellSeq ℓ₀ B c lL k := by
  induction k with
  | zero => simp [ellSeq]
  | succ k ih => have := ellSeq_succ_ge (ℓ₀ := ℓ₀) (B := B) (c := c) hlL k; push_cast; linarith

theorem ellSeq_le {ℓ₀ B c lL : ℝ} (hℓ₀ : 1 ≤ ℓ₀) (hB : 0 ≤ B) (hc : 0 < c) (hlL : 0 ≤ lL)
    (k : ℕ) :
    ellSeq ℓ₀ B c lL k ≤ max ℓ₀ (2 * lL / c * Real.log 2 + (lL * (B / c + 2) + 1)) *
      (2 + 2 * lL / c) ^ k := by
  set a := 2 * lL / c with ha
  set E₀ := lL * (B / c + 2) + 1 with hE₀
  set A := max ℓ₀ (a * Real.log 2 + E₀) with hA
  have ha0 : 0 ≤ a := by positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hE0 : 0 ≤ E₀ := by positivity
  have hA0 : 0 ≤ A := le_trans (by linarith) (le_max_left _ _)
  induction k with
  | zero => simp [ellSeq, hA]
  | succ k ih =>
    set ℓk := ellSeq ℓ₀ B c lL k
    have hℓk : 1 ≤ ℓk := by
      have := ellSeq_ge (ℓ₀ := ℓ₀) (B := B) (c := c) hlL k; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    set D := 2 * ℓk + B + 2 ^ (k + 1) * Real.log 2 with hD
    have hD0 : 0 ≤ D := by positivity
    have hn : ((⌈D / c⌉₊ + 1 : ℕ) : ℝ) ≤ D / c + 2 := by
      push_cast
      have := Nat.ceil_lt_add_one (div_nonneg hD0 hc.le)
      linarith
    have heq : (D / c + 2) * lL = a * ℓk + a * 2 ^ k * Real.log 2 + (E₀ - 1) := by
      rw [ha, hE₀, hD, pow_succ]; field_simp; ring
    have hstep : ellSeq ℓ₀ B c lL (k + 1) ≤ (1 + a) * ℓk + a * 2 ^ k * Real.log 2 + E₀ := by
      rw [ellSeq_succ]
      have := mul_le_mul_of_nonneg_right hn hlL
      linarith
    have hΛ : 1 ≤ 2 + a := by linarith
    have hpow1 : 1 ≤ (2 + a) ^ k := one_le_pow₀ hΛ
    have hpow2 : (2 : ℝ) ^ k ≤ (2 + a) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
    have h1 : a * 2 ^ k * Real.log 2 ≤ a * Real.log 2 * (2 + a) ^ k := by
      have := mul_le_mul_of_nonneg_left hpow2 (mul_nonneg ha0 hlog2)
      linarith
    have h2 : E₀ ≤ E₀ * (2 + a) ^ k := le_mul_of_one_le_right hE0 hpow1
    have h3 : (a * Real.log 2 + E₀) * (2 + a) ^ k ≤ A * (2 + a) ^ k :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h4 : (1 + a) * ℓk ≤ (1 + a) * (A * (2 + a) ^ k) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    calc ellSeq ℓ₀ B c lL (k + 1) ≤ (1 + a) * ℓk + a * 2 ^ k * Real.log 2 + E₀ := hstep
      _ ≤ (1 + a) * (A * (2 + a) ^ k) + (a * Real.log 2 + E₀) * (2 + a) ^ k := by nlinarith
      _ ≤ (1 + a) * (A * (2 + a) ^ k) + A * (2 + a) ^ k := by linarith
      _ = A * (2 + a) ^ (k + 1) := by rw [pow_succ]; ring

/-- Step 1 of Lemma 7.3 in logarithmic scale. -/
theorem ballsquare_log (E : EMSystem M) (Mdl : ManifoldModel M) {ℓ : ℝ}
    (hℓ : Real.exp (-ℓ) ≤ Mdl.ρM) {n : ℕ} (hn : 1 ≤ n) :
    smallBallSup E.μ (Real.exp (-(ℓ + n * Real.log E.L + 1))) ≤
      smallBallSup E.μ (Real.exp (-ℓ)) ^ 2 + 4 * (9 * |E.C₀|) * Real.exp (2 * ℓ - E.c * n) := by
  have hL : 0 < E.L := by linarith [E.two_le_L]
  have he := Real.exp_pos (-ℓ)
  set ρ := Real.exp (-ℓ) / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρM : ρ ≤ Mdl.ρM := by linarith
  have h := ballsquare E Mdl hρ hρM hn
  have h2ρ : 2 * ρ = Real.exp (-ℓ) := by rw [hρdef]; ring
  rw [h2ρ] at h
  have hrad : Real.exp (-(ℓ + n * Real.log E.L + 1)) ≤ ρ * (E.L ^ n)⁻¹ := by
    have h1 : Real.exp (-(ℓ + n * Real.log E.L + 1)) =
        Real.exp (-ℓ) * (E.L ^ n)⁻¹ * (Real.exp 1)⁻¹ := by
      rw [show -(ℓ + n * Real.log E.L + 1) = -ℓ + -(n * Real.log E.L) + -1 by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg (↑n * Real.log E.L), Real.exp_neg 1, Real.exp_nat_mul,
        Real.exp_log hL]
    have h2 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.add_one_le_exp 1; norm_num at this ⊢; linarith
    rw [h1, hρdef]
    have : 0 ≤ Real.exp (-ℓ) * (E.L ^ n)⁻¹ := by positivity
    calc Real.exp (-ℓ) * (E.L ^ n)⁻¹ * (Real.exp 1)⁻¹ ≤ Real.exp (-ℓ) * (E.L ^ n)⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left h2 this
      _ = Real.exp (-ℓ) / 2 * (E.L ^ n)⁻¹ := by ring
  have hexp : (ρ ^ 2)⁻¹ * Real.exp (-E.c * n) = 4 * Real.exp (2 * ℓ - E.c * n) := by
    have : Real.exp (2 * ℓ - E.c * n) * Real.exp (-ℓ) ^ 2 = Real.exp (-E.c * n) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hρdef, ← this]; field_simp; norm_num
  calc smallBallSup E.μ (Real.exp (-(ℓ + n * Real.log E.L + 1)))
      ≤ smallBallSup E.μ (ρ * (E.L ^ n)⁻¹) := smallBallSup_mono E.μ hrad
    _ ≤ smallBallSup E.μ (Real.exp (-ℓ)) ^ 2 + 9 * |E.C₀| * (ρ ^ 2)⁻¹ * Real.exp (-E.c * n) := h
    _ = smallBallSup E.μ (Real.exp (-ℓ)) ^ 2 + 4 * (9 * |E.C₀|) * Real.exp (2 * ℓ - E.c * n) := by
      rw [mul_assoc (9 * |E.C₀|), hexp]; ring

/-- **Lemma 7.3**, with `m(r) = sup_z μ(B(z, r))`. -/
theorem Lemma_7_3 (E : EMSystem M) (Mdl : ManifoldModel M) (hatoms : ∀ x, E.μ {x} = 0) :
    ∃ C₂ c₂ κ : ℝ, 0 < c₂ ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ r : ℝ, 0 < r → r < 1 →
      ⨆ z : M, (E.μ (Metric.ball z r)).toReal ≤
        C₂ * Real.exp (-c₂ * Real.log (1 / r) ^ κ) := by
  classical
  have hc := E.c_pos
  have hL2 := E.two_le_L
  have hlogL : 0 < Real.log E.L := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := 9 * |E.C₀| with hK
  have hK0 : 0 ≤ K := by positivity
  set B : ℝ := Real.log (16 * K + 1) with hB
  have hB0 : 0 ≤ B := Real.log_nonneg (by linarith)
  -- Step 2: a scale at which `m ≤ 1/4`
  obtain ⟨δ, hδ, hδμ⟩ := exists_uniform_small_ball E.μ hatoms
    (ε := ENNReal.ofReal (1 / 4)) (by norm_num)
  set ρ' := min δ Mdl.ρM with hρ'def
  have hρ' : 0 < ρ' := lt_min hδ Mdl.ρM_pos
  set ℓ₀ := max 1 (Real.log (1 / ρ')) with hℓ₀def
  have hℓ₀1 : 1 ≤ ℓ₀ := le_max_left _ _
  have hexpℓ₀ : Real.exp (-ℓ₀) ≤ ρ' := by
    calc Real.exp (-ℓ₀) ≤ Real.exp (-Real.log (1 / ρ')) :=
          Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
      _ = ρ' := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hρ']
  set ℓ := ellSeq ℓ₀ B E.c (Real.log E.L) with hℓdef
  have hge : ∀ k : ℕ, ℓ₀ + k ≤ ℓ k := fun k => ellSeq_ge hlogL.le k
  have hexpk : ∀ k, Real.exp (-ℓ k) ≤ ρ' := fun k =>
    (Real.exp_le_exp.2 (by linarith [hge k, (Nat.cast_nonneg k : (0:ℝ) ≤ k)])).trans hexpℓ₀
  have hexpM : ∀ k, Real.exp (-ℓ k) ≤ Mdl.ρM := fun k => (hexpk k).trans (min_le_right _ _)
  -- Claim: `m(e^{-ℓ_k}) ≤ 2^{-2^k} / 2`
  have hclaim : ∀ k : ℕ, smallBallSup E.μ (Real.exp (-ℓ k)) ≤
      Real.exp (-(2 ^ k * Real.log 2)) / 2 := by
    intro k
    induction k with
    | zero =>
      have h4 : smallBallSup E.μ (Real.exp (-ℓ 0)) ≤ 1 / 4 := by
        refine Real.iSup_le (fun z => ?_) (by norm_num)
        have h1 : E.μ (Metric.ball z (Real.exp (-ℓ 0))) ≤ ENNReal.ofReal (1 / 4) :=
          (measure_mono (Metric.ball_subset_ball ((hexpk 0).trans (min_le_left _ _)))).trans
            (hδμ z).le
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h1
      have : Real.exp (-(2 ^ 0 * Real.log 2)) / 2 = 1 / 4 := by
        rw [pow_zero, one_mul, Real.exp_neg, Real.exp_log two_pos]; norm_num
      rw [this]; exact h4
    | succ k ih =>
      set D := 2 * ℓ k + B + 2 ^ (k + 1) * Real.log 2 with hD
      set n : ℕ := ⌈D / E.c⌉₊ + 1 with hn
      have hn1 : 1 ≤ n := Nat.le_add_left 1 _
      have hsucc : ℓ (k + 1) = ℓ k + (n : ℝ) * Real.log E.L + 1 := ellSeq_succ _ _ _ _ k
      have h := ballsquare_log E Mdl (hexpM k) hn1
      rw [← hsucc] at h
      have hcn : D ≤ E.c * n := by
        have h1 := Nat.le_ceil (D / E.c)
        rw [div_le_iff₀ hc] at h1
        have : (n : ℝ) = ⌈D / E.c⌉₊ + 1 := by rw [hn]; push_cast; ring
        rw [this]; nlinarith
      set X := Real.exp (-(2 ^ (k + 1) * Real.log 2)) with hX
      have hX0 : 0 < X := Real.exp_pos _
      have hsmall : 4 * K * Real.exp (2 * ℓ k - E.c * n) ≤ X / 4 := by
        have h1 : Real.exp (2 * ℓ k - E.c * n) ≤ Real.exp (-(B + 2 ^ (k + 1) * Real.log 2)) :=
          Real.exp_le_exp.2 (by linarith)
        rw [neg_add, Real.exp_add, Real.exp_neg B, hB, Real.exp_log (by positivity)] at h1
        have h16 : 0 < 16 * K + 1 := by positivity
        calc 4 * K * Real.exp (2 * ℓ k - E.c * n) ≤ 4 * K * ((16 * K + 1)⁻¹ * X) := by gcongr
          _ = (4 * K / (16 * K + 1)) * X := by ring
          _ ≤ (1 / 4) * X :=
            mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ h16]; linarith) hX0.le
          _ = X / 4 := by ring
      have hsq : smallBallSup E.μ (Real.exp (-ℓ k)) ^ 2 ≤ X / 4 := by
        have h0 := smallBallSup_nonneg E.μ (Real.exp (-ℓ k))
        calc smallBallSup E.μ (Real.exp (-ℓ k)) ^ 2
            ≤ (Real.exp (-(2 ^ k * Real.log 2)) / 2) ^ 2 := pow_le_pow_left₀ h0 ih 2
          _ = X / 4 := by
            rw [div_pow, sq (Real.exp _), ← Real.exp_add, hX]
            have : -(2 ^ k * Real.log 2) + -(2 ^ k * Real.log 2) = -(2 ^ (k + 1) * Real.log 2) := by
              rw [pow_succ]; ring
            rw [this]; norm_num
      have : 4 * (9 * |E.C₀|) * Real.exp (2 * ℓ k - E.c * n) ≤ X / 4 := by rw [← hK]; exact hsmall
      calc smallBallSup E.μ (Real.exp (-ℓ (k + 1))) ≤ X / 4 + X / 4 := by linarith
        _ = X / 2 := by ring
  -- constants
  set a := 2 * Real.log E.L / E.c with ha
  set Λ := 2 + a with hΛdef
  set A := max ℓ₀ (a * Real.log 2 + (Real.log E.L * (B / E.c + 2) + 1)) with hAdef
  have ha0 : 0 ≤ a := by positivity
  have hΛ2 : 2 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hA1 : 1 ≤ A := hℓ₀1.trans (le_max_left _ _)
  have hA0 : 0 < A := by linarith
  have hupper : ∀ k, ℓ k ≤ A * Λ ^ k := fun k => ellSeq_le hℓ₀1 hB0 hc hlogL.le k
  have hlogΛ : Real.log 2 ≤ Real.log Λ := Real.log_le_log two_pos hΛ2
  have hlogΛ0 : 0 < Real.log Λ := hlog2.trans_le hlogΛ
  set κ := Real.log 2 / Real.log Λ with hκ
  have hκ0 : 0 < κ := div_pos hlog2 hlogΛ0
  have hκ1 : κ ≤ 1 := (div_le_one hlogΛ0).2 hlogΛ
  have hΛκ : Λ ^ κ = 2 := by
    rw [Real.rpow_def_of_pos hΛ0, hκ, mul_div_cancel₀ _ hlogΛ0.ne', Real.exp_log two_pos]
  set c₂ := Real.log 2 / (2 * A ^ κ) with hc₂
  have hAκ : 0 < A ^ κ := Real.rpow_pos_of_pos hA0 κ
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨Real.exp (c₂ * ℓ₀ ^ κ), c₂, κ, hc₂0, hκ0, hκ1, fun r hr0 hr1 => ?_⟩
  change smallBallSup E.μ r ≤ _
  set ℓr := Real.log (1 / r) with hℓr
  have hℓr0 : 0 < ℓr := Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)
  have hrℓ : r = Real.exp (-ℓr) := by
    rw [hℓr, one_div, Real.log_inv, neg_neg, Real.exp_log hr0]
  rcases le_or_gt ℓr ℓ₀ with hcase | hcase
  · have h1 : ℓr ^ κ ≤ ℓ₀ ^ κ := Real.rpow_le_rpow hℓr0.le hcase hκ0.le
    calc smallBallSup E.μ r ≤ 1 := smallBallSup_le_one E.μ r
      _ = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (c₂ * ℓ₀ ^ κ + -c₂ * ℓr ^ κ) := by
          apply Real.exp_le_exp.2; nlinarith
      _ = Real.exp (c₂ * ℓ₀ ^ κ) * Real.exp (-c₂ * ℓr ^ κ) := Real.exp_add _ _
  · have hex : ∃ k : ℕ, ℓr < ℓ (k + 1) := by
      refine ⟨⌈ℓr⌉₊, ?_⟩
      have := hge (⌈ℓr⌉₊ + 1)
      have := Nat.le_ceil ℓr
      push_cast at *
      linarith
    set k := Nat.find hex with hkdef
    have hk1 : ℓr < ℓ (k + 1) := Nat.find_spec hex
    have hk0 : ℓ k ≤ ℓr := by
      rcases Nat.eq_zero_or_eq_succ_pred k with h0 | hs
      · rw [h0]; exact hcase.le
      · have := Nat.find_min hex (m := k - 1) (by omega)
        rw [hs]; have := not_lt.1 this; convert this using 2
    have hmr : smallBallSup E.μ r ≤ Real.exp (-(2 ^ k * Real.log 2)) := by
      rw [hrℓ]
      calc smallBallSup E.μ (Real.exp (-ℓr)) ≤ smallBallSup E.μ (Real.exp (-ℓ k)) :=
            smallBallSup_mono E.μ (Real.exp_le_exp.2 (neg_le_neg hk0))
        _ ≤ Real.exp (-(2 ^ k * Real.log 2)) / 2 := hclaim k
        _ ≤ Real.exp (-(2 ^ k * Real.log 2)) := by linarith [Real.exp_pos (-(2 ^ k * Real.log 2))]
    have hrpow : ℓr ^ κ ≤ A ^ κ * 2 ^ (k + 1) := by
      calc ℓr ^ κ ≤ (A * Λ ^ (k + 1)) ^ κ :=
            Real.rpow_le_rpow hℓr0.le (hk1.le.trans (hupper _)) hκ0.le
        _ = A ^ κ * (Λ ^ (k + 1)) ^ κ := Real.mul_rpow hA0.le (by positivity)
        _ = A ^ κ * 2 ^ (k + 1) := by
          rw [← Real.rpow_natCast_mul hΛ0.le, mul_comm (((k + 1 : ℕ)) : ℝ) κ,
            Real.rpow_mul_natCast hΛ0.le, hΛκ]
    have hc2r : c₂ * ℓr ^ κ ≤ 2 ^ k * Real.log 2 := by
      calc c₂ * ℓr ^ κ ≤ c₂ * (A ^ κ * 2 ^ (k + 1)) := mul_le_mul_of_nonneg_left hrpow hc₂0.le
        _ = 2 ^ k * Real.log 2 := by rw [hc₂, pow_succ]; field_simp
    have hC : 1 ≤ Real.exp (c₂ * ℓ₀ ^ κ) := Real.one_le_exp (by positivity)
    calc smallBallSup E.μ r ≤ Real.exp (-(2 ^ k * Real.log 2)) := hmr
      _ ≤ Real.exp (-c₂ * ℓr ^ κ) := Real.exp_le_exp.2 (by linarith)
      _ ≤ Real.exp (c₂ * ℓ₀ ^ κ) * Real.exp (-c₂ * ℓr ^ κ) :=
          le_mul_of_one_le_left (Real.exp_pos _).le hC

/-! ### Proposition 7.4 -/

/-- A finite cover by balls of radius `r/2` with at most `C_M r^{-d_M}` centres (the centres of a
maximal `r/2`-separated set). -/
theorem exists_cover_finset (Mdl : ManifoldModel M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ F : Finset M, (F.card : ℝ) ≤ Mdl.CM * r ^ (-(Mdl.dim : ℝ)) ∧
      ∀ x, ∃ y ∈ F, dist x y < r / 2 := by
  classical
  let P : ℕ → Prop := fun n => ∃ F : Finset M,
    (F : Set M).Pairwise (fun x y => r / 2 ≤ dist x y) ∧ F.card = n
  let N := ⌊Mdl.CM * r ^ (-(Mdl.dim : ℝ))⌋₊
  have hbound : ∀ n, P n → n ≤ N := by
    rintro n ⟨F, hF, rfl⟩
    exact Nat.le_floor (Mdl.packing r hr hr1 F hF)
  have hP0 : P 0 := ⟨∅, by simp, rfl⟩
  obtain ⟨F, hF, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
  refine ⟨F, Mdl.packing r hr hr1 F hF, fun x => ?_⟩
  by_contra hx
  simp only [not_exists, not_and, not_lt] at hx
  have hxF : x ∉ F := fun h => by
    have := hx x h; rw [dist_self] at this; linarith
  have hP : P (F.card + 1) := by
    refine ⟨insert x F, ?_, Finset.card_insert_of_notMem hxF⟩
    rw [Finset.coe_insert]
    refine hF.insert fun b hb _ => ⟨hx b hb, ?_⟩
    rw [dist_comm]; exact hx b hb
  have := Nat.le_findGreatest (hbound _ hP) hP
  omega

/-- Borel–Cantelli argument for Proposition 7.4: there is a point `x` with
`μ(B(x, r_j)) ≥ r_j^{d_M+1}` for all large `j`, where `r_j = 2^{-j}`. -/
theorem exists_point_ball_lower (μ : Measure M) [IsProbabilityMeasure μ] (Mdl : ManifoldModel M) :
    ∃ x : M, ∀ᶠ j : ℕ in atTop,
      ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ (Mdl.dim + 1)) ≤ μ (Metric.ball x ((1 / 2 : ℝ) ^ j)) := by
  set d := Mdl.dim
  set s : ℕ → Set M := fun j =>
    {x | μ (Metric.ball x ((1 / 2 : ℝ) ^ j)) < ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ (d + 1))}
  have hCM : 0 ≤ Mdl.CM := by
    have := Mdl.packing 1 one_pos le_rfl ∅ (by simp)
    simpa using this
  have hs : ∀ j, μ (s j) ≤ ENNReal.ofReal (Mdl.CM * (1 / 2 : ℝ) ^ j) := by
    intro j
    set r := (1 / 2 : ℝ) ^ j with hrdef
    have hr : 0 < r := by positivity
    have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨F, hFcard, hFcov⟩ := exists_cover_finset Mdl hr hr1
    have hsub : s j ⊆ ⋃ y ∈ F, (Metric.ball y (r / 2) ∩ s j) := by
      intro x hx
      obtain ⟨y, hyF, hy⟩ := hFcov x
      exact Set.mem_biUnion hyF ⟨hy, hx⟩
    have hle : ∀ y ∈ F, μ (Metric.ball y (r / 2) ∩ s j) ≤ ENNReal.ofReal (r ^ (d + 1)) := by
      intro y _
      rcases (Metric.ball y (r / 2) ∩ s j).eq_empty_or_nonempty with h | ⟨x, hxb, hxs⟩
      · rw [h, measure_empty]; exact bot_le
      · have hsub2 : Metric.ball y (r / 2) ⊆ Metric.ball x r := by
          intro w hw
          have hw' : dist w y < r / 2 := hw
          have hxb' : dist x y < r / 2 := hxb
          show dist w x < r
          calc dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
            _ < r / 2 + r / 2 := by rw [dist_comm y x]; exact add_lt_add hw' hxb'
            _ = r := by ring
        exact (measure_mono (Set.inter_subset_left.trans hsub2)).trans (le_of_lt hxs)
    calc μ (s j) ≤ μ (⋃ y ∈ F, (Metric.ball y (r / 2) ∩ s j)) := measure_mono hsub
      _ ≤ ∑ y ∈ F, μ (Metric.ball y (r / 2) ∩ s j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ y ∈ F, ENNReal.ofReal (r ^ (d + 1)) := Finset.sum_le_sum hle
      _ = ENNReal.ofReal (F.card * r ^ (d + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Mdl.CM * r) := by
          apply ENNReal.ofReal_le_ofReal
          calc (F.card : ℝ) * r ^ (d + 1) ≤ Mdl.CM * r ^ (-(d : ℝ)) * r ^ (d + 1) := by
                gcongr
            _ = Mdl.CM * r := by
                rw [Real.rpow_neg hr.le, Real.rpow_natCast, pow_succ]; field_simp
  have hsum : ∑' j, μ (s j) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hCM (by positivity))
      (summable_geometric_two.mul_left _)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨x, hx⟩ := (ae_eventually_notMem hsum).exists
  exact ⟨x, hx.mono fun j hj => not_lt.1 hj⟩

/-- Ratio estimate used in the proof of Proposition 7.4. -/
theorem frequently_ratio {p : ℕ → ℝ} (d : ℕ) (hp1 : ∀ j, p j ≤ 1) {j₀ : ℕ}
    (hp : ∀ j ≥ j₀, ((1 / 2 : ℝ) ^ j) ^ (d + 1) ≤ p j) :
    ∃ᶠ j in atTop, (1 / 2 : ℝ) ^ (d + 2) * p j ≤ p (j + 1) := by
  rw [Filter.frequently_atTop]
  intro J
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  set j₁ := max J j₀
  set q := (1 / 2 : ℝ) ^ (d + 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hdec : ∀ t : ℕ, p (j₁ + t) ≤ q ^ t := by
    intro t
    induction t with
    | zero => simpa using hp1 j₁
    | succ t ih =>
      have := h (j₁ + t) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
      rw [← add_assoc, pow_succ]
      calc p (j₁ + t + 1) ≤ q * p (j₁ + t) := this.le
        _ ≤ q * q ^ t := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ t * q := mul_comm _ _
  set t := j₁ * (d + 1) + 1 with ht
  have h1 := hp (j₁ + t) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
  have h3 : ((1 / 2 : ℝ) ^ (j₁ + t)) ^ (d + 1) ≤ q ^ t := h1.trans (hdec t)
  rw [hq, ← pow_mul, ← pow_mul, pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)] at h3
  rw [ht] at h3
  nlinarith

theorem tendsto_mul_exp_neg_rpow {c₂ κ : ℝ} (hc : 0 < c₂) (hκ : 0 < κ) :
    Tendsto (fun x : ℝ => x * Real.exp (-c₂ * x ^ κ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero κ⁻¹ c₂ hc).comp (tendsto_rpow_atTop hκ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp only [Function.comp_apply]
  rw [Real.rpow_rpow_inv hx hκ.ne']

theorem integral_comp_iterate (E : EMSystem M) {φ : M → ℝ} (hφ : Continuous φ) (i : ℕ) :
    ∫ x, φ (E.T^[i] x) ∂E.μ = ∫ x, φ x ∂E.μ := by
  have h := integral_map (μ := E.μ) (E.inv.iterate i).measurable.aemeasurable
    (f := φ) hφ.aestronglyMeasurable
  rw [(E.inv.iterate i).map_eq] at h
  exact h.symm

theorem integrable_of_continuous (μ : Measure M) [IsFiniteMeasure μ] {f : M → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- `μ(f₀ · f₀ ∘ T^i) = μ(φ · φ ∘ T^i) - μ(φ)²` for `f₀ = φ - μ(φ)`. -/
theorem integral_centred_mul (E : EMSystem M) {φ : M → ℝ} (hφ : Continuous φ) (i : ℕ) :
    ∫ x, (φ x - ∫ y, φ y ∂E.μ) * (φ (E.T^[i] x) - ∫ y, φ y ∂E.μ) ∂E.μ =
      ∫ x, φ x * φ (E.T^[i] x) ∂E.μ - (∫ y, φ y ∂E.μ) ^ 2 := by
  set s := ∫ y, φ y ∂E.μ with hs
  have hTi : Continuous (E.T^[i]) := E.T.continuous.iterate i
  have h1 : Integrable (fun x => φ x * φ (E.T^[i] x)) E.μ :=
    integrable_of_continuous E.μ (hφ.mul (hφ.comp hTi))
  have h2 : Integrable (fun x => φ (E.T^[i] x)) E.μ := integrable_of_continuous E.μ (hφ.comp hTi)
  have h3 : Integrable φ E.μ := integrable_of_continuous E.μ hφ
  have e : ∀ x, (φ x - s) * (φ (E.T^[i] x) - s) =
      φ x * φ (E.T^[i] x) - s * φ (E.T^[i] x) - s * φ x + s * s := fun x => by ring
  have h2' : Integrable (fun x => s * φ (E.T^[i] x)) E.μ := h2.const_mul s
  have h3' : Integrable (fun x => s * φ x) E.μ := h3.const_mul s
  have h5 : Integrable (fun x => φ x * φ (E.T^[i] x) - s * φ (E.T^[i] x)) E.μ := h1.sub h2'
  have h4 : Integrable (fun x => φ x * φ (E.T^[i] x) - s * φ (E.T^[i] x) - s * φ x) E.μ :=
    h5.sub h3'
  simp_rw [e]
  rw [integral_add h4 (integrable_const _), integral_sub h5 h3', integral_sub h1 h2',
    integral_const_mul, integral_const_mul, integral_comp_iterate E hφ i, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The lower bound for the Green–Kubo variance of Step 2 of Proposition 7.4. -/
theorem greenKubo_lower (E : EMSystem M) {φ : M → ℝ} (hφ : Continuous φ)
    (h01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) {A : ℝ} (hH : HolderNormLE E.α φ A) (N : ℕ) :
    ∫ x, φ x * φ x ∂E.μ - (∫ x, φ x ∂E.μ) ^ 2 - 2 * N * (∫ x, φ x ∂E.μ) ^ 2 -
      2 * (|E.C₀| * A * A * Real.exp (-E.c) ^ (N + 1) / (1 - Real.exp (-E.c))) ≤
      greenKubo E.T E.μ (φ - fun _ => ∫ y, φ y ∂E.μ) := by
  set s := ∫ y, φ y ∂E.μ with hs
  set corr : ℕ → ℝ := fun i => ∫ x, (φ x - s) * (φ (E.T^[i + 1] x) - s) ∂E.μ with hcorr
  have hgk : greenKubo E.T E.μ (φ - fun _ => s) =
      (∫ x, φ x * φ x ∂E.μ - s ^ 2) + 2 * ∑' i, corr i := by
    unfold greenKubo
    simp only [Pi.sub_apply]
    have := integral_centred_mul E hφ 0
    simp only [Function.iterate_zero, id] at this
    rw [this]
  have hcorr_eq : ∀ i, corr i = ∫ x, φ x * φ (E.T^[i + 1] x) ∂E.μ - s ^ 2 := fun i =>
    integral_centred_mul E hφ (i + 1)
  set ec := Real.exp (-E.c) with hecdef
  have hec0 : 0 < ec := Real.exp_pos _
  have hec1 : ec < 1 := by
    rw [hecdef, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [E.c_pos])
  have hA0 : 0 ≤ A := by
    obtain ⟨a, h, ha, hh, hah, -, -⟩ := hH; linarith
  set K := |E.C₀| * A * A with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (abs_nonneg _) hA0) hA0
  have hbound : ∀ i, |corr i| ≤ K * ec * ec ^ i := by
    intro i
    rw [hcorr_eq]
    have hem := E.em φ φ A A hH hH (i + 1) (by omega)
    have hexp : Real.exp (-E.c * ((i + 1 : ℕ) : ℝ)) = ec * ec ^ i := by
      rw [hecdef, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [sq]
    have hq : 0 ≤ Real.exp (-E.c * ((i + 1 : ℕ) : ℝ)) * A * A := by positivity
    calc |∫ x, φ x * φ (E.T^[i + 1] x) ∂E.μ - s * s|
        ≤ E.C₀ * Real.exp (-E.c * ((i + 1 : ℕ) : ℝ)) * A * A := hem
      _ = E.C₀ * (Real.exp (-E.c * ((i + 1 : ℕ) : ℝ)) * A * A) := by ring
      _ ≤ |E.C₀| * (Real.exp (-E.c * ((i + 1 : ℕ) : ℝ)) * A * A) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hq
      _ = K * ec * ec ^ i := by rw [hexp, hK]; ring
  have hlow : ∀ i, -s ^ 2 ≤ corr i := by
    intro i
    rw [hcorr_eq]
    have : 0 ≤ ∫ x, φ x * φ (E.T^[i + 1] x) ∂E.μ :=
      integral_nonneg fun x => mul_nonneg (h01 x).1 (h01 _).1
    linarith
  have hsum_g : Summable (fun i : ℕ => K * ec * ec ^ i) :=
    (summable_geometric_of_lt_one hec0.le hec1).mul_left _
  have hsum : Summable corr :=
    Summable.of_norm_bounded hsum_g (fun i => by rw [Real.norm_eq_abs]; exact hbound i)
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hfin : -(N * s ^ 2) ≤ ∑ i ∈ Finset.range N, corr i := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range N) => hlow i)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have htail : -(K * ec ^ (N + 1) / (1 - ec)) ≤ ∑' i, corr (i + N) := by
    have hs1 : Summable (fun i => corr (i + N)) := (summable_nat_add_iff N).2 hsum
    have hs2 : Summable (fun i : ℕ => -(K * ec * ec ^ (i + N))) :=
      ((summable_nat_add_iff N).2 hsum_g).neg
    have hle : (fun i : ℕ => -(K * ec * ec ^ (i + N))) ≤ fun i => corr (i + N) := fun i => by
      have := hbound (i + N)
      rw [abs_le] at this
      linarith [this.1]
    have h := hs2.tsum_mono hs1 hle
    have heq : ∑' i : ℕ, -(K * ec * ec ^ (i + N)) = -(K * ec ^ (N + 1) / (1 - ec)) := by
      rw [tsum_neg]
      congr 1
      have : (fun i : ℕ => K * ec * ec ^ (i + N)) = fun i => (K * ec ^ (N + 1)) * ec ^ i := by
        funext i; rw [pow_add, pow_succ]; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one hec0.le hec1, div_eq_mul_inv]
    linarith
  rw [hgk, ← hsplit]
  nlinarith

/-- **Proposition 7.4**. -/
theorem Proposition_7_4 (E : EMSystem M) (Mdl : ManifoldModel M) (hatoms : ∀ x, E.μ {x} = 0) :
    ∃ f₀ ∈ Mdl.Smooth, ∫ x, f₀ x ∂E.μ = 0 ∧ 0 < greenKubo E.T E.μ f₀ := by
  classical
  set d := Mdl.dim with hd
  have hc := E.c_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C₂, c₂, κ, hc₂, hκ, -, hm⟩ := Lemma_7_3 E Mdl hatoms
  -- Step 1
  obtain ⟨x, hx⟩ := exists_point_ball_lower E.μ Mdl
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hx
  set p : ℕ → ℝ := fun j => (E.μ (Metric.ball x ((1 / 2 : ℝ) ^ j))).toReal with hpdef
  have hp1 : ∀ j, p j ≤ 1 := fun j => by
    rw [hpdef]; dsimp only; rw [← measureReal_def]; exact measureReal_le_one
  have hplow : ∀ j ≥ j₀, ((1 / 2 : ℝ) ^ j) ^ (d + 1) ≤ p j := fun j hj =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hj₀ j hj)
  -- Step 2
  have hfreq := frequently_ratio d hp1 hplow
  -- constants of Step 3
  set q : ℝ := (1 / 2) ^ (d + 2) with hq
  have hq0 : 0 < q := by positivity
  set ec := Real.exp (-E.c) with hecdef
  have hec1 : ec < 1 := by
    rw [hecdef, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  set C₃ := 72 * |E.C₀| / (1 - ec) with hC₃
  have hC₃0 : 0 ≤ C₃ := div_nonneg (by positivity) (by linarith)
  set K₁ := 3 + 2 * ((d : ℝ) + 4) * Real.log 2 / E.c with hK₁
  set N : ℕ → ℕ := fun j => ⌈((d : ℝ) + 4) * j * Real.log 2 / E.c⌉₊ with hN
  set w : ℕ → ℝ := fun j =>
    K₁ * |C₂| * ((j : ℝ) * Real.exp (-c₂ * ((j : ℝ) * Real.log 2) ^ κ)) + C₃ * (1 / 2 : ℝ) ^ j
    with hw
  have hwt : Tendsto w atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => (j : ℝ) * Real.exp (-c₂ * ((j : ℝ) * Real.log 2) ^ κ))
        atTop (𝓝 0) := by
      have := ((tendsto_mul_exp_neg_rpow hc₂ hκ).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2)).div_const (Real.log 2)
      rw [zero_div] at this
      refine this.congr fun j => ?_
      simp only [Function.comp_apply]
      field_simp
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    convert (h1.const_mul (K₁ * |C₂|)).add (h2.const_mul C₃) using 2
    ring
  have hρt : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j / 2) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).div_const 2
    simpa using this
  have hev : ∀ᶠ j in atTop, j₀ ≤ j ∧ 1 ≤ j ∧ (1 / 2 : ℝ) ^ j / 2 < Mdl.ρM ∧ w j < q :=
    (eventually_ge_atTop j₀).and ((eventually_ge_atTop 1).and
      ((hρt.eventually (gt_mem_nhds Mdl.ρM_pos)).and (hwt.eventually (gt_mem_nhds hq0))))
  obtain ⟨j, hJ, hj₀', hj1, hjρ, hjw⟩ := (hfreq.and_eventually hev).exists
  -- Step 3
  set r : ℝ := (1 / 2 : ℝ) ^ j with hrdef
  have hr : 0 < r := by positivity
  have hr1 : r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨φ, hφS, h01, h1, h0, hφc, hH⟩ :=
    exists_bump Mdl E.α_pos E.α_le_one x (ρ := r / 2) (by positivity) hjρ.le
  rw [show 2 * (r / 2) = r by ring] at h0
  set s := ∫ y, φ y ∂E.μ with hs
  refine ⟨φ - fun _ => s, Mdl.smooth_sub _ _ hφS (Mdl.smooth_const s), ?_, ?_⟩
  · simp only [Pi.sub_apply]
    rw [integral_sub (integrable_of_continuous E.μ hφc) (integrable_const _), integral_const]
    simp [hs]
  have hGK := greenKubo_lower E hφc h01 hH (N j)
  -- bounds on `∫ φ²`, `∫ φ`
  have hpj : p j = E.μ.real (Metric.ball x r) := by rw [hpdef, measureReal_def]
  have hpj1 : p (j + 1) = E.μ.real (Metric.ball x (r / 2)) := by
    rw [hpdef, measureReal_def]; dsimp only; rw [pow_succ, hrdef]; ring_nf
  have hφφ : q * p j ≤ ∫ y, φ y * φ y ∂E.μ := by
    refine hJ.trans ?_
    rw [hpj1]
    refine measureReal_le_integral_of_eq_one E.μ measurableSet_ball
      (fun y => mul_nonneg (h01 y).1 (h01 y).1) (integrable_of_continuous E.μ (hφc.mul hφc))
      (fun y hy => by rw [h1 y hy]; norm_num)
  have hs0 : 0 ≤ s := integral_nonneg fun y => (h01 y).1
  have hsp : s ≤ p j := by
    rw [hpj]
    exact integral_le_measureReal_of_eq_zero E.μ measurableSet_ball (fun y => (h01 y).1)
      (fun y => (h01 y).2) h0
  -- lower bound `p_j ≥ r^{d+1}` and upper bound from Lemma 7.3
  have hplo : r ^ (d + 1) ≤ p j := hplow j hj₀'
  have hppos : 0 < p j := lt_of_lt_of_le (by positivity) hplo
  have hlogr : Real.log (1 / r) = j * Real.log 2 := by
    rw [hrdef, one_div_pow, one_div_one_div, Real.log_pow]
  have hpup : p j ≤ |C₂| * Real.exp (-c₂ * ((j : ℝ) * Real.log 2) ^ κ) := by
    have := (le_smallBallSup E.μ x r).trans (hm r hr hr1)
    rw [hlogr] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  -- the choice of `N`
  have hN0 : ((d : ℝ) + 4) * j * Real.log 2 ≤ E.c * N j := by
    have := Nat.le_ceil (((d : ℝ) + 4) * j * Real.log 2 / E.c)
    rw [div_le_iff₀ hc] at this
    linarith
  have hN1 : (N j : ℝ) ≤ ((d : ℝ) + 4) * j * Real.log 2 / E.c + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hexpN : ec ^ (N j + 1) ≤ r ^ (d + 4) := by
    have e1 : r ^ (d + 4) = Real.exp (-(((d : ℝ) + 4) * j * Real.log 2)) := by
      rw [hrdef, show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log two_pos]; norm_num, ← pow_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have e2 : ec ^ (N j + 1) = Real.exp (-(E.c * ((N j : ℝ) + 1))) := by
      rw [hecdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, e2]
    exact Real.exp_le_exp.2 (by linarith)
  -- the tail term
  have htail : 2 * (|E.C₀| * (3 / (r / 2)) * (3 / (r / 2)) * ec ^ (N j + 1) / (1 - ec)) ≤
      C₃ * r * p j := by
    have h1ec : 0 < 1 - ec := by linarith
    have e : 2 * (|E.C₀| * (3 / (r / 2)) * (3 / (r / 2)) * ec ^ (N j + 1) / (1 - ec)) =
        C₃ * (ec ^ (N j + 1) / r ^ 2) := by
      rw [hC₃]; field_simp; ring
    rw [e, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC₃0
    rw [div_le_iff₀ (by positivity)]
    calc ec ^ (N j + 1) ≤ r ^ (d + 4) := hexpN
      _ = r * r ^ (d + 1) * r ^ 2 := by ring
      _ ≤ r * p j * r ^ 2 := by gcongr
  -- the middle terms
  have hmid : (2 * (N j : ℝ) + 1) * p j ≤ K₁ * |C₂| * ((j : ℝ) *
      Real.exp (-c₂ * ((j : ℝ) * Real.log 2) ^ κ)) := by
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hNK : 2 * (N j : ℝ) + 1 ≤ K₁ * j := by
      rw [hK₁]
      have : 2 * (((d : ℝ) + 4) * j * Real.log 2 / E.c) = 2 * ((d : ℝ) + 4) * Real.log 2 / E.c * j := by
        ring
      have h0 : 0 ≤ 2 * ((d : ℝ) + 4) * Real.log 2 / E.c := by positivity
      linarith
    calc (2 * (N j : ℝ) + 1) * p j ≤ (2 * (N j : ℝ) + 1) *
          (|C₂| * Real.exp (-c₂ * ((j : ℝ) * Real.log 2) ^ κ)) :=
          mul_le_mul_of_nonneg_left hpup (by positivity)
      _ ≤ K₁ * j * (|C₂| * Real.exp (-c₂ * ((j : ℝ) * Real.log 2) ^ κ)) :=
          mul_le_mul_of_nonneg_right hNK (by positivity)
      _ = _ := by ring
  have hs2 : s ^ 2 ≤ p j ^ 2 := pow_le_pow_left₀ hs0 hsp 2
  have hbr : 0 < q - (2 * (N j : ℝ) + 1) * p j - C₃ * r := by
    have : w j = K₁ * |C₂| * ((j : ℝ) * Real.exp (-c₂ * ((j : ℝ) * Real.log 2) ^ κ)) +
      C₃ * r := rfl
    linarith
  have hfinal : 0 < p j * (q - (2 * (N j : ℝ) + 1) * p j - C₃ * r) := mul_pos hppos hbr
  have hN0' : (0 : ℝ) ≤ N j := Nat.cast_nonneg _
  have h2N : 2 * (N j : ℝ) * s ^ 2 ≤ 2 * (N j : ℝ) * p j ^ 2 :=
    mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hexpd : p j * (q - (2 * (N j : ℝ) + 1) * p j - C₃ * r) =
      q * p j - p j ^ 2 - 2 * (N j : ℝ) * p j ^ 2 - C₃ * r * p j := by ring
  rw [← hecdef] at hGK
  refine lt_of_lt_of_le ?_ hGK
  linarith

end RenormalisationCLT
