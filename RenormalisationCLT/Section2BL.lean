import RenormalisationCLT.Cited
import RenormalisationCLT.Manifold.ThinBoundaries

/-!
# Section 2.2: weak convergence and the bounded Lipschitz distance

Theorem 2.1 (Dudley), items (i) ⇔ (ii), and Lemma 2.2.  On a product `X × Y` Mathlib uses the
max metric instead of the sum metric of the paper; every statement below holds for it.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT

section

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
theorem zero_mem_BL1 : (0 : X → ℝ) ∈ BL1 X :=
  ⟨fun x => by simp, LipschitzWith.of_dist_le_mul fun x y => by simp⟩

omit [MeasurableSpace X] in
theorem BL1_nonempty : Nonempty (BL1 X) := ⟨⟨0, zero_mem_BL1⟩⟩

omit [MeasurableSpace X] in
theorem continuous_of_mem_BL1 {F : X → ℝ} (hF : F ∈ BL1 X) : Continuous F := hF.2.continuous

theorem abs_integral_BL1_le (P : Measure X) [IsFiniteMeasure P] {F : X → ℝ} (hF : F ∈ BL1 X) :
    |∫ x, F x ∂P| ≤ P.real univ := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := F) (C := 1)
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hF.1 x)
  simpa [Real.norm_eq_abs] using this

theorem bddAbove_BL1 (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    BddAbove (range fun F : BL1 X => |∫ x, (F : X → ℝ) x ∂P - ∫ x, (F : X → ℝ) x ∂Q|) := by
  refine ⟨P.real univ + Q.real univ, ?_⟩
  rintro _ ⟨F, rfl⟩
  calc _ ≤ |∫ x, (F : X → ℝ) x ∂P| + |∫ x, (F : X → ℝ) x ∂Q| := abs_sub _ _
    _ ≤ _ := add_le_add (abs_integral_BL1_le P F.2) (abs_integral_BL1_le Q F.2)

omit [PseudoMetricSpace X] [MeasurableSpace X] in
/-- A bounded-oscillation function is bounded. -/
theorem exists_abs_le_of_dist_le {F : X → ℝ} {C : ℝ} (h : ∀ x y, dist (F x) (F y) ≤ C) :
    ∃ C', ∀ x, |F x| ≤ C' := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact ⟨0, fun x => isEmptyElim x⟩
  · refine ⟨|F x0| + C, fun x => ?_⟩
    have := h x x0
    rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub (F x) (F x0)]

/-- Elementary facts on `d_BL`: a function of `BL₁` gives a lower bound. -/
theorem abs_integral_sub_le_dBL (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [OpensMeasurableSpace X] {F : X → ℝ} (hF : F ∈ BL1 X) :
    |∫ x, F x ∂P - ∫ x, F x ∂Q| ≤ dBL P Q :=
  le_ciSup (f := fun F : BL1 X => |∫ x, (F : X → ℝ) x ∂P - ∫ x, (F : X → ℝ) x ∂Q|)
    (bddAbove_BL1 P Q) ⟨F, hF⟩

theorem dBL_nonneg (P Q : Measure X) : 0 ≤ dBL P Q :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem dBL_le_two (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [OpensMeasurableSpace X] : dBL P Q ≤ 2 := by
  have := BL1_nonempty (X := X)
  refine ciSup_le fun F => ?_
  calc _ ≤ |∫ x, (F : X → ℝ) x ∂P| + |∫ x, (F : X → ℝ) x ∂Q| := abs_sub _ _
    _ ≤ P.real univ + Q.real univ :=
        add_le_add (abs_integral_BL1_le P F.2) (abs_integral_BL1_le Q F.2)
    _ = 2 := by simp; norm_num

theorem dBL_comm (P Q : Measure X) : dBL P Q = dBL Q P := by
  unfold dBL
  congr 1
  funext F
  exact abs_sub_comm _ _

theorem dBL_triangle (P Q R : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure R] [OpensMeasurableSpace X] : dBL P R ≤ dBL P Q + dBL Q R := by
  have := BL1_nonempty (X := X)
  refine ciSup_le fun F => ?_
  exact (abs_sub_le _ _ _).trans
    (add_le_add (abs_integral_sub_le_dBL P Q F.2) (abs_integral_sub_le_dBL Q R F.2))

theorem dBL_self (P : Measure X) : dBL P P = 0 := by
  simp only [dBL, sub_self, abs_zero]
  exact Real.iSup_const_zero

/-- **Theorem 2.1** (Dudley), equivalence of (i) and (ii). -/
theorem Theorem_2_1 [OpensMeasurableSpace X] (P : ℕ → ProbabilityMeasure X)
    (P' : ProbabilityMeasure X) :
    Tendsto P atTop (𝓝 P') ↔
      ∀ F : X → ℝ, (∃ C, ∀ x, |F x| ≤ C) → (∃ K, LipschitzWith K F) →
        Tendsto (fun n => ∫ x, F x ∂(P n : Measure X)) atTop (𝓝 (∫ x, F x ∂(P' : Measure X))) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  constructor
  · rintro h F ⟨C, hC⟩ hK
    refine h F ⟨2 * C, fun x y => ?_⟩ hK
    rw [Real.dist_eq]
    linarith [abs_sub (F x) (F y), hC x, hC y]
  · rintro h F ⟨C, hC⟩ hK
    exact h F (exists_abs_le_of_dist_le hC) hK

/-- **Lemma 2.2 (a)**. -/
theorem Lemma_2_2_a [OpensMeasurableSpace X] (P : ℕ → ProbabilityMeasure X)
    (P' : ProbabilityMeasure X)
    (h : ∀ F : X → ℝ, (∃ C, ∀ x, |F x| ≤ C) → (∃ K, LipschitzWith K F) →
      Tendsto (fun n => ∫ x, F x ∂(P n : Measure X)) atTop (𝓝 (∫ x, F x ∂(P' : Measure X)))) :
    Tendsto P atTop (𝓝 P') :=
  (Theorem_2_1 P P').2 h

/-- **Lemma 2.2 (b)**. -/
theorem Lemma_2_2_b [OpensMeasurableSpace X] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (P Q : ι → ProbabilityMeasure X) (P' : ProbabilityMeasure X)
    (hP : Tendsto P l (𝓝 P'))
    (hPQ : Tendsto (fun n => dBL (P n : Measure X) (Q n : Measure X)) l (𝓝 0)) :
    Tendsto Q l (𝓝 P') := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hP ⊢
  intro F hFb hK
  have hlim := hP F hFb hK
  obtain ⟨C₀, hC₀⟩ := hFb
  obtain ⟨B, hB⟩ := exists_abs_le_of_dist_le hC₀
  obtain ⟨K, hK⟩ := hK
  set c : ℝ := max (max B K) 1 with hc_def
  have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmem : (fun x => F x / c) ∈ BL1 X := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [abs_div, abs_of_pos hc, div_le_one hc]
      exact (hB x).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc]
      have h1 := hK.dist_le_mul x y
      rw [Real.dist_eq] at h1
      have hKc : (K : ℝ) ≤ c := (le_max_right _ _).trans (le_max_left _ _)
      simp only [NNReal.coe_one, one_mul]
      nlinarith [dist_nonneg (x := x) (y := y)]
  refine tendsto_of_tendsto_of_dist hlim ?_
  have hbound : ∀ n, dist (∫ x, F x ∂(P n : Measure X)) (∫ x, F x ∂(Q n : Measure X)) ≤
      c * dBL (P n : Measure X) (Q n : Measure X) := by
    intro n
    have := abs_integral_sub_le_dBL (P n : Measure X) (Q n : Measure X) hmem
    rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc] at this
    rw [Real.dist_eq]
    linarith
  refine squeeze_zero (fun n => dist_nonneg) hbound ?_
  simpa using hPQ.const_mul c

/-- The bounded Lipschitz distance separates Borel probability measures. -/
theorem dBL_eq_zero_iff [BorelSpace X] (P Q : ProbabilityMeasure X) :
    dBL (P : Measure X) (Q : Measure X) = 0 ↔ P = Q := by
  constructor
  · intro h
    have hp : Tendsto (fun _ : ℕ => P) atTop (𝓝 P) := tendsto_const_nhds
    have hpq : Tendsto (fun _ : ℕ => dBL (P : Measure X) (Q : Measure X)) atTop (𝓝 0) := by
      rw [h]
      exact tendsto_const_nhds
    have hq := Lemma_2_2_b (fun _ : ℕ => P) (fun _ => Q) P hp hpq
    exact tendsto_nhds_unique hq tendsto_const_nhds
  · rintro rfl
    exact dBL_self _

/-- Convergence to zero in bounded Lipschitz distance implies weak convergence. -/
theorem tendsto_of_dBL_tendsto_zero [OpensMeasurableSpace X] (P : ℕ → ProbabilityMeasure X)
    (Q : ProbabilityMeasure X)
    (h : Tendsto (fun n => dBL (P n : Measure X) (Q : Measure X)) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 Q) := by
  apply Lemma_2_2_b (fun _ : ℕ => Q) P Q tendsto_const_nhds
  simpa only [dBL_comm (Q : Measure X)] using h

/-- **Lemma 2.2 (c)**. -/
theorem Lemma_2_2_c [OpensMeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Z Z' : Ω → X) (hZ : AEMeasurable Z ν) (hZ' : AEMeasurable Z' ν)
    (hint : Integrable (fun ω => dist (Z ω) (Z' ω)) ν) :
    dBL (ν.map Z) (ν.map Z') ≤ ∫ ω, dist (Z ω) (Z' ω) ∂ν := by
  have := BL1_nonempty (X := X)
  refine ciSup_le fun F => ?_
  obtain ⟨F, hFb, hFl⟩ := F
  have hFc : Continuous F := hFl.continuous
  simp only
  rw [integral_map hZ hFc.aestronglyMeasurable, integral_map hZ' hFc.aestronglyMeasurable]
  have hi : ∀ W : Ω → X, AEMeasurable W ν → Integrable (fun ω => F (W ω)) ν := fun W hW =>
    Integrable.of_bound (hFc.measurable.comp_aemeasurable hW).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hFb (W ω))
  rw [← integral_sub (hi Z hZ) (hi Z' hZ')]
  have := norm_integral_le_of_norm_le hint (Eventually.of_forall fun ω => (show
    ‖F (Z ω) - F (Z' ω)‖ ≤ dist (Z ω) (Z' ω) by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      simpa using hFl.dist_le_mul (Z ω) (Z' ω)))
  simpa [Real.norm_eq_abs] using this

/-- The coupling bound (2.2c) with the extended integral. When the distance
is integrable, the right-hand side is the extended value of its integral. -/
theorem Lemma_2_2_c_extended [OpensMeasurableSpace X] [SecondCountableTopology X] {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Z Z' : Ω → X)
    (hZ : AEMeasurable Z ν) (hZ' : AEMeasurable Z' ν) :
    ENNReal.ofReal (dBL (ν.map Z) (ν.map Z')) ≤ ∫⁻ ω, edist (Z ω) (Z' ω) ∂ν := by
  by_cases hTop : (∫⁻ ω, edist (Z ω) (Z' ω) ∂ν) = ∞
  · rw [hTop]
    exact le_top
  have hd : AEMeasurable (fun ω => dist (Z ω) (Z' ω)) ν := hZ.dist hZ'
  have hint : Integrable (fun ω => dist (Z ω) (Z' ω)) ν := by
    refine ⟨hd.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
    simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg, ← edist_dist]
    exact lt_top_iff_ne_top.mpr hTop
  have h := ENNReal.ofReal_le_ofReal (Lemma_2_2_c ν Z Z' hZ hZ' hint)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => dist_nonneg)] at h
  simpa only [edist_dist] using h

/-- The manuscript bounds the sum of the supremum norm and the Lipschitz
constant of a test function. -/
def BLNormOne (X : Type*) [PseudoMetricSpace X] : Set (X → ℝ) :=
  {F | ∃ L : ℝ≥0, LipschitzWith L F ∧ ∀ x, |F x| + (L : ℝ) ≤ 1}

/-- Bounded Lipschitz distance using the manuscript's normalization. -/
def dBLNormOne (P Q : Measure X) : ℝ :=
  ⨆ F : BLNormOne X, |∫ x, (F : X → ℝ) x ∂P - ∫ x, (F : X → ℝ) x ∂Q|

/-- The two normalizations give equivalent distances with factor two. -/
theorem dBLNormOne_bounds [OpensMeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    dBLNormOne P Q ≤ dBL P Q ∧ dBL P Q ≤ 2 * dBLNormOne P Q := by
  have hSub : BLNormOne X ⊆ BL1 X := by
    rintro F ⟨L, hLip, hNorm⟩
    refine ⟨fun x => by linarith [hNorm x, L.coe_nonneg], ?_⟩
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · exact LipschitzWith.of_dist_le_mul fun y _ => isEmptyElim y
    · have hL : L ≤ 1 := by
        exact_mod_cast (show (L : ℝ) ≤ (1 : ℝ) by linarith [hNorm x, abs_nonneg (F x)])
      exact hLip.weaken hL
  have : Nonempty (BLNormOne X) :=
    ⟨⟨0, ⟨0, LipschitzWith.of_dist_le_mul fun _ _ => by simp, by simp⟩⟩⟩
  have : Nonempty (BL1 X) := BL1_nonempty
  have hbdd : BddAbove (range fun F : BLNormOne X =>
      |∫ x, (F : X → ℝ) x ∂P - ∫ x, (F : X → ℝ) x ∂Q|) := by
    refine ⟨dBL P Q, ?_⟩
    rintro _ ⟨F, rfl⟩
    exact abs_integral_sub_le_dBL P Q (hSub F.2)
  refine ⟨ciSup_le fun F => abs_integral_sub_le_dBL P Q (hSub F.2), ciSup_le fun F => ?_⟩
  let G (x : X) := (F : X → ℝ) x / 2
  have hG : G ∈ BLNormOne X := by
    refine ⟨(1 / 2 : ℝ≥0), LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_⟩
    · have h := F.2.2.dist_le_mul x y
      simp only [G, Real.dist_eq, ← sub_div, abs_div, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul] at h ⊢
      linarith
    · have h := F.2.1 x
      simp only [G, abs_div, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have h := le_ciSup hbdd ⟨G, hG⟩
  change |∫ x, G x ∂P - ∫ x, G x ∂Q| ≤ dBLNormOne P Q at h
  simp only [G, integral_div, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private theorem abs_integral_sub_finite_samples [OpensMeasurableSpace X] {ι : Type*} [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : ι → Set X) (c : ι → X) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ i, MeasurableSet (A i)) (hPair : Pairwise (Function.onFun Disjoint A))
    (hDist : ∀ i, ∀ x ∈ A i, dist x (c i) ≤ r) {F : X → ℝ} (hF : F ∈ BL1 X) :
    |(∫ x, F x ∂μ) - ∑ i, μ.real (A i) * F (c i)| ≤ r + μ.real (⋃ i, A i)ᶜ := by
  let D : Set X := ⋃ i, A i
  have hD : MeasurableSet D := MeasurableSet.iUnion hA
  have hInt : Integrable F μ :=
    Integrable.of_bound (hF.2.continuous.measurable.aestronglyMeasurable) 1
      (ae_of_all μ fun x => by simpa only [Real.norm_eq_abs] using hF.1 x)
  have hLocal (i : ι) :
      |(∫ x in A i, F x ∂μ) - μ.real (A i) * F (c i)| ≤ r * μ.real (A i) := by
    have hAE : ∀ᵐ x ∂μ.restrict (A i), ‖F x - F (c i)‖ ≤ r := by
      filter_upwards [ae_restrict_mem (hA i)] with x hx
      calc
        _ = dist (F x) (F (c i)) := (dist_eq_norm _ _).symm
        _ ≤ dist x (c i) := by simpa only [NNReal.coe_one, one_mul] using hF.2.dist_le_mul x (c i)
        _ ≤ _ := hDist i x hx
    have h := norm_integral_le_of_norm_le_const (μ := μ.restrict (A i)) hAE
    rw [integral_sub hInt.integrableOn (integrable_const _), integral_const, smul_eq_mul,
      Real.norm_eq_abs] at h
    simpa only [measureReal_def, Measure.restrict_apply_univ] using h
  have hTail := abs_integral_BL1_le (μ.restrict Dᶜ) hF
  have hTail : |∫ x in Dᶜ, F x ∂μ| ≤ μ.real Dᶜ := by
    simpa only [measureReal_def, Measure.restrict_apply_univ] using hTail
  have hSplit := integral_add_compl hD hInt
  rw [show D = ⋃ i, A i from rfl,
    integral_iUnion_fintype hA hPair (fun _ => hInt.integrableOn)] at hSplit
  have hTotal : (∑ i, μ.real (A i)) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hPair hA, ← probReal_univ (μ := μ)]
    exact measureReal_mono (subset_univ _)
  have hErr : |∑ i, ((∫ x in A i, F x ∂μ) - μ.real (A i) * F (c i))| ≤ r := by
    calc
      _ ≤ ∑ i, |(∫ x in A i, F x ∂μ) - μ.real (A i) * F (c i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, r * μ.real (A i) := Finset.sum_le_sum fun i _ => hLocal i
      _ ≤ r := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hr hTotal
  rw [← hSplit, add_sub_right_comm, ← Finset.sum_sub_distrib]
  exact (abs_add_le _ _).trans (add_le_add hErr hTail)

/-- A finite partition into small pieces compares the bounded Lipschitz
distance to the total variation of the corresponding discrete masses. -/
theorem dBL_le_finite_samples [OpensMeasurableSpace X] {ι : Type*} [Fintype ι]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : ι → Set X) (c : ι → X) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ i, MeasurableSet (A i)) (hPair : Pairwise (Function.onFun Disjoint A))
    (hDist : ∀ i, ∀ x ∈ A i, dist x (c i) ≤ r) :
    dBL P Q ≤ 2 * r + P.real (⋃ i, A i)ᶜ + Q.real (⋃ i, A i)ᶜ +
      ∑ i, |P.real (A i) - Q.real (A i)| := by
  have := BL1_nonempty (X := X)
  refine ciSup_le fun ⟨F, hF⟩ => ?_
  change |(∫ x, F x ∂P) - ∫ x, F x ∂Q| ≤ _
  have hP := abs_integral_sub_finite_samples P A c hr hA hPair hDist hF
  have hQ := abs_integral_sub_finite_samples Q A c hr hA hPair hDist hF
  have hMid : |(∑ i, P.real (A i) * F (c i)) - ∑ i, Q.real (A i) * F (c i)| ≤
      ∑ i, |P.real (A i) - Q.real (A i)| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF.1 _)
  have h := (abs_sub_le (∫ x, F x ∂P) (∑ i, P.real (A i) * F (c i)) (∫ x, F x ∂Q)).trans
    (add_le_add hP ((abs_sub_le _ (∑ i, Q.real (A i) * F (c i)) _).trans
      (add_le_add hMid (by rw [abs_sub_comm]))))
  linarith only [h, hQ]

private theorem exists_ball_null_frontier [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ s ∈ Ioo (r / 2) r, μ (frontier (Metric.ball x s)) = 0 := by
  obtain ⟨s, hs, K, hK, hThin⟩ :=
    Manifold.exists_level_thin_bands μ (fun y => dist y x) (continuous_id.dist continuous_const).measurable
      (half_lt_self hr)
  refine ⟨s, hs, ?_⟩
  let b := μ.real (frontier (Metric.ball x s))
  have hb : 0 ≤ b := measureReal_nonneg
  have hle (t : ℝ) (ht : 0 < t) : b ≤ K * t := by
    have hSub : frontier (Metric.ball x s) ⊆ {y | |dist y x - s| < t} := by
      intro y hy
      have he := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hy)
      simpa only [he, sub_self, abs_zero, mem_ofPred_eq] using ht
    have h := (measure_mono hSub).trans (hThin t ht)
    simpa only [b, measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hK ht.le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hb₀ : b = 0 := by
    by_contra hh
    have hb' := lt_of_le_of_ne hb (Ne.symm hh)
    have hK' : 0 < K + 1 := by linarith
    have h := hle (b / (K + 1)) (div_pos hb' hK')
    rw [← mul_div_assoc, le_div_iff₀ hK'] at h
    nlinarith only [h, hb']
  exact ((ENNReal.toReal_eq_zero_iff _).mp hb₀).resolve_right (measure_ne_top μ _)

/-- Weak convergence is uniform over all unit bounded Lipschitz tests
on a separable metric space. Small continuity sets of the limiting measure
reduce the comparison to finitely many masses. -/
theorem dBL_tendsto_zero_of_tendsto [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace X]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X) (hPQ : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun n => dBL (P n : Measure X) (Q : Measure X)) atTop (𝓝 0) := by
  classical
  let μ := (Q : Measure X)
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq X
  apply Metric.tendsto_nhds.2
  intro e he
  let r := e / 6
  have hr : 0 < r := by dsimp [r]; positivity
  choose s hs hBoundary using fun i : ℕ => exists_ball_null_frontier μ (c i) hr
  let U (i : ℕ) := Metric.ball (c i) (s i)
  let V (k : ℕ) := ⋃ i ∈ Finset.range k, U i
  have hVmono : Monotone V := fun i j hij => iUnion₂_mono' fun k hk =>
    ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hij), Subset.rfl⟩
  have hVall : (⋃ k, V k) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := hc.exists_dist_lt x (half_pos hr)
    exact mem_iUnion.mpr ⟨i + 1, mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _),
      Metric.mem_ball.mpr (hi.trans (hs i).1)⟩⟩
  have hMass := tendsto_measure_iUnion_atTop (μ := μ) hVmono
  rw [hVall, measure_univ] at hMass
  have hMassReal : Tendsto (fun k => μ.real (V k)) atTop (𝓝 1) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).comp hMass
  obtain ⟨N, hN⟩ := (hMassReal.eventually_const_lt (show 1 - r < 1 by linarith)).exists
  let W (i : Fin N) := U i
  let A (i : Fin N) := disjointed W i
  let D := ⋃ i, A i
  have hDW : D = ⋃ i, W i := iUnion_disjointed
  have hDV : D = V N := by
    rw [hDW]
    ext x
    simp only [V, W, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  have hA (i : Fin N) : MeasurableSet (A i) := by
    change MeasurableSet (disjointed W i)
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact Metric.isOpen_ball.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun _ _ => Metric.isOpen_ball.measurableSet)
  have hPair : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed W
  have hADist (i : Fin N) (x : X) (hx : x ∈ A i) : dist x (c i) ≤ r :=
    ((Metric.mem_ball.mp (disjointed_subset W i hx)).trans (hs i).2).le
  have hFrA (i : Fin N) : μ (frontier (A i)) = 0 := by
    change μ (frontier (disjointed W i)) = 0
    rw [disjointed_apply, Finset.sup_set_eq_biUnion, Set.sdiff_eq]
    refine measure_mono_null ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null (hBoundary i) ?_)
    rw [frontier_compl]
    exact measure_mono_null ((Finset.Iio i).frontier_biUnion_subset W)
      ((measure_biUnion_null_iff (Finset.finite_toSet _).countable).2 fun j _ => hBoundary j)
  have hFrD : μ (frontier Dᶜ) = 0 := by
    rw [frontier_compl, hDV]
    change μ (frontier (⋃ i ∈ Finset.range N, U i)) = 0
    exact measure_mono_null ((Finset.range N).frontier_biUnion_subset U)
      ((measure_biUnion_null_iff (Finset.finite_toSet _).countable).2 fun j _ => hBoundary j)
  have hTail : μ.real Dᶜ < r := by
    rw [measureReal_compl (MeasurableSet.iUnion hA), probReal_univ]
    change 1 - μ.real D < r
    rw [hDV]
    linarith
  have hTest (S : Set X) (hS : μ (frontier S) = 0) :
      Tendsto (fun n => (P n : Measure X).real S) atTop (𝓝 (μ.real S)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ S)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hPQ hS)
  have hDiff : Tendsto (fun n => ∑ i, |(P n : Measure X).real (A i) - μ.real (A i)|) atTop (𝓝 0) := by
    have h (i : Fin N) : Tendsto (fun n => |(P n : Measure X).real (A i) - μ.real (A i)|) atTop (𝓝 0) := by
      have hConst : Tendsto (fun _ : ℕ => μ.real (A i)) atTop (𝓝 (μ.real (A i))) := tendsto_const_nhds
      simpa only [sub_self, abs_zero] using ((hTest (A i) (hFrA i)).sub hConst).abs
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h i)
  filter_upwards [(hTest Dᶜ hFrD).eventually_lt_const hTail, hDiff.eventually_lt_const hr] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)]
  have hb := dBL_le_finite_samples (P n : Measure X) μ A (fun i => c i) hr.le hA hPair hADist
  linarith only [hb, hn, hn', hTail, show e = 6 * r by dsimp [r]; ring, hr]

/-- Metric form of Theorem 2.1. Together with its test-function form this
identifies all three modes of convergence in the manuscript. -/
theorem Theorem_2_1_dBL [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace X]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X) :
    Tendsto P atTop (𝓝 Q) ↔ Tendsto (fun n => dBL (P n : Measure X) (Q : Measure X)) atTop (𝓝 0) :=
  ⟨dBL_tendsto_zero_of_tendsto P Q, tendsto_of_dBL_tendsto_zero P Q⟩

/-- **Lemma 2.2 (d)**. -/
theorem Lemma_2_2_d {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [BorelSpace X] [BorelSpace Y]
    (P P' : Measure X) (Q Q' : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    dBL (P.prod Q) (P'.prod Q') ≤ dBL P P' + dBL Q Q' := by
  have := BL1_nonempty (X := X × Y)
  refine ciSup_le fun F => ?_
  obtain ⟨F, hFb, hFl⟩ := F
  have hFc : Continuous F := hFl.continuous
  have hint : ∀ (μ : Measure (X × Y)) [IsFiniteMeasure μ], Integrable F μ := fun μ _ =>
    Integrable.of_bound hFc.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hFb z)
  have hx : ∀ y, (fun x => F (x, y)) ∈ BL1 X := fun y =>
    ⟨fun x => hFb _, LipschitzWith.of_dist_le_mul fun x x' => by
      have := hFl.dist_le_mul (x, y) (x', y)
      simpa [Prod.dist_eq] using this⟩
  have hy : ∀ x, (fun y => F (x, y)) ∈ BL1 Y := fun x =>
    ⟨fun y => hFb _, LipschitzWith.of_dist_le_mul fun y y' => by
      have := hFl.dist_le_mul (x, y) (x, y')
      simpa [Prod.dist_eq] using this⟩
  have h1 : |∫ z, F z ∂(P.prod Q) - ∫ z, F z ∂(P'.prod Q)| ≤ dBL P P' := by
    rw [integral_prod_symm F (hint _), integral_prod_symm F (hint _),
      ← integral_sub (hint _).integral_prod_right (hint _).integral_prod_right]
    have := norm_integral_le_of_norm_le_const (μ := Q) (C := dBL P P')
      (f := fun y => ∫ x, F (x, y) ∂P - ∫ x, F (x, y) ∂P')
      (Eventually.of_forall fun y => (abs_integral_sub_le_dBL P P' (hx y)))
    simpa using this
  have h2 : |∫ z, F z ∂(P'.prod Q) - ∫ z, F z ∂(P'.prod Q')| ≤ dBL Q Q' := by
    rw [integral_prod F (hint _), integral_prod F (hint _),
      ← integral_sub (hint _).integral_prod_left (hint _).integral_prod_left]
    have := norm_integral_le_of_norm_le_const (μ := P') (C := dBL Q Q')
      (f := fun x => ∫ y, F (x, y) ∂Q - ∫ y, F (x, y) ∂Q')
      (Eventually.of_forall fun x => (abs_integral_sub_le_dBL Q Q' (hy x)))
    simpa using this
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- **Lemma 2.2 (e)**, with `ν_E = ν[|E]`. -/
theorem Lemma_2_2_e [OpensMeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (E : Set Ω) (hE : MeasurableSet E) (hνE : ν E ≠ 0) (Z : Ω → X)
    (hZ : Measurable Z) :
    dBL (ν.map Z) ((ν[|E]).map Z) ≤ 2 * (ν Eᶜ).toReal := by
  have := BL1_nonempty (X := X)
  refine ciSup_le fun F => ?_
  obtain ⟨F, hFb, hFl⟩ := F
  have hFc : Continuous F := hFl.continuous
  simp only
  rw [integral_map hZ.aemeasurable hFc.aestronglyMeasurable,
    integral_map hZ.aemeasurable hFc.aestronglyMeasurable]
  have hΦi : Integrable (fun ω => F (Z ω)) ν :=
    Integrable.of_bound (hFc.measurable.comp hZ).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hFb (Z ω))
  rw [show ν[|E] = (ν E)⁻¹ • ν.restrict E from rfl, integral_smul_measure,
    ← integral_add_compl hE hΦi, ENNReal.toReal_inv, smul_eq_mul]
  set p := (ν E).toReal with hp_def
  have hp : 0 < p := ENNReal.toReal_pos hνE (measure_ne_top _ _)
  have hp1 : p ≤ 1 := by
    rw [hp_def, ← measureReal_def]; exact measureReal_le_one
  have hpE : (ν Eᶜ).toReal = 1 - p := by
    rw [← measureReal_def, probReal_compl_eq_one_sub hE, measureReal_def]
  rw [hpE]
  set A := ∫ ω in E, F (Z ω) ∂ν
  set B := ∫ ω in Eᶜ, F (Z ω) ∂ν
  have hA : |A| ≤ p := by
    have := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := E) (C := 1)
      (f := fun ω => F (Z ω)) (measure_lt_top _ _)
      (fun ω _ => by simpa [Real.norm_eq_abs] using hFb (Z ω))
    simpa [Real.norm_eq_abs, measureReal_def] using this
  have hB : |B| ≤ 1 - p := by
    have := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := Eᶜ) (C := 1)
      (f := fun ω => F (Z ω)) (measure_lt_top _ _)
      (fun ω _ => by simpa [Real.norm_eq_abs] using hFb (Z ω))
    rw [one_mul, probReal_compl_eq_one_sub hE, measureReal_def] at this
    simpa [Real.norm_eq_abs] using this
  have hq : 0 ≤ p⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hp).mpr hp1)
  have h1 : |A + B - p⁻¹ * A| ≤ |B| + (p⁻¹ - 1) * |A| := by
    have : A + B - p⁻¹ * A = B - (p⁻¹ - 1) * A := by ring
    rw [this]
    calc _ ≤ |B| + |(p⁻¹ - 1) * A| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg hq]
  have h2 : (p⁻¹ - 1) * |A| ≤ (p⁻¹ - 1) * p := mul_le_mul_of_nonneg_left hA hq
  have h3 : (p⁻¹ - 1) * p = 1 - p := by field_simp
  linarith

end

end RenormalisationCLT
