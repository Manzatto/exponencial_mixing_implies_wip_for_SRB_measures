import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Equal-mass refinements with small diameter for the transverse sets in Lemma 5.2. -/

open Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

private theorem continuous_cdf_of_nullSingletons (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] : Continuous (cdf ν) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hJump := (cdf ν).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at hJump
  have hLeft : leftLim (cdf ν) x = cdf ν x :=
    le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) (sub_nonpos.mp hJump)
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp
      (((monotone_cdf ν).continuousWithinAt_Iio_iff_leftLim_eq).mpr hLeft),
      (cdf ν).right_continuous' x⟩

/-- On a standard Borel space a finite measure giving zero mass to singletons
can cut out any prescribed mass from a measurable set. -/
theorem exists_subset_of_measure_eq {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] {A : Set X}
    (hA : MeasurableSet A) {m : ℝ≥0∞} (hm : m ≤ μ A) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ A ∧ μ B = m := by
  rcases eq_or_lt_of_le hm with rfl | hm
  · exact ⟨A, hA, Subset.rfl, rfl⟩
  by_cases hm0 : m = 0
  · exact ⟨∅, MeasurableSet.empty, empty_subset _, by simp [hm0]⟩
  have hμA0 : μ A ≠ 0 := (zero_le.trans_lt hm).ne'
  have hμA_top : μ A ≠ ∞ := measure_ne_top μ A
  let f := embeddingReal X
  have hf : MeasurableEmbedding f := measurableEmbedding_embeddingReal X
  let ν : Measure ℝ := (μ A)⁻¹ • (μ.restrict A).map f
  have hν (B : Set ℝ) (hB : MeasurableSet B) : ν B = (μ A)⁻¹ * μ (f ⁻¹' B ∩ A) := by
    dsimp only [ν]
    rw [_root_.smul_apply, smul_eq_mul, Measure.map_apply hf.measurable hB,
      Measure.restrict_apply (hf.measurable hB)]
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν univ MeasurableSet.univ, preimage_univ, univ_inter, ENNReal.inv_mul_cancel hμA0 hμA_top]⟩
  have : NullSingletonClass ν := ⟨fun x => by
    rw [hν {x} (measurableSet_singleton x)]
    have hNull : μ (f ⁻¹' {x}) = 0 := by
      by_cases h : (f ⁻¹' {x}).Nonempty
      · obtain ⟨y, hy⟩ := h
        have hfy : f y = x := hy
        rw [show f ⁻¹' {x} = {y} by ext z; simp [← hfy, hf.injective.eq_iff],
          measure_singleton]
      · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    rw [measure_mono_null inter_subset_left hNull, mul_zero]⟩
  let r := (m / μ A).toReal
  have hm_top : m ≠ ∞ := ne_top_of_le_ne_top hμA_top hm.le
  have hmdiv_top : m / μ A ≠ ∞ := ENNReal.div_ne_top hm_top hμA0
  have hr0 : 0 < r := ENNReal.toReal_pos
    (ENNReal.div_ne_zero.mpr ⟨hm0, hμA_top⟩) hmdiv_top
  have hr1 : r < 1 := by
    have h := ENNReal.toReal_strict_mono ENNReal.one_ne_top
      ((ENNReal.div_lt_iff (.inl hμA0) (.inl hμA_top)).2 (by simpa using hm))
    simpa only [ENNReal.toReal_one] using h
  obtain ⟨lo, hlo⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const hr0).exists
  obtain ⟨hi, hhi⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt hr1).exists
  obtain ⟨x, hx⟩ := intermediate_value_univ lo hi (continuous_cdf_of_nullSingletons ν)
    (show r ∈ Icc (cdf ν lo) (cdf ν hi) from ⟨hlo.le, hhi.le⟩)
  refine ⟨f ⁻¹' Iic x ∩ A, (hf.measurable measurableSet_Iic).inter hA, inter_subset_right, ?_⟩
  have hMass := ofReal_cdf ν x
  rw [hx, ENNReal.ofReal_toReal hmdiv_top, hν _ measurableSet_Iic, div_eq_mul_inv,
    mul_comm m] at hMass
  exact ((ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr hμA_top)
    (ENNReal.inv_ne_top.mpr hμA0)).mp hMass).symm

private theorem exists_equal_mass_family {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] {m : ℝ≥0∞} (hm : m ≠ ∞)
    (n : ℕ) {A : Set X} (hA : MeasurableSet A) (hMass : (n : ℝ≥0∞) * m ≤ μ A) :
    ∃ B : Fin n → Set X, (∀ i, MeasurableSet (B i)) ∧ (∀ i, B i ⊆ A) ∧
      Pairwise (Disjoint on B) ∧ ∀ i, μ (B i) = m := by
  induction n generalizing A with
  | zero =>
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    have hSplit : (n : ℝ≥0∞) * m + m ≤ μ A := by
      simpa only [Nat.cast_succ, add_mul, one_mul] using hMass
    obtain ⟨C, hC, hCA, hCm⟩ := exists_subset_of_measure_eq μ hA
      (show m ≤ μ A from (le_add_left (le_refl m)).trans hSplit)
    have hDiff : (n : ℝ≥0∞) * m ≤ μ (A \ C) := by
      apply (ENNReal.add_le_add_iff_right hm).mp
      have heq : μ (A \ C) + m = μ A := by
        simpa only [inter_eq_right.mpr hCA, hCm] using measure_sdiff_add_inter (μ := μ) A hC
      exact hSplit.trans_eq heq.symm
    obtain ⟨D, hD, hDA, hDD, hDm⟩ := ih (hA.diff hC) hDiff
    refine ⟨Fin.cons C D, Fin.cases hC hD, Fin.cases hCA (fun i => (hDA i).trans sdiff_subset), ?_,
      Fin.cases hCm hDm⟩
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j =>
        exact disjoint_sdiff_right.mono_right (hDA j)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (disjoint_sdiff_right.mono_right (hDA i)).symm
      | succ j => exact hDD (fun e => hij (congrArg Fin.succ e))

/-- Split a measurable set into disjoint equal-mass sets, with a remainder
smaller than the mass of one part. -/
theorem exists_equal_mass_remainder_lt {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] {η : ℝ} (hη : 0 < η)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ (n : ℕ) (B : Fin n → Set X), (∀ i, MeasurableSet (B i)) ∧ (∀ i, B i ⊆ A) ∧
      Pairwise (Disjoint on B) ∧ (∀ i, μ (B i) = ENNReal.ofReal η) ∧
      μ (A \ ⋃ i, B i) < ENNReal.ofReal η := by
  let n := ⌊μ.real A / η⌋₊
  have hN : (n : ℝ) * η ≤ μ.real A :=
    (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hη.le))
  have hN' : μ.real A < ((n : ℝ) + 1) * η :=
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have hMass : (n : ℝ≥0∞) * ENNReal.ofReal η ≤ μ A := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ofReal_measureReal (measure_ne_top μ A)]
    exact ENNReal.ofReal_le_ofReal hN
  obtain ⟨B, hB, hBA, hBB, hEq⟩ := exists_equal_mass_family μ ENNReal.ofReal_ne_top n hA hMass
  refine ⟨n, B, hB, hBA, hBB, hEq, ?_⟩
  let U := ⋃ i, B i
  have hU : U ⊆ A := iUnion_subset hBA
  have hUM : μ U = (n : ℝ≥0∞) * ENNReal.ofReal η := by
    simp only [U, measure_iUnion hBB hB, tsum_fintype, hEq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hPartition : μ (A \ U) + μ U = μ A := by
    have hUm : MeasurableSet U := MeasurableSet.iUnion hB
    simpa only [inter_eq_right.mpr hU] using
      measure_sdiff_add_inter (μ := μ) A hUm
  have hUReal : μ.real U = (n : ℝ) * η := by
    simp [measureReal_def, hUM, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le]
  have hPartReal : μ.real (A \ U) + μ.real U = μ.real A := by
    simpa only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def]
      using congrArg ENNReal.toReal hPartition
  have hlt : μ.real (A \ U) < η := by linarith
  rw [← ofReal_measureReal (measure_ne_top μ (A \ U))]
  exact ENNReal.ofReal_lt_ofReal_iff hη |>.mpr hlt

private theorem exists_finite_partition_dist_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : MeasurableSet A)
    (hComp : IsCompact (closure A)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N : ℕ) (C : Fin N → Set X), (∀ i, MeasurableSet (C i)) ∧
      Pairwise (Disjoint on C) ∧ (⋃ i, C i) = A ∧ ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ ρ := by
  obtain ⟨s, _, hs, hCov⟩ := exists_finite_cover_balls_of_isCompact_closure hComp (half_pos hρ)
  let e := hs.fintype
  let : Fintype s := e
  let b : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let D (i : Fin (Fintype.card s)) := ball ((b i : s) : X) (ρ / 2) ∩ A
  have hCover : (⋃ i, D i) = A := by
    refine subset_antisymm (iUnion_subset fun _ => inter_subset_right) fun x hx => ?_
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (hCov hx)
    obtain ⟨i, hi⟩ := b.surjective ⟨z, hz⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change x ∈ ball ((b i : s) : X) (ρ / 2) ∩ A
    rw [hi]
    exact ⟨hzx, hx⟩
  have hD (i : Fin (Fintype.card s)) : MeasurableSet (disjointed D i) := by
    rw [disjointed_eq_inter_compl]
    exact (measurableSet_ball.inter hA).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_ball.inter hA).compl)
  refine ⟨_, disjointed D, hD,
    disjoint_disjointed D, iUnion_disjointed.trans hCover, ?_⟩
  intro i x hx y hy
  have hx' := mem_ball.mp (disjointed_subset D i hx).1
  have hy' := mem_ball.mp (disjointed_subset D i hy).1
  exact (dist_triangle_right x y _).trans (by linarith)

/-- A relatively compact measurable set of positive mass can be almost covered
by finitely many disjoint cells of equal positive mass and prescribed diameter.
The loss bound is the covering condition used on the reference transversal. -/
theorem exists_equal_mass_small_cells {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] {A : Set X}
    (hA : MeasurableSet A) (hComp : IsCompact (closure A)) (hMass : μ A ≠ 0)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ (N : ℕ) (B : Fin N → Set X) (η : ℝ), 0 < η ∧
      (∀ i, MeasurableSet (B i)) ∧ (∀ i, B i ⊆ A) ∧ Pairwise (Disjoint on B) ∧
      (∀ i, μ (B i) = ENNReal.ofReal η) ∧
      (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, dist x y ≤ ρ) ∧
      ENNReal.ofReal (1 - θ) * μ A ≤ μ (⋃ i, B i) := by
  obtain ⟨N, C, hC, hCC, hCA, hDiam⟩ := exists_finite_partition_dist_le hA hComp hρ
  let t := μ.real A
  have ht : 0 < t := ENNReal.toReal_pos hMass (measure_ne_top μ A)
  let η := θ * t / (N + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  choose n D hD hDC hDD hDm hRem using fun i => exists_equal_mass_remainder_lt μ hη (hC i)
  let e := (Fintype.equivFin (Σ i : Fin N, Fin (n i))).symm
  let B : Fin (Fintype.card (Σ i : Fin N, Fin (n i))) → Set X := fun j => D (e j).1 (e j).2
  have hCsub (i : Fin N) : C i ⊆ A := hCA ▸ subset_iUnion C i
  have hBsub (j : Fin (Fintype.card (Σ i : Fin N, Fin (n i)))) : B j ⊆ A :=
    (hDC _ _).trans (hCsub _)
  have hBmeas (j : Fin (Fintype.card (Σ i : Fin N, Fin (n i)))) : MeasurableSet (B j) := hD _ _
  have hBmass (j : Fin (Fintype.card (Σ i : Fin N, Fin (n i)))) :
      μ (B j) = ENNReal.ofReal η := hDm _ _
  have hBdisj : Pairwise (Disjoint on B) := by
    intro j k hjk
    -- Disjointness is first checked on the dependent index of the two refinements.
    have hdis : Pairwise (Disjoint on fun p : Σ i : Fin N, Fin (n i) => D p.1 p.2) := by
      rintro ⟨i, a⟩ ⟨i', b⟩ hab
      by_cases hii : i = i'
      · subst i'
        exact hDD i (fun h => hab (congrArg (Sigma.mk i) h))
      · exact (hCC hii).mono (hDC i a) (hDC i' b)
    exact hdis (fun h => hjk (e.injective h))
  refine ⟨_, B, η, hη, hBmeas, hBsub, hBdisj, hBmass,
    fun i x hx y hy => hDiam _ x (hDC _ _ hx) y (hDC _ _ hy), ?_⟩
  let U := ⋃ j, B j
  have hU : U ⊆ A := iUnion_subset hBsub
  have hLossSub : A \ U ⊆ ⋃ i, C i \ ⋃ j, D i j := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, C i from hCA ▸ hx.1)
    refine mem_iUnion.mpr ⟨i, hi, ?_⟩
    intro hx'
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
    obtain ⟨k, hk⟩ := e.surjective ⟨i, j⟩
    refine hx.2 (mem_iUnion.mpr ⟨k, ?_⟩)
    change x ∈ D (e k).1 (e k).2
    rw [hk]
    exact hj
  have hLoss : μ (A \ U) ≤ (N : ℝ≥0∞) * ENNReal.ofReal η := calc
    _ ≤ μ (⋃ i, C i \ ⋃ j, D i j) := measure_mono hLossSub
    _ ≤ ∑ i, μ (C i \ ⋃ j, D i j) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal η := Finset.sum_le_sum fun i _ => (hRem i).le
    _ = _ := by simp [nsmul_eq_mul]
  have hPartReal : μ.real (A \ U) + μ.real U = t := by
    have hUm : MeasurableSet U := MeasurableSet.iUnion hBmeas
    have heq : μ (A \ U) + μ U = μ A := by
      simpa only [inter_eq_right.mpr hU] using
        measure_sdiff_add_inter (μ := μ) A hUm
    simpa only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def]
      using congrArg ENNReal.toReal heq
  have hηBound : (N : ℝ) * η ≤ θ * t := by
    calc
      (N : ℝ) * η = ((N : ℝ) * (θ * t)) / (N + 1) := by
        dsimp only [η]
        ring
      _ ≤ θ * t := (div_le_iff₀ (by positivity)).mpr
        (by nlinarith [mul_nonneg hθ.le ht.le])
  have hLossR : μ.real (A \ U) ≤ θ * t := by
    have h : μ.real (A \ U) ≤ (N : ℝ) * η := by
      have h := ENNReal.toReal_mono (by finiteness :
      (N : ℝ≥0∞) * ENNReal.ofReal η ≠ ∞) hLoss
      simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hη.le] using h
    exact h.trans hηBound
  have hFinal : (1 - θ) * t ≤ μ.real U := by linarith
  rw [← ofReal_measureReal (measure_ne_top μ A),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ'), ← ofReal_measureReal (measure_ne_top μ U)]
  exact ENNReal.ofReal_le_ofReal hFinal

end RenormalisationCLT.Pesin.Maldonado
