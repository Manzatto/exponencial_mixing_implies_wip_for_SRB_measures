import RenormalisationCLT.Pesin.HolonomyLimit

/-! Obtaining transverse absolute continuity from local comparisons of bounded multiplicity. -/

open Set Filter Topology Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology Classical

noncomputable section

namespace RenormalisationCLT.Pesin

private theorem sum_measure_le_of_bounded_cover {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (ν : Measure X) (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i)) {W : Set X} (hW : MeasurableSet W)
    (hSub : ∀ i, U i ⊆ W) (m : ℕ)
    (hMult : ∀ x, {i ∈ (Finset.univ : Finset ι) | x ∈ U i}.card ≤ m) :
    (∑ i, ν (U i)) ≤ (m : ℝ≥0∞) * ν W := by
  classical
  let f (i : ι) := (U i).indicator (fun _ : X => (1 : ℝ≥0∞))
  have hSum (x : X) : (∑ i, f i x) = ({i ∈ (Finset.univ : Finset ι) | x ∈ U i}.card : ℝ≥0∞) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ U i <;> simp [f, hx]
  have hPoint (x : X) : (∑ i, f i x) ≤ W.indicator (fun _ : X => (m : ℝ≥0∞)) x := by
    by_cases hx : x ∈ W
    · rw [hSum, indicator_of_mem hx]
      exact_mod_cast hMult x
    · simp only [f, indicator_of_notMem fun hi => hx (hSub _ hi), Finset.sum_const_zero,
        indicator_of_notMem hx, le_refl]
  calc
    (∑ i, ν (U i)) = ∑ i, ∫⁻ x, f i x ∂ν := by simp [f, hU]
    _ = ∫⁻ x, ∑ i, f i x ∂ν :=
      (lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hU i))).symm
    _ ≤ ∫⁻ x, W.indicator (fun _ : X => (m : ℝ≥0∞)) x ∂ν := lintegral_mono hPoint
    _ = (m : ℝ≥0∞) * ν W := by rw [lintegral_indicator hW, setLIntegral_const]

section Measures

variable {E V : Type*}
  [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace V] [MeasurableSpace V] [BorelSpace V]

/-- For every closed target test set, local comparisons with uniformly bounded
overlap in a shrinking neighborhood of its exact preimage suffice for
domination by the limiting holonomy measure. -/
theorem restrict_le_map_of_local_holonomy_covers
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν] (κ : Measure V)
    {A : Set E} {B : Set V} (hA : IsCompact A) (hB : IsCompact B)
    [IsFiniteMeasureOnCompacts κ] [(κ.restrict B).WeaklyRegular]
    {h : E → V} (hh : Measurable h) (hCont : ContinuousOn h A)
    (J : ℝ≥0∞) (hJ : J ≠ ∞) (m : ℕ)
    (hCovers : ∀ F : Set V, IsClosed F → ∀ r > 0,
      ∃ (N : ℕ) (U : Fin N → Set E) (W : Fin N → Set V),
        (∀ i, MeasurableSet (U i)) ∧
        (∀ i, U i ⊆ thickening r (A ∩ h ⁻¹' F)) ∧
        (∀ i, κ (W i) ≤ J * ν (U i)) ∧
        F ∩ B ⊆ ⋃ i, W i ∧
        (∀ x, {i ∈ (Finset.univ : Finset (Fin N)) | x ∈ U i}.card ≤ m)) :
    κ.restrict B ≤ (J * (m : ℝ≥0∞)) • (ν.restrict A).map h := by
  let : IsFiniteMeasure (κ.restrict B) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hB.measure_lt_top⟩
  have hClosed (F : Set V) (hF : IsClosed F) :
      (κ.restrict B) F ≤ ((J * (m : ℝ≥0∞)) • (ν.restrict A).map h) F := by
    let K := A ∩ h ⁻¹' F
    have hKclosed : IsClosed K := hCont.preimage_isClosed_of_isClosed hA.isClosed hF
    have hK : IsCompact K := hA.of_isClosed_subset hKclosed inter_subset_left
    have hThick : Tendsto (fun r => ν (thickening r K)) (𝓝[>] 0) (𝓝 (ν K)) :=
      tendsto_measure_thickening_of_isClosed
        ⟨1, one_pos, (hK.isBounded.thickening (δ := 1)).measure_lt_top.ne⟩ hKclosed
    have hmJ : J * (m : ℝ≥0∞) ≠ ∞ := (ENNReal.mul_lt_top hJ.lt_top (ENNReal.natCast_lt_top m)).ne
    have hLimit := ENNReal.Tendsto.const_mul (a := J * (m : ℝ≥0∞)) hThick (Or.inr hmJ)
    have hBound (r : ℝ) (hr : 0 < r) :
        κ (F ∩ B) ≤ (J * (m : ℝ≥0∞)) * ν (thickening r K) := by
      obtain ⟨N, U, W, hU, hSub, hW, hFCover, hMult⟩ := hCovers F hF r hr
      calc
        _ ≤ κ (⋃ i, W i) := measure_mono hFCover
        _ ≤ ∑ i, κ (W i) := (measure_iUnion_le W).trans_eq (tsum_fintype _)
        _ ≤ ∑ i, J * ν (U i) := Finset.sum_le_sum (fun i _ => hW i)
        _ = J * (∑ i, ν (U i)) := (Finset.mul_sum _ _ _).symm
        _ ≤ J * ((m : ℝ≥0∞) * ν (thickening r K)) :=
          mul_le_mul_right (sum_measure_le_of_bounded_cover ν U hU
            isOpen_thickening.measurableSet hSub m hMult) J
        _ = _ := by rw [mul_assoc]
    have hMass : κ (F ∩ B) ≤ (J * (m : ℝ≥0∞)) * ν K :=
      ge_of_tendsto hLimit ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0 from self_mem_nhdsWithin).mono
        fun r hr => hBound r hr)
    rw [Measure.restrict_apply hF.measurableSet, _root_.smul_apply,
      Measure.map_apply hh hF.measurableSet, Measure.restrict_apply (hh hF.measurableSet), smul_eq_mul]
    simpa only [K, inter_comm] using hMass
  refine Measure.le_iff.mpr (fun S hS => ?_)
  rw [hS.measure_eq_iSup_isClosed_of_ne_top (μ := κ.restrict B) (measure_ne_top _ S)]
  exact iSup_le fun F => iSup_le fun hFS => iSup_le fun hF => (hClosed F hF).trans (measure_mono hFS)

end Measures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local injective projected maps with bounded determinants give the
measure comparisons in the cover criterion. -/
theorem restrict_absolutelyContinuous_of_local_transverse_covers
    (ν : Measure E) [IsAddHaarMeasure ν] {A B : Set E}
    (hA : IsCompact A) (hB : IsCompact B) [(ν.restrict B).WeaklyRegular]
    {h : E → E} (hh : Measurable h) (hCont : ContinuousOn h A) (J : ℝ) (m : ℕ)
    (hCovers : ∀ F : Set E, IsClosed F → ∀ r > 0,
      ∃ (N : ℕ) (U : Fin N → Set E) (f : Fin N → E → E) (D : Fin N → E → E →L[ℝ] E),
        (∀ i, MeasurableSet (U i)) ∧
        (∀ i, U i ⊆ thickening r (A ∩ h ⁻¹' F)) ∧
        (∀ i, InjOn (f i) (U i)) ∧
        (∀ i, ∀ u ∈ U i, HasFDerivWithinAt (f i) (D i u) (U i) u) ∧
        (∀ i, ∀ u ∈ U i, |LinearMap.det (D i u : E →ₗ[ℝ] E)| ≤ J) ∧
        F ∩ B ⊆ ⋃ i, f i '' U i ∧
        (∀ x, {i ∈ (Finset.univ : Finset (Fin N)) | x ∈ U i}.card ≤ m)) :
    ν.restrict B ≪ (ν.restrict A).map h := by
  have hDom := restrict_le_map_of_local_holonomy_covers ν ν hA hB hh hCont
    (ENNReal.ofReal J) ENNReal.ofReal_ne_top m (fun F hF r hr => ?_)
  · exact hDom.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  obtain ⟨N, U, f, D, hU, hSub, hInj, hD, hJac, hF, hMult⟩ := hCovers F hF r hr
  refine ⟨N, U, fun i => f i '' U i, hU, hSub, fun i => ?_, hF, hMult⟩
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image ν (hU i) (hD i) (hInj i), ← setLIntegral_const]
  exact setLIntegral_mono' (hU i) fun u hu => ENNReal.ofReal_le_ofReal (hJac i u hu)

end RenormalisationCLT.Pesin
