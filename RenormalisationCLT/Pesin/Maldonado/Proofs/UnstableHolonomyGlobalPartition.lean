import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyChartWindows
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyCompactWindow
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyGoodBoxSubordination
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyGoodBoxesExistence

/-! The subordinate partition for the Riemannian-volume corollary. -/

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

noncomputable section

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [StandardBorelSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
  {lam : ℝ} {du ds : ℕ}

private theorem subordinate_partition_of_countable_compact_windows
    {β : ℝ} (L : M → ImmersedLeaf I M β)
    (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x))
    {J : Type*} [Countable J] (U : J → CompactUnstableWindow T.toHomeomorph μ L du ds)
    (hCover : ∀ᵐ x ∂μ, x ∈ ⋃ j, range (U j).chart) :
    ∃ P, IsSubordinate I T.toHomeomorph μ L P ∧ ∀ᵐ x ∂μ, P.condMeasure μ x ≪ (L x).volume := by
  obtain ⟨x, hx⟩ := hCover.exists
  obtain ⟨j, _⟩ := mem_iUnion.mp hx
  let : Nonempty J := ⟨j⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat J
  let V := U ∘ s
  let θ (n : ℕ) := (volume : Measure (Eu ds)).comap (Subtype.val : (V n).labels → Eu ds)
  let ν (n : ℕ) := windowProbability volume (V n).window
  let : ∀ n, CompactSpace (V n).labels := fun n => isCompact_iff_compactSpace.mp (V n).compact_labels
  let : ∀ n, CompactSpace (V n).window := fun n => isCompact_iff_compactSpace.mp (V n).compact_window
  let : ∀ n, PolishSpace (V n).labels := fun n => (V n).compact_labels.isClosed.polishSpace
  let : ∀ n, StandardBorelSpace (V n).labels := fun _ => inferInstance
  let : ∀ n, Nonempty (V n).labels := fun n => (V n).nonempty_labels.to_subtype
  let : ∀ n, Nonempty (V n).window := fun n =>
    (nonempty_of_measure_ne_zero (V n).window_pos.ne').to_subtype
  let : ∀ n, IsFiniteMeasure (θ n) := fun n => ⟨by
    change ((volume : Measure (Eu ds)).comap (Subtype.val : (V n).labels → Eu ds)) univ < ⊤
    rw [comap_subtype_coe_apply (V n).compact_labels.isClosed.measurableSet, image_univ, Subtype.range_coe]
    exact (V n).compact_labels.measure_lt_top⟩
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n => windowProbability_isProbabilityMeasure volume
    (V n).compact_window.isClosed.measurableSet (V n).window_pos.ne' (V n).compact_window.measure_lt_top.ne
  have hEmb (n : ℕ) : MeasurableEmbedding (V n).chart :=
    ((V n).continuous_chart.measurable).measurableEmbedding (V n).injective_chart
  have hC : ∀ᵐ x ∂μ, x ∈ ⋃ n, range (V n).chart := by
    filter_upwards [hCover] with y hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    obtain ⟨n, rfl⟩ := hs k
    exact mem_iUnion.mpr ⟨n, hk⟩
  exact MeasurablePartition.exists_subordinate_of_compact_product_charts T.toHomeomorph μ L hL θ ν
    (fun n => (V n).chart) hEmb (fun n => isCompact_range (V n).continuous_chart) hC
    (fun n => (V n).dominated) (fun n => (V n).local_condition)

/-- The compact product windows of the good-box covers supply a single
subordinate partition with leaf-volume absolutely continuous conditionals. -/
theorem exists_subordinate_partition_of_goodBox_product_covers
    {β : ℝ} (hβ : β ∈ Ioc 0 1) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C →
      HasFullHolderCharts C.toLocalLyapunovCharts β → 0 < du →
      0 < C.K⁻¹ - δ → 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 / 2 ≤ 1 →
      ∀ γ : ℝ, (4 + 2 * β⁻¹) * δ + 3 * δ < γ → lam / 2 ≤ γ - 2 * δ →
      (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ‖p‖ ≤ ‖p.1‖) →
      (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ∀ q ∈ C.chartUnstable w, ∀ i : ℕ,
        ‖C.bwd w i p - C.bwd w i q‖ ≤ Real.exp (-γ * i) * ‖p - q‖) →
      du + ds = Module.finrank ℝ E → μ ≪ (μH[(Module.finrank ℝ E : ℝ)] : Measure M) →
      ∀ L : M → ImmersedLeaf I M β,
      (∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x) ∧ ∃ K R : ℝ, 0 < R ∧
        ∀ y ∈ (L x).ball R, ∀ n : ℕ,
          dist ((⇑T.toHomeomorph.symm)^[n] x) ((⇑T.toHomeomorph.symm)^[n] y) ≤
            K * Real.exp (-(lam / 2 * n))) →
      ∃ P, IsSubordinate I T.toHomeomorph μ L P ∧ ∀ᵐ x ∂μ, P.condMeasure μ x ≪ (L x).volume := by
  classical
  obtain ⟨δ₁, hδ₁, hProduct⟩ := exists_goodBoxes_with_compact_product_references
    (T := T) (μ := μ) (du := du) (ds := ds) hβ hlam
  obtain ⟨δ₂, hδ₂, hWhole⟩ := exists_goodBox_plaque_subordination (I := I) (M := M) lam hlam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ C hCoherent hCollar hFull hdu hK hBudget γ hγ hRate hCone hBack hDim hμvol L hL
  have hL' : ∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x) := hL.mono fun _ hx => hx.1
  have hBox := hWhole δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ T.toHomeomorph μ du ds C
  let ξMax (τ : ℝ) := if hτ : 0 < τ then (hBox τ hτ).choose else 1
  have hξMax (τ : ℝ) (hτ : 0 < τ) : 0 < ξMax τ := by
    simpa only [ξMax, dite_eq_left hτ] using (hBox τ hτ).choose_spec.1
  have hFactory := hProduct δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ C hCoherent hCollar hFull
    hdu hK hBudget γ hγ hRate hCone hBack ξMax hξMax
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose τ hτ α hα ξ hξ r hr l hl D hD H hH B hData using fun n => hFactory (ε n) (hε n)
  have hGood (n : ℕ) : IsGoodBoxFamily C (τ n) (ε n) (D n) (α n) (l n) (r n) (ξ n) (B n) :=
    (hData n).2.2.1
  let J := Σ n : ℕ, {i : Fin (B n).N // ((B n).centerCore i).Nonempty} × ℕ
  let W (j : J) := chartCubeWindow ((B j.1).c j.2.1.val).1 (ξ j.1) j.2.2
  have hWindows (j : J) : ∃ U : CompactUnstableWindow T.toHomeomorph μ L du ds,
      ∀ w ∈ (B j.1).centerCore j.2.1.val, ∀ x ∈ (B j.1).plaqueOf C (ξ j.1) (r j.1) (τ j.1) j.2.1.val w,
      ((C.chart ((B j.1).z j.2.1.val)).symm x).1 ∈ W j → x ∈ range U.chart := by
    obtain ⟨n, ⟨i, hi⟩, m⟩ := j
    let W₀ := chartCubeWindow ((B n).c i).1 (ξ n) m
    have hW : IsCompact W₀ := isCompact_chartCubeWindow _ (hξ n) m
    obtain ⟨S, φ, Φ, hS, hφ, hφI, hΦ, hφΦ, hDom, hSlice, hReverse, hRead⟩ :=
      (hData n).2.2.2.2 i hW (chartCubeWindow_subset _ (hξ n) m)
        (mem_chartCubeWindow_self _ (hξ n) m)
    have hWide : ∀ᵐ x ∂μ, ∀ w ∈ (B n).centerCore i, x ∈ (B n).plaqueOf C (ξ n) (r n) (τ n) i w →
        (B n).plaqueOf C (ξ n) (r n) (τ n) i w ⊆ globalUnstable T.toHomeomorph x ∧
        (L x).IsIntrinsicNhd ((B n).plaqueOf C (ξ n) (r n) (τ n) i w) := by
      have hWidth : ξ n < (hBox (τ n) (hτ n)).choose := by
        simpa only [ξMax, dite_eq_left (hτ n)] using (hData n).2.1
      filter_upwards [hL] with x hx
      obtain ⟨K, R, hR, hContract⟩ := hx.2
      intro w hw hMem
      exact (hBox (τ n) (hτ n)).choose_spec.2 (hGood n) (hr n) (hData n).1 hWidth
        i w ((hGood n).centerCore_subset i hw) x hMem (L x) hx.1.1 K R hR hContract
    obtain ⟨U, hU⟩ := (hGood n).exists_compactUnstableWindow hDim hμvol L hL' i hi hW
      (volume_chartCubeWindow_pos _ (hξ n) m) (volume_frontier_chartCubeWindow _ _ _)
      φ Φ hS hφ hφI hΦ hφΦ hDom hSlice hReverse hRead hWide
    refine ⟨U, ?_⟩
    intro w hw x hx hReadx
    obtain ⟨a, ha⟩ := hReverse w hw
    rw [hU]
    have hIn : x ∈ range (fun b : W₀ => φ (a, b)) := by rw [ha]; exact ⟨hx, hReadx⟩
    obtain ⟨b, rfl⟩ := hIn
    exact mem_range_self (a, b)
  choose U hU using hWindows
  let X := ⋃ j, range (U j).chart
  have hStage (n : ℕ) : (⋃ i, (B n).plaqueUnion C (ξ n) (r n) (l n) (τ n) i) ⊆ X := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hi
    obtain ⟨hwIn, hw'⟩ := mem_iUnion.mp hw
    obtain ⟨_, hxPlaque⟩ := mem_iUnion.mp hw'
    have hxRead : ((C.chart ((B n).z i)).symm x).1 ∈ chartCube ((B n).c i).1 (ξ n) := by
      obtain ⟨p, hp, rfl⟩ := hxPlaque.2
      rw [(C.chart ((B n).z i)).left_inv (C.ball_subset_source _ ((hGood n).center_mem i).1
        ((hGood n).hat_subset i hp))]
      exact hp.1
    rw [← iUnion_chartCubeWindow _ (hξ n)] at hxRead
    obtain ⟨m, hm⟩ := mem_iUnion.mp hxRead
    let j : J := ⟨n, ⟨i, ⟨w, hwIn.2⟩⟩, m⟩
    exact mem_iUnion.mpr ⟨j, hU j w hwIn.2 x hxPlaque hm⟩
  have hLoss (n : ℕ) : μ.real Xᶜ ≤ 2 * ε n := by
    apply (measureReal_mono (compl_subset_compl.mpr (hStage n))).trans
    exact BoxFamily.measureReal_compl_biUnion_le (hGood n) (hε n).le _ fun i => by
      simpa only [sdiff_eq] using (hGood n).plaques_cover i
  have hLim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hLim' : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLim.const_mul 2
  have hFullCover : ∀ᵐ x ∂μ, x ∈ X := by
    rw [ae_iff]
    change μ Xᶜ = 0
    exact (measureReal_eq_zero_iff (measure_ne_top μ Xᶜ)).mp
      (le_antisymm (ge_of_tendsto hLim' (Eventually.of_forall hLoss))
      ENNReal.toReal_nonneg)
  exact subordinate_partition_of_countable_compact_windows L hL' U hFullCover

end RenormalisationCLT.Pesin.Maldonado
