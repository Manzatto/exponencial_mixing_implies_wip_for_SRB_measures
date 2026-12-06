import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyLeafDimension
import RenormalisationCLT.Pesin.UnstableHolonomyCompactGlue
import RenormalisationCLT.Pesin.UnstableHolonomyWindowMeasure

/-! Local subordination on closed windows inside a family of unstable plaques. -/

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ β : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds) {z : M}

/-- Restricting a plaque to a closed horizontal window preserves its
intrinsic neighborhood property at points in the open horizontal window. -/
theorem LyapunovCharts.isIntrinsicNhd_inter_horizontal_window
    (L : ImmersedLeaf I M β) {V W : Set (Eu du)} (hV : IsOpen V) (hVW : V ⊆ W) {S : Set M}
    (hTarget : L.center ∈ (C.chart z).target)
    (hInside : ((C.chart z).symm L.center).1 ∈ V)
    (hNhd : L.IsIntrinsicNhd S) :
    L.IsIntrinsicNhd (S ∩ {x | ((C.chart z).symm x).1 ∈ W}) := by
  let U := (C.chart z).target ∩ (C.chart z).symm ⁻¹' (V ×ˢ (univ : Set (Eu ds)))
  have hU : IsOpen U := (C.chart z).isOpen_inter_preimage_symm (hV.prod isOpen_univ)
  obtain ⟨s, hs, hSub⟩ := L.isIntrinsicNhd_inter_open hNhd hU ⟨hTarget, hInside, mem_univ _⟩
  exact ⟨s, hs, fun x hx => ⟨(hSub hx).1, hVW (hSub hx).2.2.1⟩⟩

/-- A closed horizontal window in a plaque family has subordinate fibers
and absolutely continuous horizontal reference measures, provided the full
plaques are locally subordinate. -/
theorem LyapunovCharts.ae_window_local_condition
    (hz : z ∈ C.reg) {ρ : Measure M} (hρ : ρ ≪ (μH[((du + ds : ℕ) : ℝ)] : Measure M))
    (L : M → ImmersedLeaf I M β) (hL : ∀ᵐ x ∂ρ, IsUnstableLeaf I M T x (L x))
    {A : Type*} [MeasurableSpace A] {W : Set (Eu du)} (hW : IsCompact W)
    (hFrontier : volume (frontier W) = 0)
    (φ : A × Eu du → M) (hφ : Measurable φ)
    (Q : Set M) (hQ : MeasurableSet Q)
    (hQIn : Q ⊆ C.chart z '' (ball 0 (C.rad z) ∩ (W ×ˢ (univ : Set (Eu ds)))))
    (S : A → Set M)
    (hSlice : ∀ a, (fun u => φ (a, u)) '' W = S a ∩ {x | ((C.chart z).symm x).1 ∈ W})
    (hGraph : ∀ a, ∀ u ∈ W, ∃ v : Eu ds,
      (u, v) ∈ ball 0 (C.rad z) ∧ C.chart z (u, v) = φ (a, u))
    (hLip : ∀ a, ∃ K : ℝ≥0, LipschitzOnWith K (fun u => φ (a, u)) W)
    (hWide : ∀ᵐ x ∂ρ.restrict Q, ∀ (a : A) (b : W), φ (a, b) = x →
      S a ⊆ globalUnstable T x ∧ (L x).IsIntrinsicNhd (S a)) :
    ∀ᵐ x ∂ρ.restrict Q, ∀ (a : A) (b : W), φ (a, b) = x →
      range (fun u : W => φ (a, u)) ⊆ globalUnstable T x ∧
      (L x).IsIntrinsicNhd (range (fun u : W => φ (a, u))) ∧
      (windowProbability volume W).map (fun u : W => φ (a, u)) ≪ (L x).volume := by
  have hNull : volume (W \ interior W) = 0 := by
    simpa only [frontier, hW.isClosed.closure_eq] using hFrontier
  have hInner := C.ae_read_fst_mem_of_horizontal_diff_null hz hρ hNull hQ hQIn
  have hLeaf : ∀ᵐ x ∂ρ.restrict Q, IsUnstableLeaf I M T x (L x) :=
    Measure.restrict_le_self.absolutelyContinuous.ae_le hL
  filter_upwards [hWide, hLeaf, hInner, ae_restrict_mem hQ] with x hx hLx hxInner hxQ
  intro a b hb
  obtain ⟨hGlobal, hNhd⟩ := hx a b hb
  obtain ⟨p, hp, hpEq⟩ := hQIn hxQ
  have hTarget : x ∈ (C.chart z).target := hpEq ▸
    (C.chart z).map_source (C.ball_subset_source z hz hp.1)
  have hCenter : (L x).center = x := hLx.1
  have hWhole : (L x).IsIntrinsicNhd ((fun u => φ (a, u)) '' W) := by
    rw [hSlice a]
    exact C.isIntrinsicNhd_inter_horizontal_window (L x) isOpen_interior interior_subset
      (by rwa [hCenter]) (by rwa [hCenter]) hNhd
  have hIncl : (fun u => φ (a, u)) '' W ⊆ globalUnstable T x := by
    rw [hSlice a]
    exact inter_subset_left.trans hGlobal
  have hRange : range (fun u : W => φ (a, u)) = (fun u => φ (a, u)) '' W := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  rw [hRange]
  refine ⟨hIncl, hWhole, ?_⟩
  obtain ⟨K, hK⟩ := hLip a
  have hDim := leaf_dim_le_of_intrinsicNhd_horizontal_image (L x) hK hWhole
  have hφa : Measurable (fun u => φ (a, u)) := hφ.comp measurable_prodMk_left
  have hMaps : MapsTo (fun u => φ (a, u)) W (range (L x).param) := by
    rw [hLx.2]
    intro u hu
    exact hIncl ⟨u, hu, rfl⟩
  exact (map_windowProbability_absolutelyContinuous volume hW.isClosed.measurableSet hφa).trans
    (C.map_horizontalVolume_absolutelyContinuous_leafVolume hz (L x) hDim hφa hMaps (hGraph a))

end RenormalisationCLT.Pesin.Maldonado
