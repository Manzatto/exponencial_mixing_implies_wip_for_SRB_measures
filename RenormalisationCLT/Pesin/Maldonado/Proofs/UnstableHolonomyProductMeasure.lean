import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyAmbientNull
import RenormalisationCLT.Pesin.UnstableHolonomyVariableSections

/-! Domination of Riemannian volume by product measures on plaque charts. -/

open Set MeasureTheory MeasureTheory.Measure Metric Manifold Bundle
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable.Charts

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {du ds : ℕ}

/-- Absolute continuity on the occupied portions of the transverse slices
gives a product reference that dominates Riemannian volume on the whole
affine plaque box. -/
theorem exists_affine_plaque_product_domination
    {A : Type*} [MeasurableSpace A] (θ : Measure A) [SFinite θ]
    (c x : M) (L : Coord du ds ≃L[ℝ] E)
    {U : Set (Eu du)} (_hU : MeasurableSet U)
    {K : Set (Coord du ds)} (hK : MeasurableSet K) (hKU : K ⊆ U ×ˢ univ)
    (hSrc : K ⊆ (affineChart I c x L).source)
    {H : A × Eu du → Eu ds} (hH : Measurable H)
    (hSlice : ∀ᵐ u ∂((volume : Measure (Eu du)).restrict U),
      (volume : Measure (Eu ds)).restrict ((Prod.mk u) ⁻¹' K) ≪ θ.map (fun a => H (a, u))) :
    ∃ φ : A × Eu du → M, Measurable φ ∧
      (∀ p, (p.2, H p) ∈ (affineChart I c x L).source → φ p = affineChart I c x L (p.2, H p)) ∧
      (μH[(Module.finrank ℝ E : ℝ)]).restrict ((affineChart I c x L) '' K) ≪
        (θ.prod ((volume : Measure (Eu du)).restrict U)).map φ := by
  classical
  let ν := (volume : Measure (Eu du)).restrict U
  let κ := (volume : Measure (Eu ds))
  let e := affineChart I c x L
  let G (p : A × Eu du) : Coord du ds := (p.2, H p)
  have hG : Measurable G := measurable_snd.prodMk hH
  let F := e.source.piecewise e (fun _ => x)
  have hF : Measurable F :=
    ContinuousOn.measurable_piecewise e.continuousOn continuous_const.continuousOn e.open_source.measurableSet
  have hEq (v : Coord du ds) (hv : v ∈ e.source) : F v = e v := piecewise_eq_of_mem _ _ _ hv
  have hCoord := absolutelyContinuous_restrict_prod_map_of_transverse θ ν κ hH hK hSlice
  have hProd : ν.prod κ = ((volume : Measure (Eu du)).prod κ).restrict (U ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  refine ⟨F ∘ G, hF.comp hG, fun p hp => hEq _ hp, ?_⟩
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hsNull
  rw [Measure.map_apply (hF.comp hG) hs] at hsNull
  have hCNull : ((θ.prod ν).map G) (F ⁻¹' s) = 0 := by
    rw [Measure.map_apply hG (hF hs)]
    exact hsNull
  have hNull := hCoord hCNull
  rw [Measure.restrict_apply (hF hs), hProd, Measure.restrict_apply ((hF hs).inter hK)] at hNull
  have hSubset : F ⁻¹' s ∩ K ⊆ U ×ˢ univ := fun p hp => hKU hp.2
  rw [inter_eq_left.mpr hSubset] at hNull
  have hImage : e '' (F ⁻¹' s ∩ K) = s ∩ e '' K := by
    ext y
    constructor
    · rintro ⟨p, ⟨hp, hk⟩, rfl⟩
      rw [mem_preimage, hEq _ (hSrc hk)] at hp
      exact ⟨hp, mem_image_of_mem _ hk⟩
    · rintro ⟨hy, ⟨q, hq, rfl⟩⟩
      exact ⟨q, ⟨by rw [mem_preimage, hEq _ (hSrc hq)]; exact hy, hq⟩, rfl⟩
  rw [Measure.restrict_apply hs, ← hImage]
  exact hausdorffMeasure_affineChart_image_eq_zero_of_prod_volume_null c x L ((hF hs).inter hK)
    (inter_subset_right.trans hSrc) hNull

end RenormalisationCLT.Pesin.Maldonado
