import RenormalisationCLT.Pesin.PlaqueDisintegration

/-! Transverse absolute continuity on a varying compact family of sections. -/

open Set MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin

/-- To compare ambient product volume with plaque parameters, it suffices
to compare the transverse measure on the occupied part of each slice. -/
theorem absolutelyContinuous_restrict_prod_map_of_transverse
    {A U V : Type*} [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace V]
    (θ : Measure A) (ν : Measure U) (κ : Measure V)
    [SFinite θ] [SFinite ν] [SFinite κ]
    {H : A × U → V} (hH : Measurable H) {E : Set (U × V)} (hE : MeasurableSet E)
    (hTransverse : ∀ᵐ u ∂ν, κ.restrict ((Prod.mk u) ⁻¹' E) ≪ θ.map (fun a => H (a, u))) :
    (ν.prod κ).restrict E ≪ (θ.prod ν).map (fun p => (p.2, H p)) := by
  let F := fun p : A × U => (p.2, H p)
  have hF : Measurable F := measurable_snd.prodMk hH
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h
  rw [Measure.map_apply hF hs, Measure.prod_apply_symm (hF hs)] at h
  have hSections := (lintegral_eq_zero_iff
    (measurable_measure_prodMk_right (μ := θ) (hF hs))).1 h
  rw [Measure.restrict_apply hs, Measure.prod_apply (hs.inter hE)]
  apply (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hs.inter hE))).2
  filter_upwards [hSections, hTransverse] with u hZero hAC
  have hu : Measurable (fun a : A => H (a, u)) := hH.comp measurable_prodMk_right
  have hTest := measurable_prodMk_left (x := u) hs
  have hNull : (θ.map (fun a => H (a, u))) ((Prod.mk u) ⁻¹' s) = 0 := by
    rw [Measure.map_apply hu hTest]
    exact hZero
  have hRestr := hAC hNull
  rw [Measure.restrict_apply hTest] at hRestr
  exact hRestr

end RenormalisationCLT.Pesin
