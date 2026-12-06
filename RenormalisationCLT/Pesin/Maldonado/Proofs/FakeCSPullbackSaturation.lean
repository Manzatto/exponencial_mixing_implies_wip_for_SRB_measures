import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponents

/-! Saturated sets used when applying (P8) to the fake foliation. -/

open Set MeasureTheory

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {C : LyapunovCharts T μ lam δ du ds}
  {B Bb : BoxFamily M du ds} {τ ε D γ ξ r ξb rb lb : ℝ}
  {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)} {Good : Set M}

theorem fakeCSLeaves_pairwiseDisjoint (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb)
    (hGU : Good ⊆ B.pullbackSet C Bb ξ r ξb rb n j Ij) :
    ((B.fakeCSLeaf C Bb ξ r ξb rb n j Ij) '' Good).PairwiseDisjoint id := by
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
  have hCC : connectedComponentIn U x = connectedComponentIn U y :=
    (connectedComponentIn_eq hz.1).trans (connectedComponentIn_eq hz'.1).symm
  have hyx : y ∈ connectedComponentIn U x := hCC.symm ▸ mem_connectedComponentIn (hGU hy)
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hGU hx).2
  have hyi := component_mapsTo_box hBb (hGU hx) hxi hyx
  rw [fakeCSLeaf_eq_component_inter_preimage_vertLeaf hBb hi hxi] at hz
  rw [fakeCSLeaf_eq_component_inter_preimage_vertLeaf hBb hi hyi] at hz'
  rw [fakeCSLeaf_eq_component_inter_preimage_vertLeaf hBb hi hxi,
    fakeCSLeaf_eq_component_inter_preimage_vertLeaf hBb hi hyi, hCC]
  have he : ((C.chart (Bb.z i)).symm ((⇑T)^[n] x)).1 =
      ((C.chart (Bb.z i)).symm ((⇑T)^[n] y)).1 := hz.2.2.2.symm.trans hz'.2.2.2
  congr 1
  congr 1
  ext p
  exact ⟨fun hp => ⟨hyi, hp.2.1, hp.2.2.trans he⟩,
    fun hp => ⟨hxi, hp.2.1, hp.2.2.trans he.symm⟩⟩

/-- A good union of components and each of its intersections with a selected
terminal pullback are unions of entire fake leaves. -/
theorem fakeCS_saturated_pullbacks (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb)
    (hGU : Good ⊆ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    (hSat : ∀ x ∈ Good, connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x ⊆ Good) :
    let L := B.fakeCSLeaf C Bb ξ r ξb rb n j Ij
    Good = ⋃₀ (L '' Good) ∧
    ∀ i ∈ Ij, ∃ 𝓛' ⊆ L '' Good, (Good ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i) = ⋃₀ 𝓛' := by
  let L := B.fakeCSLeaf C Bb ξ r ξb rb n j Ij
  have hSelf (x : M) (hx : x ∈ Good) : x ∈ L x := by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hGU hx).2
    exact ⟨mem_connectedComponentIn (hGU hx), mem_iUnion₂.mpr ⟨i, hi, hxi, hxi, rfl⟩⟩
  constructor
  · ext x
    constructor
    · exact fun hx => mem_sUnion.mpr ⟨L x, mem_image_of_mem _ hx, hSelf x hx⟩
    · rintro hx
      obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := mem_sUnion.mp hx
      exact hSat y hy hxy.1
  · intro i hi
    let S := Good ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i
    refine ⟨L '' S, image_mono inter_subset_left, ?_⟩
    ext x
    constructor
    · exact fun hx => mem_sUnion.mpr ⟨L x, mem_image_of_mem _ hx, hSelf x hx.1⟩
    · rintro hx
      obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := mem_sUnion.mp hx
      exact ⟨hSat y hy.1 hxy.1, component_mapsTo_box hBb (hGU hy.1) hy.2 hxy.1⟩

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
