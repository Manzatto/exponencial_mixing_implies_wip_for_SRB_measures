import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesIndex

/-! In one good box, a choice of plaque centers has jointly Borel graph positions. -/

open Function MeasureTheory Metric Set

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [StandardBorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ ξ r l τ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {i : Fin B.N}

/-- The Borel coordinates of a good box agree with its graph expressions.
The chosen plaque centers need no measurability. Their graph positions
inherit measurability from the Borel plaque index. -/
theorem exists_measurable_seed_graph
    (hξ : 0 < ξ) (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hU : MeasurableSet (B.plaqueUnion C ξ r l τ i))
    {idx : B.plaqueUnion C ξ r l τ i → M} (hIdx : Measurable idx)
    (hLabels : range idx = B.transversal C ξ r l τ i)
    (hFiber : ∀ y ∈ B.plaqueCenters C ξ r l τ i, ∀ t ∈
      B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i y,
        Subtype.val '' (idx ⁻¹' {t}) = B.plaqueOf C ξ r τ i y)
    (g : M → Eu du → Eu ds)
    (hGraphs : ∀ y ∈ B.plaqueCenters C ξ r l τ i,
      (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i y = hGraph (B.c i) ξ (g y)) :
    let A := range idx
    let D := {p : A × Eu du | p.2 ∈ chartCube (B.c i).1 ξ}
    MeasurableSet A ∧ MeasurableSet D ∧
    ∃ z : A → M,
      (∀ a, z a ∈ B.plaqueCenters C ξ r l τ i ∧
        a.val ∈ B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i (z a)) ∧
      Measurable (fun p : D => (p.val.2, g (z p.val.1) p.val.2)) ∧
      MeasurableEmbedding (fun p : D => C.chart (B.z i) (p.val.2, g (z p.val.1) p.val.2)) ∧
      (∀ p : D, (p.val.2, g (z p.val.1) p.val.2) ∈ B.hat ξ r i) ∧
      (∀ a : A, (fun u => C.chart (B.z i) (u, g (z a) u)) '' chartCube (B.c i).1 ξ =
        B.plaqueOf C ξ r τ i (z a)) := by
  classical
  let A := range idx
  let D := {p : A × Eu du | p.2 ∈ chartCube (B.c i).1 ξ}
  let S := B.transversal C ξ r l τ i ×ˢ chartCube (B.c i).1 ξ
  obtain ⟨φ, hRange, hS, hEmb, hφ⟩ := exists_measurable_plaque_param hSrc hU hIdx hLabels hFiber
    (fun y hy => ⟨g y, hGraphs y hy⟩)
  have hAy : MeasurableSet A := by
    rw [show A = (fun x => (x, (B.c i).1)) ⁻¹' S by
      ext y
      change y ∈ range idx ↔ y ∈ B.transversal C ξ r l τ i ∧ (B.c i).1 ∈ chartCube (B.c i).1 ξ
      rw [hLabels]
      simp only [mem_chartCube_self _ hξ, and_true]]
    exact (measurable_id.prodMk measurable_const) hS
  have hD : MeasurableSet D := measurable_snd (isOpen_chartCube _ _).measurableSet
  have hTarget : B.box C ξ r i ⊆ (C.chart (B.z i)).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (C.chart (B.z i)).map_source (hSrc hp)
  have hChoose (a : A) : ∃ y ∈ B.plaqueCenters C ξ r l τ i,
      a.val ∈ B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i y := by
    have ht : a.val ∈ B.transversal C ξ r l τ i := hLabels ▸ a.property
    obtain ⟨htV, htU⟩ := ht
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp htU
    have htB : a.val ∈ B.box C ξ r i := by
      obtain ⟨p, hp, he⟩ := htV
      exact ⟨p, hp.1, he⟩
    exact ⟨z, hz, htV, h, htB⟩
  choose z hz ht using hChoose
  let incl (p : D) : S := ⟨(p.val.1.val, p.val.2), ⟨hLabels ▸ p.val.1.property, p.property⟩⟩
  have hUnderlying : Measurable (fun p : A × Eu du => (p.1.val, p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hInclMeas : Measurable incl :=
    (hUnderlying.comp measurable_subtype_coe).subtype_mk
  have hInclInj : Injective incl := by
    intro p q h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun t : M × Eu du => t.1) he))
      (congrArg (fun t : M × Eu du => t.2) he))
  let : StandardBorelSpace A := hAy.standardBorel
  let : StandardBorelSpace D := hD.standardBorel
  have hIncl : MeasurableEmbedding incl := hInclMeas.measurableEmbedding hInclInj
  have hφPt (p : D) : φ (incl p) ∈ B.plaqueOf C ξ r τ i (z p.val.1) := by
    rw [← hFiber _ (hz _) _ (ht _)]
    exact ⟨⟨φ (incl p), hRange ▸ mem_range_self _⟩, (hφ (incl p)).1, rfl⟩
  have hP (p : D) : (C.chart (B.z i)).symm (φ (incl p)) = (p.val.2, g (z p.val.1) p.val.2) := by
    have hPt : (C.chart (B.z i)).symm (φ (incl p)) ∈ hGraph (B.c i) ξ (g (z p.val.1)) :=
      hGraphs _ (hz _) ▸ mem_image_of_mem _ (hφPt p)
    apply Prod.ext (hφ (incl p)).2
    rw [← (hφ (incl p)).2]
    exact hPt.2
  have hPoint (p : D) : C.chart (B.z i) (p.val.2, g (z p.val.1) p.val.2) = φ (incl p) := by
    rw [← hP p]
    exact (C.chart (B.z i)).right_inv (hTarget (hφPt p).2)
  have hBox : range (φ ∘ incl) ⊆ B.box C ξ r i := by
    rintro _ ⟨p, rfl⟩
    exact (hφPt p).2
  have hCoords := measurable_chart_coordinates hSrc (hEmb.measurable.comp hInclMeas) hBox
  have hHat (p : D) : (p.val.2, g (z p.val.1) p.val.2) ∈ B.hat ξ r i := by
    obtain ⟨q, hq, he⟩ := (hφPt p).2
    rw [← hP p, ← he, (C.chart (B.z i)).left_inv (hSrc hq)]
    exact hq
  refine ⟨hAy, hD, z, fun a => ⟨hz a, ht a⟩, ?_, ?_, hHat, ?_⟩
  · convert hCoords using 1
    funext p
    exact (hP p).symm
  · have hEq : (fun p : D => C.chart (B.z i) (p.val.2, g (z p.val.1) p.val.2)) = φ ∘ incl :=
      funext hPoint
    rw [hEq]
    exact hEmb.comp hIncl
  · intro a
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      let p : D := ⟨(a, u), hu⟩
      change C.chart (B.z i) (p.val.2, g (z p.val.1) p.val.2) ∈ B.plaqueOf C ξ r τ i (z p.val.1)
      rw [hPoint p]
      exact hφPt p
    · intro hy
      have hy' : (C.chart (B.z i)).symm y ∈ hGraph (B.c i) ξ (g (z a)) :=
        hGraphs _ (hz _) ▸ mem_image_of_mem _ hy
      let v := (C.chart (B.z i)).symm y
      refine ⟨v.1, hy'.1, ?_⟩
      change C.chart (B.z i) (v.1, g (z a) v.1) = y
      rw [show (v.1, g (z a) v.1) = v from Prod.ext rfl hy'.2.symm]
      exact (C.chart (B.z i)).right_inv (hTarget hy.2)

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
