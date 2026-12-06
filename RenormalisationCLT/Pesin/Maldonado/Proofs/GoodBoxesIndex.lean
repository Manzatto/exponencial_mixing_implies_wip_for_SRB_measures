import RenormalisationCLT.Pesin.Maldonado.GoodBoxesData
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaqueUniqueness
import RenormalisationCLT.Pesin.ProductPlaqueIndex

/-! Measurable transversal indices for complete horizontal plaques in a good box. -/

open Set Metric MeasureTheory Topology Bundle
open scoped Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

namespace BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}
  {i : Fin B.N}

private theorem box_subset_chart_target
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source) :
    B.box C ξ r i ⊆ (C.chart (B.z i)).target := by
  rintro _ ⟨p, hp, rfl⟩
  exact (C.chart (B.z i)).map_source (hSrc hp)

private theorem csTransversal_subset_box : B.csTransversal C ξ r i ⊆ B.box C ξ r i :=
  image_mono fun _ hp => hp.1

/-- A plaque whose box coordinates form a graph is parametrized by that graph. -/
theorem plaqueOf_eq_image_graph {y : M} {g : Eu du → Eu ds}
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hGraph : (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i y = hGraph (B.c i) ξ g) :
    B.plaqueOf C ξ r τ i y = (fun a => C.chart (B.z i) (a, g a)) '' chartCube (B.c i).1 ξ := by
  ext w
  constructor
  · intro hw
    have hq := mem_image_of_mem (C.chart (B.z i)).symm hw
    rw [hGraph] at hq
    refine ⟨((C.chart (B.z i)).symm w).1, hq.1, ?_⟩
    change C.chart (B.z i) (_, g _) = w
    rw [← hq.2, Prod.eta, (C.chart (B.z i)).right_inv (box_subset_chart_target hSrc hw.2)]
  · rintro ⟨a, ha, rfl⟩
    have hq : (a, g a) ∈ (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i y := by
      rw [hGraph]
      exact ⟨ha, rfl⟩
    obtain ⟨w, hw, he⟩ := hq
    change C.chart (B.z i) (a, g a) ∈ B.plaqueOf C ξ r τ i y
    rw [← he, (C.chart (B.z i)).right_inv (box_subset_chart_target hSrc hw.2)]
    exact hw

/-- A complete horizontal plaque in a good box meets the center-stable
transversal in precisely one point. -/
theorem existsUnique_csTransversal_mem_plaqueOf {y : M} {g : Eu du → Eu ds} (hξ : 0 < ξ)
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hIn : ∀ a ∈ chartCube (B.c i).1 ξ, (a, g a) ∈ B.hat ξ r i)
    (hGraph : (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i y = hGraph (B.c i) ξ g) :
    ∃! w, w ∈ B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i y := by
  let a₀ := (B.c i).1
  have ha₀ : a₀ ∈ chartCube (B.c i).1 ξ := mem_chartCube_self _ hξ
  have hL := plaqueOf_eq_image_graph hSrc hGraph
  refine ⟨C.chart (B.z i) (a₀, g a₀), ⟨⟨_, ⟨hIn a₀ ha₀, rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · exact hL.symm ▸ mem_image_of_mem _ ha₀
  · rintro _ ⟨⟨p, hp, rfl⟩, hq⟩
    rw [hL] at hq
    obtain ⟨a, ha, he⟩ := hq
    have he' : (a, g a) = p := (C.chart (B.z i)).injOn (hSrc (hIn a ha)) (hSrc hp.1) he
    have haEq : a = a₀ := (congrArg Prod.fst he').trans hp.2
    rw [← he', haEq]

variable [BorelSpace M]

/-- A measurable parametrization into the box has jointly measurable
coordinates in that box's chart. -/
theorem measurable_chart_coordinates {A : Type*} [MeasurableSpace A] {φ : A → M}
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hφ : Measurable φ) (hBox : range φ ⊆ B.box C ξ r i) :
    Measurable (fun a => (C.chart (B.z i)).symm (φ a)) := by
  have h : Measurable (fun w : B.box C ξ r i => (C.chart (B.z i)).symm w) :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((C.chart (B.z i)).continuousOn_symm.mono (box_subset_chart_target hSrc))).measurable
  exact h.comp (hφ.subtype_mk (h := fun a => hBox (mem_range_self a)))

private theorem measurable_read_on_box (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source) :
    Measurable (fun w : B.box C ξ r i => ((C.chart (B.z i)).symm w).1) :=
  measurable_fst.comp (measurable_chart_coordinates hSrc measurable_subtype_coe (by
    rintro _ ⟨w, rfl⟩
    exact w.property))

private theorem measurableSet_csTransversal
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source) : MeasurableSet (B.csTransversal C ξ r i) := by
  let Q := B.box C ξ r i
  let read (w : Q) := ((C.chart (B.z i)).symm w).1
  have hQ : MeasurableSet Q := ((C.chart (B.z i)).isOpen_image_of_subset_source
    ((isOpen_chartCube _ _).prod (isOpen_chartCube _ _)) hSrc).measurableSet
  have hV : B.csTransversal C ξ r i = (Subtype.val : Q → M) '' (read ⁻¹' {(B.c i).1}) := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨C.chart (B.z i) p, mem_image_of_mem _ hp.1⟩, ?_, rfl⟩
      change ((C.chart (B.z i)).symm (C.chart (B.z i) p)).1 = (B.c i).1
      rw [(C.chart (B.z i)).left_inv (hSrc hp.1)]
      exact hp.2
    · rintro ⟨⟨w, hw⟩, h, rfl⟩
      obtain ⟨p, hp, hpw⟩ := hw
      change ((C.chart (B.z i)).symm w).1 = (B.c i).1 at h
      rw [← hpw, (C.chart (B.z i)).left_inv (hSrc hp)] at h
      exact ⟨p, ⟨hp, h⟩, hpw⟩
  rw [hV]
  exact (MeasurableEmbedding.subtype_coe hQ).measurableSet_image.mpr
    (measurable_read_on_box hSrc (measurableSet_singleton _))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {T' : M ≃ₘ^1⟮I, I⟯ M} {C' : LyapunovCharts T'.toHomeomorph μ lam δ du ds}

/-- Data of the graph through a good center together with the original
coordinates of its plaque. -/
structure PlaqueChartData (C' : LyapunovCharts T'.toHomeomorph μ lam δ du ds)
    (B : BoxFamily M du ds) (ξ r τ : ℝ) (i : Fin B.N) (y : M) (g : Eu du → Eu ds) : Prop where
  transport : Nonempty (UnstablePlaqueInChart C' (B.z i) y τ g)
  inside : ∀ a ∈ chartCube (B.c i).1 ξ, (a, g a) ∈ B.hat ξ r i
  graph : (C'.chart (B.z i)).symm '' B.plaqueOf C' ξ r τ i y = hGraph (B.c i) ξ g
  unique : ∀ p ∈ ball (0 : Coord du ds) (C'.rad (B.z i)), ‖p.1‖ < τ / 2 →
    C'.chart (B.z i) p ∈ C'.localUnstable y (C'.rad y) → p.2 = g p.1
  center : ∃ a₀ ∈ chartCube (B.c i).1 ξ, C'.chart (B.z i) (a₀, g a₀) = y

variable [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [hRiem : IsRiemannianManifold I M] [SecondCountableTopology M] [StandardBorelSpace M]

include hRiem in
/-- The compact core of a good box admits a Borel transversal index whose
fibers are the full unstable plaques. -/
theorem exists_measurable_plaque_index {γ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hx : B.z i ∈ C'.pesinSet τ) (hK : IsCompact (B.centerCore i))
    (hCore : B.centerCore i ⊆ B.goodCenters C' ξ r l τ i)
    (hWidth : τ⁻¹ * (4 * ξ) < τ ^ 2 / 4) (hsmall : B.hat ξ r i ⊆ ball 0 τ)
    (huSmall : ∀ a ∈ chartCube (B.c i).1 ξ, ‖a‖ < τ / 2)
    (hBack : ∀ x ∈ C'.reg, ∀ u ∈ C'.chartUnstable x, ∀ v ∈ C'.chartUnstable x, ∀ n : ℕ,
      ‖C'.bwd x n u - C'.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    (hGraphs : ∀ y ∈ B.plaqueCenters C' ξ r l τ i, ∃ g, PlaqueChartData C' B ξ r τ i y g) :
    let D := B.plaqueUnion C' ξ r l τ i
    ∃ (_hD : MeasurableSet D) (idx : D → M), Measurable idx ∧
      range idx = B.transversal C' ξ r l τ i ∧
      ∀ y ∈ B.plaqueCenters C' ξ r l τ i,
        ∀ t ∈ B.csTransversal C' ξ r i ∩ B.plaqueOf C' ξ r τ i y,
          Subtype.val '' (idx ⁻¹' {t}) = B.plaqueOf C' ξ r τ i y := by
  let K := B.plaqueCenters C' ξ r l τ i
  let Q := B.box C' ξ r i
  let V := B.csTransversal C' ξ r i
  let L := B.plaqueOf C' ξ r τ i
  let c := B.c i
  let d := Real.sqrt (du + 1)
  let ξ' := ξ / d
  let r' := r / Real.sqrt (ds + 1)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hBase : chartCube c.1 ξ = euclideanCube c.1 ξ' := by
    simp only [chartCube, Fintype.card_fin, d, ξ']
  have hHat : B.hat ξ r i = euclideanRectangle c ξ' r' := by
    simp only [hat, boxSet, chartCube, euclideanRectangle, Fintype.card_fin, d, ξ', r', c]
  have hScale (b : ℝ) : b * d * ξ' = b * ξ := by
    dsimp [ξ']
    rw [mul_assoc, mul_div_cancel₀ _ hd.ne']
  have hScale4 : 4 * Real.sqrt (du + 1) * (ξ / d) = 4 * ξ := hScale 4
  have hWidth' : (2 * d) * ξ' ≤ τ ^ 3 / 8 := by
    rw [hScale 2]
    have hh := (inv_mul_lt_iff₀ hτ).mp hWidth
    linarith only [hh, show τ * (τ ^ 2 / 4) = τ ^ 3 / 4 by ring]
  have hSrc := hsmall.trans ((ball_subset_ball hx.2).trans (C'.ball_subset_source _ hx.1))
  have hCompact : IsCompact K := by
    dsimp only [K, plaqueCenters]
    rwa [inter_eq_right.mpr hCore]
  have hQ : MeasurableSet Q := ((C'.chart (B.z i)).isOpen_image_of_subset_source
    ((isOpen_chartCube _ _).prod (isOpen_chartCube _ _)) hSrc).measurableSet
  have hV : MeasurableSet V := measurableSet_csTransversal hSrc
  have hVQ : V ⊆ Q := csTransversal_subset_box
  have hCross (y : M) (hy : y ∈ K) : ∃! t, t ∈ V ∩ L y := by
    obtain ⟨g, h⟩ := hGraphs y hy
    exact existsUnique_csTransversal_mem_plaqueOf hξ hSrc h.inside h.graph
  let R : Set (M × M) := {p | ∀ n : ℕ,
    dist ((⇑T'.toHomeomorph.symm)^[n] p.1) ((⇑T'.toHomeomorph.symm)^[n] p.2) ≤
      (τ⁻¹ * (4 * ξ)) * Real.exp (-(γ - δ) * n)}
  have hR : IsClosed R := Pesin.MeasurablePartition.isClosed_backwardOrbitBand _ _
  have hSmall' : euclideanRectangle c ξ' r' ⊆ ball 0 τ := hHat ▸ hsmall
  have huSmall' : ∀ a ∈ euclideanCube c.1 ξ', ‖a‖ < τ / 2 := hBase ▸ huSmall
  have hGraphIn {y : M} {g : Eu du → Eu ds} (h : PlaqueChartData C' B ξ r τ i y g) :
      ∀ a ∈ euclideanCube c.1 ξ', (a, g a) ∈ euclideanRectangle c ξ' r' := hBase ▸ hHat ▸ h.inside
  have hRelation (y : M) (hy : y ∈ K) : L y = {w ∈ Q | (y, w) ∈ R} := by
    obtain ⟨g, h⟩ := hGraphs y hy
    obtain ⟨a₀, ha₀, hCenter⟩ := h.center
    obtain ⟨W⟩ := h.transport
    have hy' : y ∈ C'.pesinSet τ := hy.1.2
    ext w
    change (w ∈ C'.localUnstable y τ ∧ w ∈ Q) ↔ w ∈ Q ∧ (y, w) ∈ R
    by_cases hw : w ∈ Q
    · have hQRec : w ∈ C'.chart (B.z i) '' euclideanRectangle c ξ' r' := by
        rwa [← hHat]
      have hStep := rectangular_plaque_mem_iff_backward_dist_le (I := I) hτ (div_pos hξ hd)
        hδ hGap hRate hx hy' W (hBack y hy'.1) (by rw [hScale 4]; exact hWidth)
        hSmall' huSmall' (hGraphIn h) h.unique (hBase ▸ ha₀) hCenter hQRec
      rw [and_iff_left hw, and_iff_right hw]
      simpa only [R, mem_ofPred_eq, dist_comm, hScale4] using hStep
    · simp only [hw, and_false, false_and]
  have hDisj (y : M) (hy : y ∈ K) (y' : M) (hy' : y' ∈ K) : L y = L y' ∨ Disjoint (L y) (L y') := by
    obtain ⟨g, h⟩ := hGraphs y hy
    obtain ⟨g', h'⟩ := hGraphs y' hy'
    obtain ⟨W⟩ := h.transport
    obtain ⟨W'⟩ := h'.transport
    have hh := rectangular_plaques_eq_or_disjoint (I := I) hτ (div_pos hξ hd) hδ hGap hRate hBack
      hx hy.1.2 hy'.1.2 W W' hWidth' hSmall' huSmall' (hGraphIn h) (hGraphIn h') h.unique h'.unique
    simpa only [L, plaqueOf, box, hHat] using hh
  let D := ⋃ y ∈ K, L y
  have hUnion : B.plaqueUnion C' ξ r l τ i = D := by
    ext w
    simp only [plaqueUnion, D, mem_iUnion]
    constructor
    · rintro ⟨y, hy, _, hw⟩
      exact ⟨y, hy, hw⟩
    · rintro ⟨y, hy, hw⟩
      obtain ⟨t, ht, _⟩ := hCross y hy
      exact ⟨y, hy, ⟨t, ht.2, ht.1⟩, hw⟩
  have hTrans : B.transversal C' ξ r l τ i = V ∩ D := by
    ext w
    constructor
    · rintro ⟨hwV, hwL⟩
      obtain ⟨y, hy, hw⟩ := mem_iUnion₂.mp hwL
      exact ⟨hwV, mem_iUnion₂.mpr ⟨y, hy, hw, hVQ hwV⟩⟩
    · rintro ⟨hwV, hwD⟩
      obtain ⟨y, hy, hw⟩ := mem_iUnion₂.mp hwD
      exact ⟨hwV, mem_iUnion₂.mpr ⟨y, hy, hw.1⟩⟩
  change ∃ (hD : MeasurableSet (B.plaqueUnion C' ξ r l τ i))
      (idx : B.plaqueUnion C' ξ r l τ i → M), Measurable idx ∧ range idx = B.transversal C' ξ r l τ i ∧ _
  rw [hUnion, hTrans]
  exact Pesin.MeasurablePartition.exists_plaqueIndex_eqOn_fibers hCompact hQ hV hR hRelation hVQ hCross hDisj

omit [SecondCountableTopology M] in
/-- Combining the transversal label with the horizontal coordinate gives a
measurable parametrization on the product of the transversal and the full
unstable base of the box. -/
theorem exists_measurable_plaque_param
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hD : MeasurableSet (B.plaqueUnion C ξ r l τ i))
    {idx : B.plaqueUnion C ξ r l τ i → M} (hidx : Measurable idx)
    (hLabels : range idx = B.transversal C ξ r l τ i)
    (hFiber : ∀ y ∈ B.plaqueCenters C ξ r l τ i,
      ∀ t ∈ B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i y,
        Subtype.val '' (idx ⁻¹' {t}) = B.plaqueOf C ξ r τ i y)
    (hGraphs : ∀ y ∈ B.plaqueCenters C ξ r l τ i, ∃ g : Eu du → Eu ds,
      (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i y = hGraph (B.c i) ξ g) :
    let S := B.transversal C ξ r l τ i ×ˢ chartCube (B.c i).1 ξ
    ∃ (φ : S → M) (hRange : range φ = B.plaqueUnion C ξ r l τ i),
      MeasurableSet S ∧ MeasurableEmbedding φ ∧
      ∀ p : S, idx ⟨φ p, hRange ▸ mem_range_self p⟩ = p.1.1 ∧ ((C.chart (B.z i)).symm (φ p)).1 = p.1.2 := by
  let D := B.plaqueUnion C ξ r l τ i
  let S := B.transversal C ξ r l τ i ×ˢ chartCube (B.c i).1 ξ
  let K := B.plaqueCenters C ξ r l τ i
  let V := B.csTransversal C ξ r i
  let L := B.plaqueOf C ξ r τ i
  let read (w : D) := ((C.chart (B.z i)).symm w).1
  have hDmem {w : M} (hw : w ∈ D) : ∃ y ∈ K, (L y ∩ V).Nonempty ∧ w ∈ L y := by
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp hw
    obtain ⟨hc, hL⟩ := mem_iUnion.mp h
    exact ⟨y, hy, hc, hL⟩
  have hMemD {y w : M} (hy : y ∈ K) (ht : (L y ∩ V).Nonempty) (hw : w ∈ L y) : w ∈ D := by
    exact mem_iUnion₂.mpr ⟨y, hy, mem_iUnion.mpr ⟨ht, hw⟩⟩
  have hBox (w : D) : w.1 ∈ B.box C ξ r i := by
    obtain ⟨_, _, _, hw⟩ := hDmem w.property
    exact hw.2
  have hTarget (w : D) : w.1 ∈ (C.chart (B.z i)).target := box_subset_chart_target hSrc (hBox w)
  have hread : Measurable read := (measurable_read_on_box hSrc).comp
    (measurable_subtype_coe.subtype_mk (p := fun w : M => w ∈ B.box C ξ r i) (h := hBox))
  have hFiberMem {y t : M} (hy : y ∈ K) (ht : t ∈ V ∩ L y) (w : D) :
      w.1 ∈ L y ↔ idx w = t := by
    change w.1 ∈ B.plaqueOf C ξ r τ i y ↔ idx w = t
    rw [← hFiber y hy t ht]
    constructor
    · rintro ⟨q, hq, he⟩
      obtain rfl : q = w := Subtype.ext he
      exact hq
    · intro he
      exact ⟨w, he, rfl⟩
  have hCross {w : D} : ∃ y ∈ K, (L y ∩ V).Nonempty ∧ w.1 ∈ L y ∧ idx w ∈ V ∩ L y := by
    obtain ⟨y, hy, hc, hw⟩ := hDmem w.property
    obtain ⟨t, htL, htV⟩ := hc
    have h := (hFiberMem hy ⟨htV, htL⟩ w).mp hw
    exact ⟨y, hy, ⟨t, htL, htV⟩, hw, h.symm ▸ ⟨htV, htL⟩⟩
  have hInj : Function.Injective fun w : D => (idx w, read w) := by
    intro w w' he
    obtain ⟨y, hy, _, hw, ht⟩ := hCross (w := w)
    have hw' := (hFiberMem hy ht w').mpr (congrArg Prod.fst he).symm
    obtain ⟨g, hg⟩ := hGraphs y hy
    have hs := mem_image_of_mem (C.chart (B.z i)).symm hw
    have hs' := mem_image_of_mem (C.chart (B.z i)).symm hw'
    rw [hg] at hs hs'
    have hRead := congrArg Prod.snd he
    have hEq : (C.chart (B.z i)).symm w = (C.chart (B.z i)).symm w' :=
      Prod.ext hRead (hs.2.trans ((congrArg g hRead).trans hs'.2.symm))
    exact Subtype.ext ((C.chart (B.z i)).symm.injOn (hTarget w) (hTarget w') hEq)
  have hS : range (fun w : D => (idx w, read w)) = S := by
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      have ht : idx w ∈ B.transversal C ξ r l τ i := hLabels ▸ mem_range_self w
      obtain ⟨q, hq, he⟩ := hBox w
      refine ⟨ht, ?_⟩
      change ((C.chart (B.z i)).symm w).1 ∈ chartCube (B.c i).1 ξ
      rw [← he, (C.chart (B.z i)).left_inv (hSrc hq)]
      exact hq.1
    · intro hp
      obtain ⟨w, hw⟩ : p.1 ∈ range idx := hLabels.symm ▸ hp.1
      obtain ⟨y, hy, hc, _, ht⟩ := hCross (w := w)
      obtain ⟨g, hg⟩ := hGraphs y hy
      have hh : (p.2, g p.2) ∈ (C.chart (B.z i)).symm '' L y := by
        rw [hg]
        exact ⟨hp.2, rfl⟩
      obtain ⟨v, hv, he⟩ := hh
      let v' : D := ⟨v, hMemD hy hc hv⟩
      exact ⟨v', Prod.ext (((hFiberMem hy ht v').mp hv).trans hw) (congrArg Prod.fst he)⟩
  obtain ⟨S', φ, hS', hφ, hRange, hForward, hInverse⟩ :=
    Pesin.MeasurablePartition.exists_plaqueParam_of_index_and_read hD hidx hread hInj
  have hSet : S' = S := by
    rw [← hS]
    ext p
    constructor
    · intro hp
      obtain ⟨w, _, hCoord⟩ := hInverse ⟨p, hp⟩
      exact ⟨w, hCoord⟩
    · rintro ⟨w, rfl⟩
      exact hForward w
  subst S'
  refine ⟨φ, hRange, hS', hφ, ?_⟩
  intro p
  obtain ⟨w, hw, hCoord⟩ := hInverse p
  have hSub : w = ⟨φ p, hRange ▸ mem_range_self p⟩ := Subtype.ext hw
  exact ⟨by simpa only [hSub] using congrArg Prod.fst hCoord,
    by simpa only [hSub, read] using congrArg Prod.snd hCoord⟩

end BoxFamily

end RenormalisationCLT.Pesin.Maldonado
