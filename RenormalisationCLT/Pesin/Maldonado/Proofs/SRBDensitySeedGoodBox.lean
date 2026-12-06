import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedFromPlaques
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesIndex

/-! Extract an increasing subordinate partition from one geometric good box. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [CompactSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsFiniteMeasure μ]
  {du ds : ℕ} {lam δ γ κ τ ρ ξ r l : ℝ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}
  {B : BoxFamily M du ds} {i : Fin B.N}

/-- A full horizontal graph inside a narrow box fits into the small
unstable chart at its plaque center. -/
theorem plaqueOf_subset_small_localUnstable
    (hτ : 0 < τ) (hξ : 0 < ξ) (hρ : 0 ≤ ρ) (hWidth : 4 * ξ ≤ ρ * τ)
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hSmall : ∀ a ∈ chartCube (B.c i).1 ξ, ‖a‖ < τ / 2)
    {y : M} (hy : y ∈ C.pesinSet τ)
    {g : Eu du → Eu ds} (hg : PlaqueChartData C B ξ r τ i y g) :
    B.plaqueOf C ξ r τ i y ⊆ C.localUnstable y (ρ * C.rad y) := by
  obtain ⟨P⟩ := hg.transport
  obtain ⟨a₀, ha₀, hAt⟩ := hg.center
  let d := Real.sqrt (du + 1)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hCube : chartCube (B.c i).1 ξ = euclideanCube (B.c i).1 (ξ / d) := by
    simp only [chartCube, d, Fintype.card_fin]
  have hdEq : Real.sqrt (du + 1) = d := rfl
  have hRead := rectangular_graph_subset_small_localUnstable hτ (div_pos hξ hd) hy P
    (hCube ▸ ha₀) hAt (hCube ▸ hSmall)
  have hRead' : (fun a => C.chart (B.z i) (a, g a)) '' chartCube (B.c i).1 ξ ⊆
      C.localUnstable y (4 * ξ) := by
    simpa only [hCube, hdEq, show 4 * d * (ξ / d) = 4 * ξ by field_simp] using hRead
  intro w hwL
  have hyTarget : w ∈ (C.chart (B.z i)).target := by
    obtain ⟨p, hp, rfl⟩ := hwL.2
    exact (C.chart (B.z i)).map_source (hSrc hp)
  have hCoord : (C.chart (B.z i)).symm w ∈ hGraph (B.c i) ξ g :=
    hg.graph ▸ mem_image_of_mem _ hwL
  let v := (C.chart (B.z i)).symm w
  have hv : (v.1, g v.1) = v := Prod.ext rfl hCoord.2.symm
  have hImage : w ∈ (fun a => C.chart (B.z i) (a, g a)) '' chartCube (B.c i).1 ξ :=
    ⟨v.1, hCoord.1, (congrArg (C.chart (B.z i)) hv).trans ((C.chart (B.z i)).right_inv hyTarget)⟩
  obtain ⟨p, hp, rfl⟩ := hRead' hImage
  exact ⟨p, ⟨hp.1, hp.2.trans_le (hWidth.trans (mul_le_mul_of_nonneg_left hy.2 hρ))⟩, rfl⟩

/-- The Borel transversal index and the complete graphs in one sufficiently
small good box provide the local plaque input of the SRB seed construction. -/
theorem exists_backwardJoin_of_goodBox
    (herg : Ergodic T μ)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hρ : 0 < ρ) (hρBound : ρ ≤ 5 / 7) (hρSmall : 2 * ρ < τ ^ 2 / 4)
    (hWidth : 4 * ξ ≤ ρ * τ) (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hSmall : ∀ a ∈ chartCube (B.c i).1 ξ, ‖a‖ < τ / 2)
    (hU : MeasurableSet (B.plaqueUnion C ξ r l τ i))
    (hPos : μ (B.plaqueUnion C ξ r l τ i) ≠ 0)
    {idx : B.plaqueUnion C ξ r l τ i → M} (hIdx : Measurable idx)
    (hFiber : ∀ y ∈ B.plaqueCenters C ξ r l τ i, ∀ t ∈
      B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i y,
        Subtype.val '' (idx ⁻¹' {t}) = B.plaqueOf C ξ r τ i y)
    (hGraphs : ∀ y ∈ B.plaqueCenters C ξ r l τ i, ∃ g, PlaqueChartData C B ξ r τ i y g)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ) (hδκ : δ < κ)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    (hMap : ∀ x ∈ C.reg, ∀ q ≤ C.rad x, ∀ n : ℕ,
      (⇑T.toHomeomorph.symm)^[n] '' C.localUnstable x q ⊆
        C.localUnstable ((⇑T.toHomeomorph.symm)^[n] x) (Real.exp (-κ * n) * q))
    (hPair : ∀ z ∈ C.reg, ∀ u ∈ C.localUnstable z (C.rad z),
      ∀ v ∈ C.localUnstable z (C.rad z), ∀ n : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[n] u) ((⇑T.toHomeomorph.symm)^[n] v) ≤
          (C.rad z)⁻¹ ^ 2 * Real.exp (-κ * n) * dist u v) :
    ∃ (P : MeasurablePartition M) (c : M) (s : ℝ),
      let U := B.plaqueUnion C ξ r l τ i
      let J := P.backwardJoin T.toHomeomorph.toMeasurableEquiv
      ball c s ⊆ B.box C ξ r i ∧ μ (U ∩ ball c s) ≠ 0 ∧
      (∀ x, P.index x 0 = true ↔ x ∈ U ∩ ball c s) ∧
      (∀ x, ∀ hx : x ∈ U ∩ ball c s,
        P.atom x = Subtype.val '' (idx ⁻¹' {idx ⟨x, hx.1⟩}) ∩ ball c s) ∧
      (∀ x, ∀ hx : x ∈ U ∩ ball c s,
        (fun n => P.index x (n + 1)) =
          MeasurableSpace.mapNatBool (range idx)
            ⟨idx ⟨x, hx.1⟩, mem_range_self (⟨x, hx.1⟩ : U)⟩) ∧
      (∀ᵐ x ∂μ, J.atom x ⊆ globalUnstable T.toHomeomorph x ∧
        ∃ s > 0, C.localUnstable x s ⊆ J.atom x) ∧
      (∀ᵐ x ∂μ, ∀ ε > 0, ∃ n : ℕ,
        ((⇑T)^[n]) ⁻¹' J.atom ((⇑T)^[n] x) ⊆ ball x ε) ∧
      ∀ ε > 0, δ + ε ≤ κ → ∀ᵐ x ∂μ, ∃ A > 0, ∀ k : ℕ,
        C.localUnstable ((⇑T.toHomeomorph.symm)^[k] x) (A * Real.exp (-(δ + ε) * k)) ⊆
          J.atom ((⇑T.toHomeomorph.symm)^[k] x) := by
  classical
  let U := B.plaqueUnion C ξ r l τ i
  let W := B.box C ξ r i
  let label (x : U) : range idx := ⟨idx x, mem_range_self x⟩
  have hLabel : Measurable label := hIdx.subtype_mk
  have hOpen : IsOpen W := (C.chart (B.z i)).isOpen_image_of_subset_source
    ((isOpen_chartCube _ _).prod (isOpen_chartCube _ _)) hSrc
  have hUW : U ⊆ W := iUnion₂_subset fun _ _ => iUnion_subset fun _ => inter_subset_right
  have hChoose (a : range idx) : ∃ z ∈ B.plaqueCenters C ξ r l τ i,
      a.val ∈ B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i z := by
    obtain ⟨x, hx⟩ := a.property
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp x.property
    obtain ⟨hCross, hxL⟩ := mem_iUnion.mp h
    obtain ⟨t, htL, htV⟩ := hCross
    have hf := hFiber z hz t ⟨htV, htL⟩
    rw [← hf] at hxL
    obtain ⟨y, hy, hyx⟩ := hxL
    have hy' : y = x := Subtype.ext hyx
    exact ⟨z, hz, by simpa only [← hx, ← hy', (show idx y = t from hy)] using
      (show t ∈ B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i z from ⟨htV, htL⟩)⟩
  choose z hz hAz using hChoose
  let L (a : range idx) := B.plaqueOf C ξ r τ i (z a)
  have hExact (a : range idx) : Subtype.val '' (idx ⁻¹' {a.val}) = L a :=
    hFiber (z a) (hz a) a.val (hAz a)
  have hCenter (a : range idx) : ∃ y ∈ C.pesinSet τ,
      L a = C.localUnstable y τ ∩ W ∧ L a ⊆ C.localUnstable y (ρ * C.rad y) := by
    have hy : z a ∈ C.pesinSet τ := (hz a).1.2
    refine ⟨z a, hy, rfl, ?_⟩
    obtain ⟨g, hg⟩ := hGraphs (z a) (hz a)
    exact plaqueOf_subset_small_localUnstable hτ hξ hρ.le hWidth hSrc hSmall hy hg
  have hOwn (x : U) : x.val ∈ L (label x) := by
    rw [← hExact (label x)]
    exact ⟨x, rfl, rfl⟩
  have hCarrier (a : range idx) : L a ⊆ U := by
    intro x hx
    rw [← hExact a] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hRead (a : range idx) (x : U) (hx : x.val ∈ L a) : label x = a := by
    rw [← hExact a] at hx
    obtain ⟨y, hy, he⟩ := hx
    exact Subtype.ext (show idx x = a.val from (Subtype.ext he : y = x) ▸ hy)
  obtain ⟨P, c, s, hW, hSpos, hMark, hAtom, hCode, hJoin⟩ :=
    exists_backwardJoin_of_local_plaques (I := I) C herg hOpen hU hUW hPos L label hLabel
      hOwn hCarrier hRead hτ hρ hρBound hρSmall hCenter hδ hGap hRate hδκ hNorm hBack hMap hPair
  refine ⟨P, c, s, hW, hSpos, hMark, ?_, hCode, hJoin⟩
  intro x hx
  rw [hAtom x hx, ← hExact (label ⟨x, hx.1⟩)]

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
