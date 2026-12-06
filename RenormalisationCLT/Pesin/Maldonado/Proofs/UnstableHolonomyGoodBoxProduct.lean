import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyCoherent
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyCompactGoodBox
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyProductMeasure

/-! The product reference on a compact window of unstable plaques. -/

open Set Metric Topology MeasureTheory MeasureTheory.Measure Manifold Bundle
open scoped ENNReal ContDiff Manifold

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable.Charts

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] {lam : ℝ} {du ds : ℕ}

/-- Compact windows of small good boxes carry a genuine product reference
which dominates ambient Riemannian volume on the selected plaques. -/
theorem exists_unstable_goodBox_product_reference
    {β : ℝ} (hβ : β ∈ Ioc 0 1) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C →
      HasFullHolderCharts C.toLocalLyapunovCharts β →
      0 < C.K⁻¹ - δ → 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 / 2 ≤ 1 →
      ∀ γ : ℝ, (4 + 2 * β⁻¹) * δ + 3 * δ < γ → lam / 2 ≤ γ - 2 * δ →
      (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ‖p‖ ≤ ‖p.1‖) →
      (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ∀ q ∈ C.chartUnstable w, ∀ i : ℕ,
        ‖C.bwd w i p - C.bwd w i q‖ ≤ Real.exp (-γ * i) * ‖p - q‖) →
      ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Ioo 0 τ₀, ∃ ε₀ > (0 : ℝ),
        ∀ {B : BoxFamily M du ds} {ε D l r ξ α : ℝ},
          IsGoodBoxFamily C τ ε D α l r ξ B → 0 < ξ → 0 < r → r ≤ ξ →
          τ⁻¹ * (τ⁻¹ * (2 * ξ)) ≤ min (τ / 2) (τ ^ 3 / 8) →
          τ⁻¹ * ((2 * τ⁻¹ ^ 2 + 1) * ξ) < ε₀ →
          ∀ (i : Fin B.N) {W : Set (Eu du)}, IsCompact W →
          W ⊆ chartCube (B.c i).1 ξ → (B.c i).1 ∈ W → (∀ a ∈ W, ‖a‖ < τ / 2) →
          W ×ˢ closure (chartCube (B.c i).2 r) ⊆ ball 0 τ →
          (∀ b ∈ ball (B.c i).2 (3 * r), ((B.c i).1, b) ∈ (C.chart (B.z i)).source) →
          (∀ y ∈ B.centerCore i, ∃ g, BoxFamily.PlaqueChartData C B ξ r τ i y g) →
          ∃ (S : Set (Eu ds)) (φ : S × W → M) (Φ : Eu ds × Eu du → M),
            IsCompact S ∧ Continuous φ ∧ Function.Injective φ ∧ Measurable Φ ∧
            (∀ p : S × W, Φ (p.1.val, p.2.val) = φ p) ∧
            (μH[(Module.finrank ℝ E : ℝ)]).restrict (range φ) ≪
              (((volume : Measure (Eu ds)).restrict S).prod ((volume : Measure (Eu du)).restrict W)).map Φ ∧
            (∀ a : S, ∃ w ∈ B.centerCore i, range (fun b : W => φ (a, b)) =
              B.plaqueOf C ξ r τ i w ∩ {y | ((C.chart (B.z i)).symm y).1 ∈ W}) ∧
            (∀ w ∈ B.centerCore i, ∃ a : S, range (fun b : W => φ (a, b)) =
              B.plaqueOf C ξ r τ i w ∩ {y | ((C.chart (B.z i)).symm y).1 ∈ W}) ∧
            ∀ p : S × W, ((C.chart (B.z i)).symm (φ p)).1 = p.2.val := by
  classical
  obtain ⟨δ₀, hδ₀, hHol⟩ := exists_absolutelyContinuous_coherent_unstable_holonomy
    (T := T) (μ := μ) (du := du) (ds := ds) hβ hlam
  refine ⟨δ₀, hδ₀, fun δ hδ C hCoherent hCollar hFull hK hBudget γ hγ hRate hCone hBack => ?_⟩
  have hβ' : 0 < β⁻¹ := inv_pos.mpr hβ.1
  have hGap : 3 * δ ≤ γ :=
    (le_add_of_nonneg_left (mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hβ'.le)) hδ.1.le)).trans hγ.le
  obtain ⟨τ₀, hτ₀, hHol'⟩ := hHol δ hδ C hCoherent hCollar hFull hK hBudget γ hγ hBack
  refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
  obtain ⟨ε₀, hε₀, hAC⟩ := hHol' τ hτ
  refine ⟨ε₀, hε₀, ?_⟩
  intro B ε D l r ξ α hB hξ hr hrξ hSmall hClose i W hW hWSub hBase hSmallH hRect hVSrc hGraph
  let z := B.z i
  let e := C.chart z
  have hz := hB.center_mem i
  let a₀ := (B.c i).1
  let b₀ : W := ⟨a₀, hBase⟩
  obtain ⟨S, hS, g, hg, hGrange, hg₀, hAffp, hAffw⟩ :=
    exists_continuous_compact_goodBoxPlaque_family hB hτ.1 hξ hr hrξ hδ.1.le hGap hRate hSmall
      hCone hBack i hW hWSub hBase hSmallH hRect hGraph
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let coord (p : S × W) : Coord du ds := (p.2.val, g p)
  have hCoord : Continuous coord := (continuous_subtype_val.comp continuous_snd).prodMk hg
  have hSsrc : ∀ p : S × W, coord p ∈ e.source := fun p =>
    C.ball_subset_source _ hz.1 ((ball_subset_ball hz.2) (hRect ⟨p.2.property, hGrange p⟩))
  let φ (p : S × W) := e (coord p)
  have hφ : Continuous φ := e.continuousOn.comp_continuous hCoord hSsrc
  have hSourceBound (a : Eu ds) (ha : a ∈ S) : a ∈ closedBall (B.c i).2 r := by
    have hv := hGrange ((⟨a, ha⟩ : S), b₀)
    rw [hg₀] at hv
    exact closure_minimal ((chartCube_subset_ball _ hr).trans ball_subset_closedBall) isClosed_closedBall hv
  have hLabelUnique {a a' : S} {u : W}
      (he : φ (a, u) = φ (a', u)) : a = a' := by
    obtain ⟨w, hw, hW'⟩ := hAffp a
    obtain ⟨w', hw', hW''⟩ := hAffp a'
    have hwGood := hB.centerCore_subset i hw
    have hwGood' := hB.centerCore_subset i hw'
    have hAux := hW' u
    change φ (a, u) ∈ _ at hAux
    rw [he] at hAux
    have hSame := (hB.plaque_eq_or_disjoint i w hwGood w' hwGood').resolve_right
      (fun hDis => Set.disjoint_left.mp hDis hAux (hW'' u))
    obtain ⟨g', hg'⟩ := hGraph w' hw'
    have hUniq (a : S) (ha : φ (a, b₀) ∈ B.plaqueOf C ξ r τ i w') :
        a.val = g' a₀ := by
      have hIncl : C.localUnstable w' τ ⊆ C.localUnstable w' (C.rad w') :=
        image_mono fun p hp => ⟨hp.1, hp.2.trans_le hwGood'.2.2⟩
      have ha' : φ (a, b₀) ∈ C.localUnstable w' (C.rad w') := hIncl ha.1
      have hu := hg'.unique (coord (a, b₀))
        (ball_subset_ball hz.2 (hRect ⟨hBase, hGrange (a, b₀)⟩)) (hSmallH _ hBase) ha'
      change g (a, b₀) = g' a₀ at hu
      rwa [hg₀] at hu
    apply Subtype.ext
    have hFirst := hW' b₀
    rw [hSame] at hFirst
    exact (hUniq a hFirst).trans (hUniq a' (hW'' b₀)).symm
  have hφI : Function.Injective φ := by
    rintro ⟨a, u⟩ ⟨a', u'⟩ hp
    have he := e.injOn (hSsrc (a, u)) (hSsrc (a', u')) hp
    have hBase' : u = u' := Subtype.ext (congrArg Prod.fst he)
    subst u'
    exact Prod.ext (hLabelUnique hp) rfl
  let G (p : Eu ds × Eu du) : Eu ds :=
    if hp : p ∈ S ×ˢ W then g (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) else 0
  have hG : Measurable G := by
    let P : (S ×ˢ W : Set (Eu ds × Eu du)) → S × W :=
      fun p => (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩)
    have hP : Measurable P := ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
    simpa only [G, P, Function.comp_apply] using
      (Measurable.dite (hg.measurable.comp hP) (g := fun _ => 0) measurable_const
        (hS.isClosed.measurableSet.prod hW.isClosed.measurableSet))
  have hGEq (a : S) (u : W) : G (a.val, u.val) = g (a, u) := dite_eq_left ⟨a.property, u.property⟩
  let K' := range coord
  have hK' : MeasurableSet K' := (isCompact_range hCoord).isClosed.measurableSet
  have hKU : K' ⊆ W ×ˢ univ := by rintro _ ⟨p, rfl⟩; exact ⟨p.2.property, mem_univ _⟩
  have hKS : K' ⊆ e.source := by rintro _ ⟨p, rfl⟩; exact hSsrc _
  have hWm := hW.isClosed.measurableSet
  have hSlice : ∀ᵐ u ∂((volume : Measure (Eu du)).restrict W),
      (volume : Measure (Eu ds)).restrict ((Prod.mk u) ⁻¹' K') ≪
        ((volume : Measure (Eu ds)).restrict S).map (fun b => G (b, u)) := by
    filter_upwards [ae_restrict_mem hWm] with u hu
    let uu : W := ⟨u, hu⟩
    let V := (Prod.mk u) ⁻¹' K'
    have hVE : V = range (fun a : S => g (a, uu)) := by
      ext b
      constructor
      · rintro ⟨⟨a, v⟩, h⟩
        have hv : v = uu := Subtype.ext (congrArg Prod.fst h)
        subst v
        exact ⟨a, congrArg Prod.snd h⟩
      · rintro ⟨a, rfl⟩
        exact ⟨(a, uu), rfl⟩
    have hV : IsCompact V := by
      rw [hVE]
      exact isCompact_range (hg.comp (continuous_id.prodMk continuous_const))
    have hH : Measurable (fun b : Eu ds => G (b, u)) := hG.comp measurable_prodMk_right
    have hHc : ContinuousOn (fun b : Eu ds => G (b, u)) S := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun b : S => G (b.val, u))
      rw [show (fun b : S => G (b.val, u)) = (fun b : S => g (b, uu)) from funext (fun b => hGEq b uu)]
      exact hg.comp (continuous_id.prodMk continuous_const)
    have hVrange : V ⊆ (fun b : Eu ds => G (b, u)) '' S := by
      rw [hVE]
      rintro _ ⟨a, rfl⟩
      exact ⟨a.val, a.property, hGEq a uu⟩
    have hSbound : S ⊆ closedBall (B.c i).2 (2 * r / 2) := by
      rw [show 2 * r / 2 = r by ring]
      exact hSourceBound
    apply hAC z hz a₀ u (B.c i).2 (2 * r) (3 * r) (by positivity) (by linarith)
      hVSrc S V hS hV hSbound _ hH hHc hVrange
    · intro b hb
      have hp := hSsrc ((⟨b, hb⟩ : S), uu)
      change (u, g (⟨b, hb⟩, uu)) ∈ e.source at hp
      rwa [hGEq ⟨b, hb⟩ uu]
    · intro b hb
      let s : S := ⟨b, hb⟩
      obtain ⟨w, hw, hP⟩ := hAffp s
      have hwGood := hB.centerCore_subset i hw
      have hNear := (dist_goodCenter_reference_le hB hτ.1 hξ hrξ i hwGood).trans_lt hClose
      have hP₁ := hP b₀
      have hP₂ := hP uu
      rw [hg₀] at hP₁
      rw [← hGEq s uu] at hP₂
      obtain ⟨p, q, hp, hq, hp₀, hq₀, hPQ, hP₁', hP₂'⟩ :=
        exists_goodBox_unstable_pair_coordinates hB hτ.1 hξ hr hrξ hSmall hCone i hwGood hP₁ hP₂
      exact ⟨w, hwGood.2, hNear, p, q, hp, hq, hp₀, hq₀, hPQ, hP₁', hP₂'⟩
  obtain ⟨cOrd, frame, hFrame, _, _, _⟩ := hCoherent
  have he : e = affineChart I (cOrd ⟨z, hz.1⟩) z (frame ⟨z, hz.1⟩) := hFrame ⟨z, hz.1⟩
  have hKS' := hKS
  rw [he] at hKS'
  obtain ⟨Φ, hΦ, hΦeq, hΦdom⟩ := exists_affine_plaque_product_domination
    ((volume : Measure (Eu ds)).restrict S) (cOrd ⟨z, hz.1⟩) z (frame ⟨z, hz.1⟩)
    hWm hK' hKU hKS' hG hSlice
  have hRange : e '' K' = range φ := by
    rw [show φ = e ∘ coord from rfl, range_comp]
  rw [← he, hRange] at hΦdom
  have hRead (p : S × W) : (e.symm (φ p)).1 = p.2.val := by
    change (e.symm (e (coord p))).1 = p.2.val
    rw [e.left_inv (hSsrc p)]
  have hFiber (a : S) (w : M) (hw : w ∈ B.centerCore i)
      (hIn : ∀ b : W, φ (a, b) ∈ B.plaqueOf C ξ r τ i w) :
      range (fun b : W => φ (a, b)) = B.plaqueOf C ξ r τ i w ∩ {y | (e.symm y).1 ∈ W} := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨hIn b, ?_⟩
      change (e.symm (φ (a, b))).1 ∈ W
      rw [hRead]
      exact b.property
    · intro hy
      let b : W := ⟨(e.symm y).1, hy.2⟩
      obtain ⟨g₀, hg₀'⟩ := hGraph w hw
      have hY := mem_image_of_mem e.symm hy.1
      have hF := mem_image_of_mem e.symm (hIn b)
      rw [hg₀'.graph] at hY hF
      have hEq : e.symm (φ (a, b)) = e.symm y := by
        apply Prod.ext
        · exact hRead (a, b)
        · have hY' : (e.symm y).2 = g₀ (e.symm y).1 := hY.2
          have hF' : (e.symm (φ (a, b))).2 = g₀ (e.symm (φ (a, b))).1 := hF.2
          rw [hF', hY', hRead]
      have ht : y ∈ e.target := by
        obtain ⟨p, hp, rfl⟩ := hy.1.2
        exact e.map_source (C.ball_subset_source _ hz.1 (hB.hat_subset i hp))
      exact ⟨b, e.symm.injOn (e.map_source (hSsrc (a, b))) ht hEq⟩
  refine ⟨S, φ, Φ, hS, hφ, hφI, hΦ, ?_, hΦdom, ?_, ?_, hRead⟩
  · intro p
    have heq := hΦeq (p.1.val, p.2.val)
    rw [← he, hGEq p.1 p.2] at heq
    exact heq (hSsrc p)
  · intro a
    obtain ⟨w, hw, hIn⟩ := hAffp a
    exact ⟨w, hw, hFiber a w hw hIn⟩
  · intro w hw
    obtain ⟨a, hIn⟩ := hAffw w hw
    exact ⟨a, hFiber a w hw hIn⟩

end RenormalisationCLT.Pesin.Maldonado
