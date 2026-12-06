import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyGoodBoxAnchors
import RenormalisationCLT.Pesin.UnstableHolonomyCompact

/-! Continuous plaque parameters on a compact horizontal window of a good box. -/

open Set Metric Topology MeasureTheory Manifold Bundle
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 900000

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds} {B : BoxFamily M du ds}
  {τ ε D α γ l r ξ : ℝ}

include hRiem in
/-- Over a compact horizontal window, the plaques are continuously
parametrized by compact labels on the reference vertical slice. -/
theorem exists_continuous_compact_goodBoxPlaque_family
    (hB : IsGoodBoxFamily C τ ε D α l r ξ B) (hτ : 0 < τ) (hξ : 0 < ξ) (hr : 0 < r) (hrξ : r ≤ ξ)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hSmall : τ⁻¹ * (τ⁻¹ * (2 * ξ)) ≤ min (τ / 2) (τ ^ 3 / 8))
    (hCone : ∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ‖p‖ ≤ ‖p.1‖)
    (hBack : ∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ∀ q ∈ C.chartUnstable w, ∀ i : ℕ,
      ‖C.bwd w i p - C.bwd w i q‖ ≤ Real.exp (-γ * i) * ‖p - q‖)
    (i : Fin B.N) {W : Set (Eu du)} (hW : IsCompact W)
    (hWSub : W ⊆ chartCube (B.c i).1 ξ) (hBase : (B.c i).1 ∈ W) (hSmallH : ∀ a ∈ W, ‖a‖ < τ / 2)
    (hRect : W ×ˢ closure (chartCube (B.c i).2 r) ⊆ ball 0 τ)
    (hGraph : ∀ y ∈ B.centerCore i, ∃ g, BoxFamily.PlaqueChartData C B ξ r τ i y g) :
    ∃ labels : Set (Eu ds), IsCompact labels ∧ ∃ g : labels × W → Eu ds, Continuous g ∧
      (∀ p, g p ∈ closure (chartCube (B.c i).2 r)) ∧
      (∀ a : labels, g (a, ⟨(B.c i).1, hBase⟩) = a) ∧
      (∀ a : labels, ∃ w ∈ B.centerCore i, ∀ b : W,
        C.chart (B.z i) (b, g (a, b)) ∈ B.plaqueOf C ξ r τ i w) ∧
      ∀ w ∈ B.centerCore i, ∃ a : labels, ∀ b : W,
        C.chart (B.z i) (b, g (a, b)) ∈ B.plaqueOf C ξ r τ i w := by
  classical
  let X := (B.centerCore i) × W
  let Yset := closure (chartCube (B.c i).2 r)
  let Y := ↥Yset
  let z := B.z i
  let e := C.chart z
  have hz := hB.center_mem i
  let b₀ : W := ⟨(B.c i).1, hBase⟩
  have hYS : IsCompact Yset := (isCompact_closedBall (B.c i).2 r).of_isClosed_subset isClosed_closure
    (closure_minimal ((chartCube_subset_ball _ hr).trans ball_subset_closedBall) isClosed_closedBall)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hYS
  let : CompactSpace (B.centerCore i) := isCompact_iff_compactSpace.mp (hB.centerCore_compact i)
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let origin (p : X) : M := p.1.val
  let target (p : X × Y) : M := e (p.1.2.val, p.2.val)
  let D₀ := τ ^ 2 / 8
  let d (n : ℕ) := D₀ * Real.exp (-(γ - δ) * n)
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  have hDτ : D₀ < τ ^ 2 / 4 := by dsimp [D₀]; nlinarith [sq_pos_of_pos hτ]
  have hRectSrc : W ×ˢ Yset ⊆ e.source :=
    hRect.trans ((ball_subset_ball hz.2).trans (C.ball_subset_source _ hz.1))
  have hF : Continuous origin := continuous_subtype_val.comp continuous_fst
  have hT : Continuous target := e.continuousOn.comp_continuous
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))
    (fun p => hRectSrc ⟨p.1.2.property, p.2.property⟩)
  have hBoxSrc : B.hat ξ r i ⊆ e.source :=
    (hB.hat_subset i).trans (C.ball_subset_source _ hz.1)
  have hData (p : X) : ∃ g : Eu du → Eu ds, BoxFamily.PlaqueChartData C B ξ r τ i p.1.val g :=
    hGraph p.1.val p.1.property
  have hExact (p : X) : ∃! a : Y, ∀ n : ℕ,
      dist ((⇑T.toHomeomorph.symm)^[n] (target (p, a)))
        ((⇑T.toHomeomorph.symm)^[n] (origin p)) ≤ d n := by
    let w := p.1.val
    have hw : w ∈ B.goodCenters C ξ r l τ i := hB.centerCore_subset i p.1.property
    obtain ⟨g, hg⟩ := hData p
    have hu : p.2.val ∈ chartCube (B.c i).1 ξ := hWSub p.2.property
    let t : Y := ⟨g p.2.val, subset_closure (hg.inside _ hu).2⟩
    have hL := BoxFamily.plaqueOf_eq_image_graph hBoxSrc hg.graph
    have hy : target (p, t) ∈ B.plaqueOf C ξ r τ i w := by
      rw [hL]
      exact mem_image_of_mem _ hu
    have hW' : w ∈ B.plaqueOf C ξ r τ i w := by
      obtain ⟨a, ha, haEq⟩ := hg.center
      change p.1.val ∈ B.plaqueOf C ξ r τ i p.1.val
      rw [hL]
      exact ⟨_, ha, haEq⟩
    obtain ⟨u, v, hu₁, hv₁, hu₀, hv₀, hUV, hU, hV⟩ :=
      exists_goodBox_unstable_pair_coordinates hB hτ hξ hr hrξ hSmall hCone i hw hy hW'
    refine ⟨t, fun n => ?_, fun a ha => ?_⟩
    · have hγ := show δ ≤ γ by linarith
      change dist ((⇑T.toHomeomorph.symm)^[n] (target (p, t))) ((⇑T.toHomeomorph.symm)^[n] w) ≤ _
      have hDist := dist_symm_iterate_chart_plaque_le C hτ hγ hw.2 hu₁ hv₁
        (hu₀.trans (by linarith)) (hv₀.trans (by linarith)) (hBack _ hw.2.1) n
      rw [hU, hV] at hDist
      refine hDist.trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        _ ≤ τ⁻¹ * (τ ^ 3 / 8) := mul_le_mul_of_nonneg_left hUV (inv_nonneg.mpr hτ.le)
        _ = D₀ := by dsimp [D₀]; field_simp
    · have haMem := mem_localUnstable_of_backward_dist_le (I := I) C hτ hδ hGap hRate
        hD₀.le hDτ hw.2 (hBack _ hw.2.1) ha
      have hIncl : C.localUnstable w τ ⊆ C.localUnstable w (C.rad w) :=
        image_mono fun q hq => ⟨hq.1, hq.2.trans_le hw.2.2⟩
      exact Subtype.ext (hg.unique (p.2.val, a.val)
        (ball_subset_ball hz.2 (hRect ⟨p.2.property, a.property⟩))
        (hSmallH _ p.2.property) (hIncl haMem))
  obtain ⟨read, hRead, hRel⟩ := exists_continuous_partner_of_closed_backward_approach
    T.toHomeomorph hF hT d hExact
  let coord (p : X) : Eu ds := (read p).val
  have hCoord : Continuous coord := continuous_subtype_val.comp hRead
  have hPlaque (y : B.centerCore i) (b : W) :
      e (b.val, coord (y, b)) ∈ B.plaqueOf C ξ r τ i y.val := by
    obtain ⟨g, hg⟩ := hData (y, b)
    have hb := hWSub b.property
    have hw := hB.centerCore_subset i y.property
    have hMember := mem_localUnstable_of_backward_dist_le (I := I) C hτ hδ hGap hRate hD₀.le hDτ
      hw.2 (hBack _ hw.2.1) (hRel (y, b))
    have hIncl : C.localUnstable y.val τ ⊆ C.localUnstable y.val (C.rad y.val) :=
      image_mono fun q hq => ⟨hq.1, hq.2.trans_le hw.2.2⟩
    have hC : coord (y, b) = g b.val := hg.unique _
      (ball_subset_ball hz.2 (hRect ⟨b.property, (read (y, b)).property⟩))
      (hSmallH _ b.property) (hIncl hMember)
    exact ⟨hMember, mem_image_of_mem _ (hC.symm ▸ hg.inside _ hb)⟩
  let label (y : B.centerCore i) := coord (y, b₀)
  have hLabel : Continuous label := hCoord.comp (continuous_id.prodMk continuous_const)
  let S := range label
  have hS : IsCompact S := isCompact_range hLabel
  let labelIndex (y : B.centerCore i) : S := ⟨label y, mem_range_self y⟩
  have hp : Continuous labelIndex := hLabel.subtype_mk _
  have hPS : Function.Surjective labelIndex := by
    rintro ⟨a, ⟨w, rfl⟩⟩
    exact ⟨w, rfl⟩
  have hFiber {y y' : B.centerCore i} (hy : labelIndex y = labelIndex y') (b : W) :
      coord (y, b) = coord (y', b) := by
    have hEq : label y = label y' := congrArg (fun z : S => z.val) hy
    have hFirst := hPlaque y b₀
    have hSecond := hPlaque y' b₀
    change e (b₀.val, label y) ∈ _ at hFirst
    change e (b₀.val, label y') ∈ _ at hSecond
    rw [hEq] at hFirst
    have hyGood := hB.centerCore_subset i y.property
    have hyGood' := hB.centerCore_subset i y'.property
    have hSame : B.plaqueOf C ξ r τ i y.val = B.plaqueOf C ξ r τ i y'.val :=
      (hB.plaque_eq_or_disjoint i y.val hyGood y'.val hyGood').resolve_right
        (fun hDis => Set.disjoint_left.mp hDis hFirst hSecond)
    obtain ⟨g, hg⟩ := hData (y', b)
    have hL := hg.unique
    have hY := hPlaque y b
    rw [hSame] at hY
    have hIncl : C.localUnstable y'.val τ ⊆ C.localUnstable y'.val (C.rad y'.val) :=
      image_mono fun q hq => ⟨hq.1, hq.2.trans_le hyGood'.2.2⟩
    have hRead_eq (w : B.centerCore i) (hw : e (b.val, coord (w, b)) ∈ B.plaqueOf C ξ r τ i y'.val) :
        coord (w, b) = g b.val := hL _
      (ball_subset_ball hz.2 (hRect ⟨b.property, (read (w, b)).property⟩))
      (hSmallH _ b.property) (hIncl hw.1)
    exact (hRead_eq y hY).trans (hRead_eq y' (hPlaque y' b)).symm
  obtain ⟨g, hg, hgEq⟩ := exists_continuous_descend_product_of_compact hp hPS hCoord hFiber
  refine ⟨S, hS, g, hg, ?_, fun b => ?_, fun b => ?_, fun w hw => ?_⟩
  · rintro ⟨s, b⟩
    obtain ⟨y, rfl⟩ := hPS s
    rw [hgEq]
    exact (read (y, b)).property
  · obtain ⟨y, rfl⟩ := hPS b
    exact hgEq y b₀
  · obtain ⟨y, rfl⟩ := hPS b
    refine ⟨y.val, y.property, fun u => ?_⟩
    rw [hgEq]
    exact hPlaque y u
  · refine ⟨labelIndex ⟨w, hw⟩, fun b => ?_⟩
    rw [hgEq]
    exact hPlaque ⟨w, hw⟩ b

end RenormalisationCLT.Pesin.Maldonado
