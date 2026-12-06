import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyWindowSubordination
import RenormalisationCLT.Pesin.Maldonado.GoodBoxesData

/-! The compact product chart and its local conditional measures. -/

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ β : ℝ} {du ds : ℕ}

/-- A compact product window in the manifold with the two measure
comparisons required for the subordinate partition. -/
structure CompactUnstableWindow (T : M ≃ₜ M) (μ : Measure M) (L : M → ImmersedLeaf I M β) (du ds : ℕ) where
  labels : Set (Eu ds)
  window : Set (Eu du)
  chart : labels × window → M
  compact_labels : IsCompact labels
  nonempty_labels : labels.Nonempty
  compact_window : IsCompact window
  window_pos : 0 < volume window
  continuous_chart : Continuous chart
  injective_chart : Function.Injective chart
  dominated : μ.restrict (range chart) ≪
    (((volume : Measure (Eu ds)).comap (Subtype.val : labels → Eu ds)).prod
      (windowProbability volume window)).map chart
  local_condition : ∀ᵐ x ∂μ.restrict (range chart), ∀ a b, chart (a, b) = x →
    range (fun u => chart (a, u)) ⊆ globalUnstable T x ∧
    (L x).IsIntrinsicNhd (range (fun u => chart (a, u))) ∧
    (windowProbability volume window).map (fun u => chart (a, u)) ≪ (L x).volume

/-- Assemble the measure comparisons and subordination of a product window
from the coordinates and the full unstable plaques of a good box. -/
theorem IsGoodBoxFamily.exists_compactUnstableWindow
    {C : LyapunovCharts T μ lam δ du ds} {τ ε D γ l r ξ : ℝ} {B : BoxFamily M du ds}
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B)
    (hDim : du + ds = Module.finrank ℝ E) (hμvol : μ ≪ (μH[(Module.finrank ℝ E : ℝ)] : Measure M))
    (L : M → ImmersedLeaf I M β) (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T x (L x))
    (i : Fin B.N) (hi : (B.centerCore i).Nonempty)
    {W : Set (Eu du)} (hW : IsCompact W) (hWpos : 0 < volume W)
    (hFrontier : volume (frontier W) = 0)
    {S : Set (Eu ds)} (φ : S × W → M) (Φ : Eu ds × Eu du → M)
    (hS : IsCompact S) (hφ : Continuous φ) (hφI : Function.Injective φ) (hΦ : Measurable Φ)
    (hφΦ : ∀ p : S × W, Φ (p.1.val, p.2.val) = φ p)
    (hDom : (μH[(Module.finrank ℝ E : ℝ)]).restrict (range φ) ≪
      (((volume : Measure (Eu ds)).restrict S).prod ((volume : Measure (Eu du)).restrict W)).map Φ)
    (hSlice : ∀ a : S, ∃ w ∈ B.centerCore i, range (fun b : W => φ (a, b)) =
      B.plaqueOf C ξ r τ i w ∩ {y | ((C.chart (B.z i)).symm y).1 ∈ W})
    (hReverse : ∀ w ∈ B.centerCore i, ∃ a : S, range (fun b : W => φ (a, b)) =
      B.plaqueOf C ξ r τ i w ∩ {y | ((C.chart (B.z i)).symm y).1 ∈ W})
    (hRead : ∀ p : S × W, ((C.chart (B.z i)).symm (φ p)).1 = p.2.val)
    (hWide : ∀ᵐ x ∂μ, ∀ w ∈ B.centerCore i, x ∈ B.plaqueOf C ξ r τ i w →
      B.plaqueOf C ξ r τ i w ⊆ globalUnstable T x ∧ (L x).IsIntrinsicNhd (B.plaqueOf C ξ r τ i w)) :
    ∃ U : CompactUnstableWindow T μ L du ds, range U.chart = range φ := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let z := B.z i
  let e := C.chart z
  have hz := (hB.center_mem i).1
  have hK : IsCompact (range φ) := isCompact_range hφ
  obtain ⟨w₀, hw₀⟩ := hi
  obtain ⟨a₀, _⟩ := hReverse _ hw₀
  have hSNonempty : S.Nonempty := ⟨a₀, a₀.property⟩
  let f (p : S × Eu du) := Φ (p.1.val, p.2)
  have hf : Measurable f := hΦ.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  choose w hw hWRange using hSlice
  have hPlaque (p : S × W) : φ p ∈ B.plaqueOf C ξ r τ i (w p.1) := by
    have hp : φ p ∈ range (fun b : W => φ (p.1, b)) := ⟨p.2, by cases p; rfl⟩
    exact (hWRange p.1 ▸ hp).1
  have hBoxRead (p : S × W) : e.symm (φ p) ∈ ball 0 (C.rad z) ∧ e (e.symm (φ p)) = φ p := by
    obtain ⟨q, hq, hqEq⟩ := (hPlaque p).2
    have hqBall := hB.hat_subset i hq
    rw [← hqEq, e.left_inv (C.ball_subset_source z hz hqBall)]
    exact ⟨hqBall, rfl⟩
  have hCoordinates (a : S) (u : Eu du) (hu : u ∈ W) :
      ∃ v : Eu ds, (u, v) ∈ ball 0 (C.rad z) ∧ e (u, v) = f (a, u) := by
    let p : S × W := (a, ⟨u, hu⟩)
    have he : (u, (e.symm (φ p)).2) = e.symm (φ p) := Prod.ext (hRead p).symm rfl
    refine ⟨(e.symm (φ p)).2, ?_⟩
    rw [he, show f (a, u) = φ p from hφΦ p]
    exact hBoxRead p
  refine ⟨⟨S, W, φ, hS, hSNonempty, hW, hWpos, hφ, hφI, ?_, ?_⟩, rfl⟩
  · exact ((hμvol.restrict _).trans hDom).trans
      (absolutelyContinuous_prod_map_comap_windowProbability volume volume hS.isClosed.measurableSet
        hW.isClosed.measurableSet hWpos.ne' hW.measure_lt_top.ne hΦ hφΦ)
  · have hμvol' : μ ≪ (μH[((du + ds : ℕ) : ℝ)] : Measure M) := hDim.symm ▸ hμvol
    have hQIn : range φ ⊆ e '' (ball 0 (C.rad z) ∩ (W ×ˢ (univ : Set (Eu ds)))) := by
      rintro _ ⟨p, rfl⟩
      exact ⟨e.symm (φ p), ⟨(hBoxRead p).1, (hRead p).symm ▸ p.2.property, mem_univ _⟩, (hBoxRead p).2⟩
    have hSlice' (a : S) : (fun u => f (a, u)) '' W = range (fun u : W => φ (a, u)) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, (hφΦ (a, ⟨u, hu⟩)).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u, u.property, hφΦ (a, u)⟩
    have hLip (a : S) : ∃ K : ℝ≥0, LipschitzOnWith K (fun u => f (a, u)) W := by
      obtain ⟨A, g, hg, _, hG⟩ := hB.plaque_graph i (w a) (hB.centerCore_subset i (hw a))
      have hgLip : LipschitzWith A.toNNReal g := by
        apply lipschitzWith_of_nnNorm_fderiv_le (hg.1.differentiable one_ne_zero)
        intro u
        apply NNReal.coe_le_coe.mp
        rw [coe_nnNorm, Real.coe_toNNReal _ ((norm_nonneg _).trans (hg.2.1 u))]
        exact hg.2.1 u
      let G (u : Eu du) : Coord du ds := (u, g u)
      have hGLip : LipschitzWith (max 1 A.toNNReal) G := LipschitzWith.id.prodMk hgLip
      have hGEq {u : Eu du} (hu : u ∈ W) : G u ∈ ball 0 (C.rad z) ∧ e (G u) = f (a, u) := by
        let p : S × W := (a, ⟨u, hu⟩)
        have hGMem : e.symm (φ p) ∈ hGraph (B.c i) ξ g := by
          rw [← hG]
          exact mem_image_of_mem _ (hPlaque p)
        have hRead' : (e.symm (φ p)).1 = u := hRead p
        have hSnd : (e.symm (φ p)).2 = g ((e.symm (φ p)).1) := hGMem.2
        rw [hRead'] at hSnd
        have hGRead : G u = e.symm (φ p) := Prod.ext hRead'.symm hSnd.symm
        rw [hGRead, show f (a, u) = φ p from hφΦ p]
        exact hBoxRead p
      have hELip : LipschitzOnWith ((C.rad z)⁻¹).toNNReal e (ball 0 (C.rad z)) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro p hp q hq
        rw [Real.coe_toNNReal _ (inv_nonneg.mpr (C.rad_pos z hz).le)]
        exact C.dist_chart_le z hz p hp q hq
      have hComp := hELip.comp hGLip.lipschitzOnWith (fun _ hu => (hGEq hu).1)
      refine ⟨((C.rad z)⁻¹).toNNReal * max 1 A.toNNReal, fun u hu v hv => ?_⟩
      simpa only [Function.comp_apply, (hGEq hu).2, (hGEq hv).2] using hComp hu hv
    have hWide' : ∀ᵐ x ∂μ.restrict (range φ), ∀ (a : S) (b : W), f (a, b) = x →
        B.plaqueOf C ξ r τ i (w a) ⊆ globalUnstable T x ∧
        (L x).IsIntrinsicNhd (B.plaqueOf C ξ r τ i (w a)) := by
      apply Measure.restrict_le_self.absolutelyContinuous.ae_le
      filter_upwards [hWide] with x hx
      intro a b hb
      exact hx (w a) (hw a) ((hφΦ (a, b)).symm.trans hb ▸ hPlaque (a, b))
    have hLocal := C.ae_window_local_condition hz hμvol' L hL hW hFrontier f hf (range φ) hK.measurableSet
      hQIn (fun a => B.plaqueOf C ξ r τ i (w a))
      (fun a => (hSlice' a).trans (hWRange a)) hCoordinates hLip hWide'
    filter_upwards [hLocal] with x hx
    intro a b hb
    simpa only [show ∀ a : S, ∀ b : W, f (a, b) = φ (a, b) from fun a b => hφΦ (a, b)] using
      hx a b ((hφΦ (a, b)).trans hb)

end RenormalisationCLT.Pesin.Maldonado
