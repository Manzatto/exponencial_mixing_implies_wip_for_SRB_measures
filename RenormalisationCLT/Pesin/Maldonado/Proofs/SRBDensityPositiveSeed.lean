import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesComplete
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBUnstableGraph

/-! Selecting one positive-mass box with the joint derivative bounds of a4. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [SecondCountableTopology M] [StandardBorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
  {lam δ : ℝ} {du ds : ℕ}

/-- One geometric good box containing a positive-mass measurable union of
full plaques. The graphs from a4 give joint regularity of the derivatives. -/
structure PositiveSRBSeed (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) where
  τ : ℝ
  ρ : ℝ
  ξ : ℝ
  r : ℝ
  l : ℝ
  box : BoxFamily M du ds
  i : Fin box.N
  center_mem : box.z i ∈ C.pesinSet τ
  τ_pos : 0 < τ
  ξ_pos : 0 < ξ
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 5 / 7
  ρ_small : 2 * ρ < τ ^ 2 / 4
  width : 4 * ξ ≤ ρ * τ
  hat_source : box.hat ξ r i ⊆ (C.chart (box.z i)).source
  base_small : ∀ a ∈ chartCube (box.c i).1 ξ, ‖a‖ < τ / 2
  measurable_union : MeasurableSet (box.plaqueUnion C ξ r l τ i)
  positive_union : μ (box.plaqueUnion C ξ r l τ i) ≠ 0
  index : box.plaqueUnion C ξ r l τ i → M
  measurable_index : Measurable index
  index_range : range index = box.transversal C ξ r l τ i
  index_fiber : ∀ y ∈ box.plaqueCenters C ξ r l τ i, ∀ t ∈
    box.csTransversal C ξ r i ∩ box.plaqueOf C ξ r τ i y,
      Subtype.val '' (index ⁻¹' {t}) = box.plaqueOf C ξ r τ i y
  graphs : ∀ y ∈ box.plaqueCenters C ξ r l τ i, ∃ g, BoxFamily.PlaqueChartData C box ξ r τ i y g
  graph : M → Eu du → Eu ds
  graph_eq : ∀ y ∈ box.plaqueCenters C ξ r l τ i,
    (C.chart (box.z i)).symm '' box.plaqueOf C ξ r τ i y = hGraph (box.c i) ξ (graph y)
  contDiff_graph : ∀ y ∈ box.plaqueCenters C ξ r l τ i, ContDiff ℝ 1 (graph y)
  K : ℝ≥0
  α : ℝ≥0
  α_pos : 0 < α
  slope : ∀ y ∈ box.plaqueCenters C ξ r l τ i, ∀ y' ∈ box.plaqueCenters C ξ r l τ i,
    ∀ a ∈ chartCube (box.c i).1 ξ, ∀ a' ∈ chartCube (box.c i).1 ξ,
      dist (fderiv ℝ (graph y) a) (fderiv ℝ (graph y') a') ≤
        K * dist ((a, graph y a) : Coord du ds) (a', graph y' a') ^ (α : ℝ)

private theorem graph_eqOn_of_chart_unique
    {C : LyapunovCharts T.toHomeomorph μ lam δ du ds} {B : BoxFamily M du ds}
    {τ r ξ : ℝ} {i : Fin B.N} {y : M} (hy : y ∈ C.pesinSet τ)
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hRad : B.hat ξ r i ⊆ ball 0 (C.rad (B.z i)))
    (hSmall : ∀ a ∈ chartCube (B.c i).1 ξ, ‖a‖ < τ / 2)
    {g₀ g : Eu du → Eu ds} (h₀ : BoxFamily.PlaqueChartData C B ξ r τ i y g₀)
    (hG : ∀ p ∈ ball (0 : Coord du ds) (C.rad (B.z i)), ‖p.1‖ < τ / 2 →
      C.chart (B.z i) p ∈ C.localUnstable y (C.rad y) → p.2 = g p.1) :
    (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i y = hGraph (B.c i) ξ g := by
  have hEq (a : Eu du) (ha : a ∈ chartCube (B.c i).1 ξ) : g₀ a = g a := by
    have hp := h₀.inside a ha
    have hh : ((a, g₀ a) : Coord du ds) ∈ hGraph (B.c i) ξ g₀ := ⟨ha, rfl⟩
    rw [← h₀.graph] at hh
    obtain ⟨z, hz, he⟩ := hh
    have hzTarget : z ∈ (C.chart (B.z i)).target := by
      obtain ⟨p, hp', rfl⟩ := hz.2
      exact (C.chart (B.z i)).map_source (hSrc hp')
    have hzAt : C.chart (B.z i) (a, g₀ a) = z := by
      rw [← he, (C.chart (B.z i)).right_inv hzTarget]
    refine hG _ (hRad hp) (hSmall a ha) ?_
    rw [hzAt]
    obtain ⟨p, hp, hpz⟩ := hz.1
    exact ⟨p, ⟨hp.1, hp.2.trans_le hy.2⟩, hpz⟩
  rw [h₀.graph]
  ext p
  change p.1 ∈ chartCube (B.c i).1 ξ ∧ p.2 = g₀ p.1 ↔
    p.1 ∈ chartCube (B.c i).1 ξ ∧ p.2 = g p.1
  exact and_congr_right fun hp => by rw [hEq _ hp]

/-- The good-box geometry and a4 give a positive SRB seed of arbitrarily
small width, with its exact Borel transversal index. -/
theorem exists_positiveSRBSeed [FiniteDimensional ℝ E]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ du ds : ℕ, ∀ (C : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasCoherentAffineCharts (I := I) C → 0 < du →
      ∀ {g₀ : ℝ}, 3 * δ ≤ g₀ → lam / 2 ≤ g₀ - 2 * δ →
      (∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
        ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-g₀ * n) * ‖u - v‖) →
      ∀ τMax > 0, ∀ ξMax > 0, ∃ S : PositiveSRBSeed C, S.τ < τMax ∧ S.ξ < ξMax := by
  classical
  obtain ⟨δA, hδA, hGraph⟩ := unstable_graph_in_chart_proof (T' := T) (μ := μ) hlam
  obtain ⟨δB, hδB, hBoxes⟩ := exists_goodBoxes_geometry_of_coherent_below (T := T) (μ := μ) hlam
  refine ⟨min δA δB, lt_min hδA hδB, ?_⟩
  intro δ hδ du ds C hC hdu g₀ hGap hRate hBack τMax hτMax ξMax hξMax
  obtain ⟨τA, hτA, hJoint⟩ := hGraph δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ du ds C hC
  obtain ⟨γ, hγ, hCover⟩ :=
    hBoxes δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ du ds C hC hdu 1 one_pos
  obtain ⟨τ, hτ, D, hD, H₀, hH₀, S, hS, hComplete⟩ :=
    hCover (1 / 4) (by norm_num) (min τA τMax) (lt_min hτA hτMax)
  obtain ⟨α, e, K, hα, he, hGraph⟩ := hJoint τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  let ρ := min (1 / 4) (τ ^ 2 / 16)
  have hτPos := hτ.1
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ₁ : ρ ≤ 5 / 7 := (min_le_left _ _).trans (by norm_num)
  have hρ₂ : 2 * ρ < τ ^ 2 / 4 := by
    linarith only [min_le_right (1 / 4 : ℝ) (τ ^ 2 / 16), sq_pos_of_pos hτ.1]
  let ξ (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let r (n : ℕ) := (ξ n) ^ (1 + γ / 3)
  let l (n : ℕ) := (ξ n) ^ (1 + 2 * γ / 3)
  have hξPos (n : ℕ) : 0 < ξ n := by dsimp [ξ]; positivity
  have hξLe (n : ℕ) : ξ n ≤ 1 := by
    dsimp [ξ]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hξLim : Tendsto ξ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have hSmallO {a b : ℝ} (hab : a < b) :
      SmallO (fun n => (ξ n) ^ b) (fun n => (ξ n) ^ a) := by
    unfold SmallO
    simp only [← Real.rpow_sub (hξPos _)]
    exact hξLim.rpow_const_nhds_zero (sub_pos.mpr hab)
  have hScales : BoxScales γ l r ξ := by
    refine ⟨fun n => ⟨Real.rpow_pos_of_pos (hξPos n) _, Real.rpow_pos_of_pos (hξPos n) _,
      hξPos n⟩, hξLim, hSmallO (by linarith [hγ.1]), hSmallO (by linarith [hγ.1]), ?_⟩
    simpa only [r, Real.rpow_one] using
      (hSmallO (a := 1) (b := 1 + γ / 3) (by linarith [hγ.1]))
  let b := 2 * τ⁻¹ ^ 2 + 1
  have hBnorm : Tendsto (fun n => b * ξ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hScales.2.1.const_mul b
  have hRadnorm : Tendsto (fun n => τ⁻¹ * (b * ξ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hBnorm.const_mul τ⁻¹
  have hWidth0 : Tendsto (fun n => 4 * ξ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hScales.2.1.const_mul 4
  have hWide0 : Tendsto (fun n => τ⁻¹ * (4 * ξ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hWidth0.const_mul τ⁻¹
  obtain ⟨n, hGood, hN, hR, hW, hV, hξN⟩ :=
    ((hComplete l r ξ hScales).and ((hBnorm.eventually_lt_const (half_pos hτ.1)).and
      ((hRadnorm.eventually_lt_const he).and ((hWidth0.eventually_lt_const (mul_pos hρ hτ.1)).and
        ((hWide0.eventually_lt_const (by positivity : 0 < τ ^ 2 / 4)).and
          (hScales.2.1.eventually_lt_const hξMax)))))).exists
  obtain ⟨B, hGood, _, hPlaque⟩ := hGood
  have hξ := (hScales.1 n).2.2
  have hr := (hScales.1 n).2.1
  have hrξ : r n ≤ ξ n := by
    simpa only [r, Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge (hξPos n) (hξLe n)
        (show 1 ≤ 1 + γ / 3 by linarith [hγ.1]))
  have hNE : Nonempty (Fin B.N) := by
    by_contra h
    let : IsEmpty (Fin B.N) := not_nonempty_iff.mp h
    simpa using hGood.cover
  let i : Fin B.N := Classical.choice hNE
  let U := B.plaqueUnion C (ξ n) (r n) (l n) τ i
  let Q := B.box C (ξ n) (r n) i
  have hNorm {p : Coord du ds} (hp : p ∈ B.hat (ξ n) (r n) i) : ‖p‖ ≤ b * ξ n := by
    have hP : dist p (B.c i) ≤ ξ n := by
      rw [Prod.dist_eq]
      exact max_le ((mem_ball.mp (chartCube_subset_ball _ hξ hp.1)).le)
        ((mem_ball.mp (chartCube_subset_ball _ hr hp.2)).le.trans hrξ)
    have hT : ‖p‖ ≤ dist p (B.c i) + ‖B.c i‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (p - B.c i) (B.c i)
    dsimp [b]
    linarith only [hT, hP, hGood.norm_c_lt i]
  have hSmall : ∀ a ∈ chartCube (B.c i).1 (ξ n), ‖a‖ < τ / 2 := by
    intro a ha
    have hB' : (B.c i).2 ∈ chartCube (B.c i).2 (r n) := mem_chartCube_self _ hr
    exact ((norm_fst_le (a, (B.c i).2)).trans (hNorm ⟨ha, hB'⟩)).trans_lt hN
  have hHat : B.hat (ξ n) (r n) i ⊆ ball 0 τ :=
    fun p hp => mem_ball_zero_iff.mpr ((hNorm hp).trans_lt (hN.trans (half_lt_self hτ.1)))
  have hSrc := (hGood.hat_subset i).trans (C.ball_subset_source _ (hGood.center_mem i).1)
  have hGraphs : ∀ y ∈ B.plaqueCenters C (ξ n) (r n) (l n) τ i,
      ∃ g, BoxFamily.PlaqueChartData C B (ξ n) (r n) τ i y g := by
    intro y hy
    obtain ⟨g, _, hD, _⟩ := hPlaque i y hy.1
    exact ⟨g, hD⟩
  obtain ⟨hU, idx, hIdx, hLabels, hFiber⟩ := BoxFamily.exists_measurable_plaque_index hτ.1 hξ
    hδ.1.le hGap hRate (hGood.center_mem i) (hGood.centerCore_compact i) (hGood.centerCore_subset i)
    hV hHat hSmall hBack hGraphs
  have hQ : 0 < μ Q := (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hGood.mass i)
  have hUPos : μ U ≠ 0 := by
    intro hU₀
    have hSub : Q ⊆ U ∪ (Q ∩ Uᶜ) := by
      intro x hx
      by_cases hh : x ∈ U
      · exact Or.inl hh
      · exact Or.inr ⟨hx, hh⟩
    have hBound : μ Q ≤ μ U + μ (Q ∩ Uᶜ) :=
      (measure_mono hSub).trans (measure_union_le U (Q ∩ Uᶜ))
    rw [hU₀, zero_add] at hBound
    have hquarter : ENNReal.ofReal (1 / 4 : ℝ) * μ Q < μ Q := by
      calc
        _ < 1 * μ Q :=
          (ENNReal.mul_lt_mul_iff_left hQ.ne' (measure_ne_top _ _)).mpr (by norm_num)
        _ = _ := one_mul _
    exact (not_lt_of_ge (hBound.trans (hGood.plaques_cover i))) hquarter
  obtain ⟨g, hg, hJoint⟩ := hGraph (B.z i) (hGood.center_mem i)
  have hNear (y : M) (hy : y ∈ B.plaqueCenters C (ξ n) (r n) (l n) τ i) :
      dist (B.z i) y < e := by
    obtain ⟨⟨p, hp, rfl⟩, _⟩ := hy.1
    have hp' := hGood.hat_subset i hp.1
    have hz := (hGood.center_mem i).1
    have hDist := C.dist_chart_le (B.z i) hz p hp' 0 (mem_ball_self (C.rad_pos _ hz))
    rw [C.chart_zero _ hz, dist_zero_right] at hDist
    rw [dist_comm]
    exact (hDist.trans (mul_le_mul
      (inv_anti₀ hτ.1 (hGood.center_mem i).2) (hNorm hp.1)
      (norm_nonneg _) (inv_nonneg.mpr hτ.1.le))).trans_lt hR
  let K' : ℝ≥0 := (max K 0).toNNReal
  let α' : ℝ≥0 := α.toNNReal
  have hαEq : (α' : ℝ) = α := Real.coe_toNNReal _ hα.le
  have hKEq : (K' : ℝ) = max K 0 := Real.coe_toNNReal _ (le_max_right _ _)
  have hα' : 0 < α' := by exact_mod_cast (show 0 < (α' : ℝ) by rwa [hαEq])
  refine ⟨⟨τ, ρ, ξ n, r n, l n, B, i, hGood.center_mem i, hτ.1, hξ, hρ, hρ₁, hρ₂, hW.le,
    hSrc, hSmall, hU, hUPos, idx, hIdx, hLabels, hFiber, hGraphs, g, ?_, ?_, K', α', hα', ?_⟩,
    hτ.2.trans_le (min_le_right _ _), hξN⟩
  · intro y hy
    obtain ⟨g₀, hG⟩ := hGraphs y hy
    exact graph_eqOn_of_chart_unique hy.1.2 hSrc (hGood.hat_subset i) hSmall hG
      (hg y hy.1.2 (hNear y hy)).2.2
  · intro y hy
    exact (hg y hy.1.2 (hNear y hy)).1.1
  · intro y hy y' hy' a ha a' ha'
    rw [hKEq, hαEq, dist_eq_norm, dist_eq_norm]
    exact (hJoint y hy.1.2 y' hy'.1.2 (hNear y hy) (hNear y' hy')
      a a' (hSmall a ha) (hSmall a' ha')).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))

end RenormalisationCLT.Pesin.Maldonado
