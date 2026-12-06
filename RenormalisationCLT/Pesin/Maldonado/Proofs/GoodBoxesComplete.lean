import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesDisintegration
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesGeometry
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesProduct
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBTracking
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesMixing

open Set Filter Topology Metric MeasureTheory Manifold Bundle
open scoped ENNReal ContDiff Manifold

namespace RenormalisationCLT.Pesin.Maldonado

section Cores

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {C : LyapunovCharts T μ lam δ du ds}
  {B : BoxFamily M du ds} {ξ r l τ : ℝ} {i : Fin B.N}

/-- Good centers are the measurable part of a box left after removing its
boundary layer and intersecting with the Pesin block. -/
theorem BoxFamily.measurableSet_goodCenters_of_source
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source) :
    MeasurableSet (B.goodCenters C ξ r l τ i) := by
  let e := C.chart (B.z i)
  let A := B.hat ξ r i \ boundaryLayer (B.hat ξ r i) l
  have hA : MeasurableSet A := ((isOpen_chartCube _ _).prod (isOpen_chartCube _ _)).measurableSet.diff
    (isOpen_lt (continuous_infDist_pt _) continuous_const).measurableSet
  have hSub : A ⊆ e.source := sdiff_subset.trans hSrc
  have he : e '' A = (Subtype.val : e.target → M) '' ((fun y : e.target => e.symm y) ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨e p, e.map_source (hSub hp)⟩, by
        change e.symm (e p) ∈ A
        rwa [e.left_inv (hSub hp)], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.symm y, hy, e.right_inv y.2⟩
  have hr : Measurable (fun y : e.target => e.symm y) :=
    (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm).measurable
  have hImg : MeasurableSet (e '' A) := by
    rw [he]
    exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr (hr hA)
  exact hImg.inter (C.measurableSet_pesinSet τ)

/-- Compact centers can be selected at a loss bounded in terms of the
original boundary and regular-set losses. -/
theorem BoxFamily.exists_compact_box_centers [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {ε : ℝ} (hε : 0 < ε)
    (hSrc : B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hMass : μ (B.box C ξ r i) ≠ 0)
    (hBand : μ (C.chart (B.z i) '' boundaryLayer (B.hat ξ r i) l) ≤
      ENNReal.ofReal ε * μ (B.box C ξ r i))
    (hPesin : μ (B.box C ξ r i ∩ (C.pesinSet τ)ᶜ) ≤ ENNReal.ofReal ε * μ (B.box C ξ r i)) :
    ∃ K ⊆ B.goodCenters C ξ r l τ i, IsCompact K ∧
      μ (B.box C ξ r i \ K) ≤ ENNReal.ofReal (4 * ε) * μ (B.box C ξ r i) := by
  let G := B.goodCenters C ξ r l τ i
  let Q := B.box C ξ r i
  let L := C.chart (B.z i) '' boundaryLayer (B.hat ξ r i) l
  have hSub : Q \ G ⊆ L ∪ (Q ∩ (C.pesinSet τ)ᶜ) := by
    rintro y ⟨⟨p, hp, rfl⟩, hy⟩
    by_cases hP : C.chart (B.z i) p ∈ C.pesinSet τ
    · by_cases hL : p ∈ boundaryLayer (B.hat ξ r i) l
      · exact Or.inl (mem_image_of_mem _ hL)
      · exact (hy ⟨⟨p, ⟨hp, hL⟩, rfl⟩, hP⟩).elim
    · exact Or.inr ⟨mem_image_of_mem _ hp, hP⟩
  have hLoss : μ (Q \ G) ≤ ENNReal.ofReal (2 * ε) * μ Q := by
    calc
      _ ≤ μ L + μ (Q ∩ (C.pesinSet τ)ᶜ) := (measure_mono hSub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ε * μ Q + ENNReal.ofReal ε * μ Q := add_le_add hBand hPesin
      _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add hε.le hε.le]; congr 2; ring
  obtain ⟨K, hKG, hK, hL⟩ := exists_compact_centers_of_small_loss μ
    (BoxFamily.measurableSet_goodCenters_of_source hSrc) (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * ε)).ne'
    hMass hLoss
  refine ⟨K, hKG, hK, ?_⟩
  rwa [← ENNReal.ofReal_add (by positivity) (by positivity), show 2 * ε + 2 * ε = 4 * ε by ring] at hL

end Cores

section Assembly

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [StandardBorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
  {lam δ : ℝ} {du ds : ℕ} {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

/-- Assemble the complete good boxes and their Rokhlin kernel from the two
grids and the longitudinal unstable charts. The output includes the
measurable disintegration of the compactly seeded union from (P7). -/
theorem exists_eventual_goodBoxes_with_disintegration [Nontrivial (Coord du ds)]
    {τ ε e A α γ g₀ : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hεs : ε < 1 / 20)
    (he : 0 < e) (hA : 0 ≤ A) (hγ : 0 < γ) (hγα : γ ≤ α) (hγ₂ : γ ≤ C.α₂ / 2)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ g₀) (hRate : lam / 2 ≤ g₀ - 2 * δ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-g₀ * n) * ‖u - v‖)
    (hOpen : ∀ z ∈ C.reg, ball z (C.rad z ^ 2 / 2) ⊆
      C.chart z '' ball (0 : Coord du ds) (C.rad z / 2))
    {K : Set M} (hK : IsCompact K) (hKreg : K ⊆ C.pesinSet τ) (hKmass : 1 - ε ^ 3 < μ.real K)
    (hChange : ∀ x ∈ C.pesinSet τ, ∀ y ∈ C.pesinSet τ, dist x y < e →
      ∃ (F : Coord du ds ≃L[ℝ] Coord du ds) (a : Coord du ds),
        ‖(F : Coord du ds →L[ℝ] Coord du ds) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤
          A * dist x y ^ C.α₂ ∧
        ∀ p ∈ (C.chart x).source,
          F p + a ∈ (C.chart y).source ∧ C.chart y (F p + a) = C.chart x p)
    (hLocal : ∀ x ∈ C.pesinSet τ, ∀ y ∈ C.pesinSet τ, dist x y < e →
      ∃ g : Eu du → Eu ds, IsC1Hol α A g ∧
        g ((C.chart x).symm y).1 = ((C.chart x).symm y).2 ∧
        (∀ a, ‖fderiv ℝ g a‖ ≤ A *
          (‖a - ((C.chart x).symm y).1‖ ^ α + dist x y ^ C.α₂)) ∧
        (∀ q ∈ ball (0 : Coord du ds) (C.rad x), ‖q.1‖ < τ / 2 →
          C.chart x q ∈ C.localUnstable y (C.rad y) → q.2 = g q.1) ∧
        Nonempty (UnstablePlaqueInChart C x y τ g)) :
    ∃ D > 0, ∃ slope ≥ (0 : ℝ), ∀ l r ξ : ℕ → ℝ, BoxScales γ l r ξ →
      ∀ᶠ n in atTop, ∃ B : BoxFamily M du ds,
        IsGoodBoxFamily C τ (12 * ε) D γ (l n) (r n) (ξ n) B ∧
        Nonempty (B.PlaqueDisintegration C (ξ n) (r n) (l n) τ) ∧
        ∀ i, ∀ y ∈ B.goodCenters C (ξ n) (r n) (l n) τ i, ∃ g,
          IsC1Hol γ (2 * A) g ∧ BoxFamily.PlaqueChartData C B (ξ n) (r n) τ i y g ∧
          ∀ a ∈ chartCube (B.c i).1 (ξ n), ‖fderiv ℝ g a‖ ≤ slope * (ξ n) ^ γ := by
  classical
  let : Nonempty M := nonempty_of_isProbabilityMeasure μ
  have hInside := fun x hx p hp => ball_subset_chart_image_of_interior (I := I) C (x := x) hx (p := p) hp
  obtain ⟨D, hD, hGeom⟩ := exists_eventual_goodBoxes_geometry C hτ hε hεs he hA hγ hγ₂
    hOpen hInside hK hKreg hKmass hChange
  have hγ₂' : γ ≤ C.α₂ := by linarith only [hγ₂, C.α₂_pos]
  obtain ⟨slope, hSlope, hCross⟩ := eventually_crossing_plaques hτ he hA hγ hγα hγ₂' hLocal
  refine ⟨D, hD, slope, hSlope, ?_⟩
  intro l r ξ hs
  have hWidthLim : Tendsto (fun n => τ⁻¹ * (4 * ξ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hs.2.1.const_mul 4).const_mul τ⁻¹
  filter_upwards [hGeom l r ξ hs, hCross l r ξ hs, hWidthLim.eventually_lt_const (by positivity : 0 < τ ^ 2 / 4)]
    with n hGeomN hCrossN hWidth
  obtain ⟨N, z, c, hDisj, hP, hMass⟩ := hGeomN
  let B₀ : BoxFamily M du ds := ⟨N, z, c, fun _ => ∅⟩
  let G (i : Fin N) := B₀.goodCenters C (ξ n) (r n) (l n) τ i
  let Q (i : Fin N) := B₀.box C (ξ n) (r n) i
  have hξ : 0 < ξ n := (hs.1 n).2.2
  have hSrc (i : Fin N) : B₀.hat (ξ n) (r n) i ⊆ (C.chart (z i)).source :=
    (hP i).2.2.1.trans (C.ball_subset_source _ (hP i).1.1)
  have hBoxPos (i : Fin N) : μ (Q i) ≠ 0 := by
    have h : 0 < μ.real (Q i) := (show 0 < D * (ξ n) ^ (2 * (du + ds)) by positivity).trans_le
      (hP i).2.2.2.2.1
    intro heq
    simp only [measureReal_def, heq, ENNReal.toReal_zero, lt_self_iff_false] at h
  have hOfReal (S : Set M) : ENNReal.ofReal (μ.real S) = μ S :=
    ENNReal.ofReal_toReal (measure_ne_top μ S)
  have hBand (i : Fin N) : μ (C.chart (z i) '' boundaryLayer (B₀.hat (ξ n) (r n) i) (l n)) ≤
      ENNReal.ofReal (2 * ε) * μ (Q i) := by
    have h := ENNReal.ofReal_le_ofReal (hP i).2.2.2.2.2.1
    simpa only [Q, BoxFamily.hat, BoxFamily.box, B₀, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ε),
      hOfReal] using h
  have hPesin (i : Fin N) : μ (Q i ∩ (C.pesinSet τ)ᶜ) ≤ ENNReal.ofReal (2 * ε) * μ (Q i) := by
    have h := ENNReal.ofReal_le_ofReal (hP i).2.2.2.2.2.2
    simpa only [Q, BoxFamily.hat, BoxFamily.box, B₀, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ε),
      hOfReal] using h
  choose K' hK' hCompact hKL using fun i =>
    BoxFamily.exists_compact_box_centers (B := B₀) (i := i) (by positivity : 0 < 2 * ε)
      (hSrc i) (hBoxPos i) (hBand i) (hPesin i)
  let B : BoxFamily M du ds := ⟨N, z, c, K'⟩
  have hWidth2 : 2 * ξ n ≤ τ ^ 3 / 8 := by
    have H := mul_lt_mul_of_pos_left hWidth hτ
    rw [← mul_assoc τ τ⁻¹, mul_inv_cancel₀ hτ.ne', one_mul] at H
    nlinarith only [H]
  have hGeomPlaque (i : Fin N) :=
    hCrossN (z i) (hP i).1 (c i) (hP i).2.1.le
  have hGraphs (i : Fin N) (y : M) (hy : y ∈ B.goodCenters C (ξ n) (r n) (l n) τ i) :
      ∃ g, IsC1Hol γ (2 * A) g ∧ BoxFamily.PlaqueChartData C B (ξ n) (r n) τ i y g ∧
        ∀ a ∈ chartCube (c i).1 (ξ n), ‖fderiv ℝ g a‖ ≤ slope * (ξ n) ^ γ := by
    obtain ⟨⟨q, hq, hqy⟩, hyR⟩ := hy
    obtain ⟨g, hReg, hDg, hIn, hEq, hAt, hUnique, hW⟩ := (hGeomPlaque i).2.2 q hq y hyR hqy
    exact ⟨g, hReg, ⟨hW, fun a ha => ⟨ha, hIn a ha⟩, hEq, hUnique,
      ⟨q.1, hq.1.1, by rwa [hAt, Prod.eta]⟩⟩, hDg⟩
  have hCrossTrans (i : Fin N) (y : M) (hy : y ∈ B.goodCenters C (ξ n) (r n) (l n) τ i) :
      (B.plaqueOf C (ξ n) (r n) τ i y ∩ B.csTransversal C (ξ n) (r n) i).Nonempty := by
    obtain ⟨g, _, hg, _⟩ := hGraphs i y hy
    obtain ⟨q, hq, _⟩ := BoxFamily.existsUnique_csTransversal_mem_plaqueOf hξ (hSrc i) hg.inside hg.graph
    exact ⟨q, hq.2, hq.1⟩
  have hCoreUnion (i : Fin N) : K' i ⊆ B.plaqueUnion C (ξ n) (r n) (l n) τ i := by
    intro y hy
    have hg : y ∈ G i := hK' i hy
    have hyLocal : y ∈ C.localUnstable y τ :=
      ⟨0, ⟨C.zero_mem_chartUnstable y, by simpa using hτ⟩, C.chart_zero y hg.2.1⟩
    exact mem_iUnion₂.mpr ⟨y, ⟨hg, hy⟩, mem_iUnion.mpr
      ⟨hCrossTrans i y hg, ⟨hyLocal, (image_mono sdiff_subset) hg.1⟩⟩⟩
  refine ⟨B, ?_, ?_, hGraphs⟩
  · refine
      { center_mem := fun i => (hP i).1
        norm_c_lt := fun i => (hP i).2.1
        hat_subset := fun i => (hP i).2.2.1
        disjoint := hDisj
        measurableSet_box := fun i => (hP i).2.2.2.1.measurableSet
        mass := ?_
        cover := ?_
        boundary := ?_
        pesin := ?_
        centerCore_compact := hCompact
        centerCore_subset := hK'
        plaque_graph := ?_
        plaque_eq_or_disjoint := ?_
        plaques_cover := ?_ }
    · intro i
      have h := ENNReal.ofReal_le_ofReal (hP i).2.2.2.2.1
      simpa only [BoxFamily.box, BoxFamily.hat, B, hOfReal] using h
    · apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
        (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ (Q i))).mp
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - 12 * ε),
        ENNReal.toReal_sum (fun i _ => measure_ne_top μ (Q i))]
      exact hMass
    · intro i
      refine (hBand i).trans ?_
      change ENNReal.ofReal (2 * ε) * μ (Q i) ≤ ENNReal.ofReal (12 * ε) * μ (Q i)
      gcongr
      linarith only [hε]
    · intro i
      refine (hPesin i).trans ?_
      change ENNReal.ofReal (2 * ε) * μ (Q i) ≤ ENNReal.ofReal (12 * ε) * μ (Q i)
      gcongr
      linarith only [hε]
    · intro i y hy
      obtain ⟨g, hg, hG, _⟩ := hGraphs i y hy
      exact ⟨2 * A, g, hg, fun a ha => (hG.inside a ha).2, hG.graph⟩
    · intro i y hy y' hy'
      obtain ⟨g, _, hG, _⟩ := hGraphs i y hy
      obtain ⟨g', _, hG', _⟩ := hGraphs i y' hy'
      let a := Real.sqrt (du + 1)
      let a' := Real.sqrt (ds + 1)
      have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
      have hBox : B.hat (ξ n) (r n) i = euclideanRectangle (c i) (ξ n / a) (r n / a') := by
        simp only [BoxFamily.hat, boxSet, chartCube, euclideanRectangle, B, a, a', Fintype.card_fin]
      have hBase : chartCube (c i).1 (ξ n) = euclideanCube (c i).1 (ξ n / a) := by
        simp only [chartCube, a, Fintype.card_fin]
      have hWidth' : (2 * Real.sqrt (du + 1)) * (ξ n / a) ≤ τ ^ 3 / 8 := by
        change (2 * a) * (ξ n / a) ≤ _
        rwa [mul_assoc, mul_div_cancel₀ _ ha.ne']
      have hIn (a₀ : Eu du) (ha₀ : a₀ ∈ euclideanCube (c i).1 (ξ n / a)) :
          (a₀, g a₀) ∈ euclideanRectangle (c i) (ξ n / a) (r n / a') := by
        rw [← hBox]
        exact hG.inside a₀ (hBase.symm ▸ ha₀)
      have hIn' (a₀ : Eu du) (ha₀ : a₀ ∈ euclideanCube (c i).1 (ξ n / a)) :
          (a₀, g' a₀) ∈ euclideanRectangle (c i) (ξ n / a) (r n / a') := by
        rw [← hBox]
        exact hG'.inside a₀ (hBase.symm ▸ ha₀)
      obtain ⟨W⟩ := hG.transport
      obtain ⟨W'⟩ := hG'.transport
      have hh := rectangular_plaques_eq_or_disjoint (I := I) hτ (div_pos hξ ha) hδ hGap hRate hBack
        (hP i).1 hy.2 hy'.2 W W' hWidth' (hBox ▸ (hGeomPlaque i).1)
        (fun a₀ ha₀ => (hGeomPlaque i).2.1 a₀ (hBase.symm ▸ ha₀)) hIn hIn' hG.unique hG'.unique
      simpa only [BoxFamily.plaqueOf, BoxFamily.box, hBox] using hh
    · intro i
      have hSub : Q i ∩ (B.plaqueUnion C (ξ n) (r n) (l n) τ i)ᶜ ⊆ Q i \ K' i :=
        inter_subset_inter_right _ (compl_subset_compl.mpr (hCoreUnion i))
      refine (measure_mono hSub).trans ((hKL i).trans ?_)
      change ENNReal.ofReal (4 * (2 * ε)) * μ (Q i) ≤ ENNReal.ofReal (12 * ε) * μ (Q i)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith only [hε])) _
  · apply BoxFamily.exists_plaque_disintegration hDisj
    intro i
    exact BoxFamily.exists_measurable_plaque_index hτ hξ hδ hGap hRate (hP i).1
      (hCompact i) (hK' i) hWidth (hGeomPlaque i).1 (hGeomPlaque i).2.1 hBack
      (fun y hy => by obtain ⟨g, _, hG, _⟩ := hGraphs i y hy.1; exact ⟨g, hG⟩)

/-- The geometry of Lemma 3.1 for genuine coherent Lyapunov charts. The
geometric Hölder exponent is chosen before the two grids and their scales.
The resulting family also supplies its own measurable disintegration. -/
theorem exists_goodBoxes_geometry_of_coherent_below (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ du ds : ℕ,
      ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
        HasCoherentAffineCharts (I := I) C → 0 < du →
        ∀ γₘ > 0, ∃ γ ∈ Ioc 0 γₘ, ∀ ε > 0, ∀ τMax > 0,
          ∃ τ ∈ Ioo 0 τMax, ∃ D > 0, ∃ H ≥ (0 : ℝ), ∃ S ≥ (0 : ℝ),
            ∀ l r ξ : ℕ → ℝ, BoxScales γ l r ξ → ∀ᶠ n in atTop,
              ∃ B : BoxFamily M du ds,
                IsGoodBoxFamily C τ ε D γ (l n) (r n) (ξ n) B ∧
                Nonempty (B.PlaqueDisintegration C (ξ n) (r n) (l n) τ) ∧
                ∀ i, ∀ y ∈ B.goodCenters C (ξ n) (r n) (l n) τ i, ∃ g,
                  IsC1Hol γ H g ∧ BoxFamily.PlaqueChartData C B (ξ n) (r n) τ i y g ∧
                  ∀ a ∈ chartCube (B.c i).1 (ξ n), ‖fderiv ℝ g a‖ ≤ S * (ξ n) ^ γ := by
  obtain ⟨δa, hδa, hA⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  obtain ⟨δb, hδb, hB⟩ :=
    unstable_plaque_graph_in_chart_uniform_exponent (T' := T) (μ := μ) hlam
  have hc : ContinuousAt (fun q : ℝ => 3 * q + Real.sqrt q) 0 := by fun_prop
  have hc' : ∀ᶠ q in 𝓝 (0 : ℝ), 3 * q + Real.sqrt q < lam / 2 :=
    hc.eventually_lt_const (by simpa using half_pos hlam)
  obtain ⟨δc, hδc, hRate⟩ := Metric.mem_nhds_iff.mp hc'
  let δ₀ := min δa (min δb δc)
  refine ⟨δ₀, lt_min hδa (lt_min hδb hδc), ?_⟩
  intro δ hδ du ds C hC hdu γₘ hγₘ
  let : Nonempty (Fin du) := ⟨⟨0, hdu⟩⟩
  let : Nontrivial (Coord du ds) := inferInstance
  have hδa' : δ ∈ Ioo 0 δa := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hδb' : δ ∈ Ioo 0 δb := ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hδc' : δ ∈ ball (0 : ℝ) δc := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
    exact hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hRates := hRate hδc'
  change 3 * δ + Real.sqrt δ < lam / 2 at hRates
  let g₀ := lam - Real.sqrt δ
  have hGap : 3 * δ ≤ g₀ := by dsimp [g₀]; linarith
  have hExp : lam / 2 ≤ g₀ - 2 * δ := by dsimp [g₀]; linarith [hδ.1]
  obtain ⟨_, _, _, hA2⟩ := hA δ hδa' T.toHomeomorph μ du ds C
  have hBack (x : M) (hx : x ∈ C.reg) :=
    (hA2 x hx).choose_spec.2.2.2.2.2
  obtain ⟨α, hα, τ₁, hτ₁, hGraph⟩ := hB δ hδb' du ds C hC
  obtain ⟨τ₂, hτ₂, hTrans⟩ := exists_affine_transitions_of_coherent (I := I) hC
  let γ := min γₘ (min (α / 2) (C.α₂ / 2))
  have hγ : 0 < γ := lt_min hγₘ (lt_min (half_pos hα) (half_pos C.α₂_pos))
  have hγα : γ ≤ α := ((min_le_right _ _).trans (min_le_left _ _)).trans (half_le_self hα.le)
  have hγ₂ : γ ≤ C.α₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨γ, ⟨hγ, min_le_left _ _⟩, ?_⟩
  intro ε hε τMax hτMax
  let η := min (ε / 12) (1 / 40)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηs : η < 1 / 20 := (min_le_right _ _).trans_lt (by norm_num)
  have hηε : 12 * η ≤ ε := by linarith only [show η ≤ ε / 12 from min_le_left _ _]
  obtain ⟨τ, hτ, K, hKreg, hK, hKmass⟩ :=
    exists_compact_large_pesin_set C (pow_pos hη 3) (lt_min hτ₁ (lt_min hτ₂ hτMax))
  obtain ⟨e₁, A₁, he₁, hLocal⟩ := hGraph τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨e₂, he₂, A₂, hA₂, hCoord⟩ := hTrans τ
    ⟨hτ.1, hτ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  let e := min e₁ e₂
  let A := max A₁ A₂
  have hA₀ : 0 ≤ A := hA₂.trans (le_max_right _ _)
  have hOpen (x : M) (hx : x ∈ C.reg) : ball x (C.rad x ^ 2 / 2) ⊆
      C.chart x '' ball (0 : Coord du ds) (C.rad x / 2) := by
    have hr := C.rad_pos x hx
    have hh := chartOpen_of_riemannian (I := I) C x hx 0 (C.rad x / 2) (half_pos hr)
      (ball_subset_ball (half_le_self hr.le))
    have hEq : C.rad x * (C.rad x / 2) = C.rad x ^ 2 / 2 := by ring
    simpa only [C.chart_zero x hx, hEq] using hh
  obtain ⟨D, hD, S, hS, hComplete⟩ :=
    exists_eventual_goodBoxes_with_disintegration (C := C) hτ.1 hη hηs (lt_min he₁ he₂)
      hA₀ hγ hγα hγ₂ hδ.1.le hGap hExp
      (fun x hx u hu v hv n => by
        simpa only [g₀, show -(lam - Real.sqrt δ) = -lam + Real.sqrt δ by ring] using
          hBack x hx u hu v hv n)
      hOpen hK hKreg hKmass
      (fun x hx y hy hxy => by
        obtain ⟨F, a, hF, _, hT⟩ := hCoord y hy x hx ((dist_comm y x).trans_lt
          (hxy.trans_le (min_le_right _ _)))
        rw [dist_comm y x] at hF
        exact ⟨F, a, hF.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)),
          fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩⟩)
      (fun x hx y hy hxy => by
        obtain ⟨g, hReg, hAt, hDer, _, hUnique, hW⟩ :=
          hLocal x hx y hy (hxy.trans_le (min_le_left _ _))
        have hA' : A₁ ≤ A := le_max_left _ _
        refine ⟨g, ⟨hReg.1, fun a => (hReg.2.1 a).trans hA', fun a b =>
          (hReg.2.2 a b).trans (mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg (norm_nonneg _) _))⟩,
          hAt, fun a => (hDer a).trans (mul_le_mul_of_nonneg_right hA' (by positivity)), hUnique, hW⟩)
  have hτBelow : τ ∈ Ioo 0 τMax := ⟨hτ.1, hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨τ, hτBelow, D, hD, 2 * A, by positivity, S, hS, ?_⟩
  intro l r ξ hs
  filter_upwards [hComplete l r ξ hs] with n hn
  obtain ⟨B, hB, hDisintegrate, hGraphs⟩ := hn
  refine ⟨B, ?_, hDisintegrate, hGraphs⟩
  refine { hB with cover := ?_, boundary := ?_, pesin := ?_, plaques_cover := ?_ }
  · exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left hηε 1)).trans_lt hB.cover
  · intro i
    exact (hB.boundary i).trans (by gcongr)
  · intro i
    exact (hB.pesin i).trans (by gcongr)
  · intro i
    exact (hB.plaques_cover i).trans (by gcongr)


/-- The geometric good boxes and their disintegration with a positive Pesin level. -/
theorem exists_goodBoxes_geometry_of_coherent (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ du ds : ℕ,
      ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
        HasCoherentAffineCharts (I := I) C → 0 < du →
        ∀ γₘ > 0, ∃ γ ∈ Ioc 0 γₘ, ∀ ε > 0,
          ∃ τ > 0, ∃ D > 0, ∃ H ≥ (0 : ℝ), ∃ S ≥ (0 : ℝ),
            ∀ l r ξ : ℕ → ℝ, BoxScales γ l r ξ → ∀ᶠ n in atTop,
              ∃ B : BoxFamily M du ds,
                IsGoodBoxFamily C τ ε D γ (l n) (r n) (ξ n) B ∧
                Nonempty (B.PlaqueDisintegration C (ξ n) (r n) (l n) τ) ∧
                ∀ i, ∀ y ∈ B.goodCenters C (ξ n) (r n) (l n) τ i, ∃ g,
                  IsC1Hol γ H g ∧ BoxFamily.PlaqueChartData C B (ξ n) (r n) τ i y g ∧
                  ∀ a ∈ chartCube (B.c i).1 (ξ n), ‖fderiv ℝ g a‖ ≤ S * (ξ n) ^ γ := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_goodBoxes_geometry_of_coherent_below (T := T) (μ := μ) hlam
  refine ⟨δ₀, hδ₀, fun δ hδ du ds C hC hdu γₘ hγₘ => ?_⟩
  obtain ⟨γ, hγ, h'⟩ := h δ hδ du ds C hC hdu γₘ hγₘ
  refine ⟨γ, hγ, fun ε hε => ?_⟩
  obtain ⟨τ, hτ, D, hD, H, hH, S, hS, hBoxes⟩ := h' ε hε 1 zero_lt_one
  exact ⟨τ, hτ.1, D, hD, H, hH, S, hS, hBoxes⟩

end Assembly

end RenormalisationCLT.Pesin.Maldonado
