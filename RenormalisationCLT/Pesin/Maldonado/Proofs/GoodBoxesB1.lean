import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesComplete
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesDensityInput
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesP8Coherent

/-! Combining the good-box construction with the SRB density comparison. -/

open Set Filter Topology Metric MeasureTheory Manifold Bundle
open scoped ENNReal ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [SecondCountableTopology M] [StandardBorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
  {lam : ℝ}

/-- The good boxes of Lemma 3.1, with their Rokhlin kernel and the product
estimate. The indexed SRB density comparison supplies the conditional estimate. -/
theorem exists_goodBoxes_with_product_of_density_below (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ du ds : ℕ,
      ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
        HasCoherentAffineCharts (I := I) C → HasIndexedPlaqueDensity C → 0 < du →
        ∀ γₘ > 0, ∃ γ ∈ Ioc 0 γₘ, ∀ ε > 0, ∀ A > 0, ∀ η > 0,
          (1 + η) ^ 5 ≤ 1 + ε → ∀ τₘ > 0,
            ∃ τ ∈ Ioo 0 τₘ, ∃ D > 0, ∃ H ≥ (0 : ℝ), ∃ S ≥ (0 : ℝ),
            ∀ l r ξ : ℕ → ℝ, BoxScales γ l r ξ → ∀ᶠ n in atTop,
              ∃ B : BoxFamily M du ds,
                IsGoodBoxFamily C τ ε D γ (l n) (r n) (ξ n) B ∧
                (∃ P : B.PlaqueDisintegration C (ξ n) (r n) (l n) τ,
                  BoxFamily.P8On P γ A η ε (du + ds)) ∧
                ∀ i, ∀ y ∈ B.goodCenters C (ξ n) (r n) (l n) τ i, ∃ g,
                  IsC1Hol γ H g ∧ BoxFamily.PlaqueChartData C B (ξ n) (r n) τ i y g ∧
                  ∀ a ∈ chartCube (B.c i).1 (ξ n), ‖fderiv ℝ g a‖ ≤ S * (ξ n) ^ γ := by
  classical
  obtain ⟨δG, hδG, hGeom⟩ := exists_goodBoxes_geometry_of_coherent_below (T := T) (μ := μ) hlam
  obtain ⟨δU, hδU, hUnstable⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  refine ⟨min δG δU, lt_min hδG hδU, fun δ hδ du ds C hC hDensity hdu γₘ hγₘ => ?_⟩
  have hδG' : δ ∈ Ioo 0 δG := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hδU' : δ ∈ Ioo 0 δU := ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩
  obtain ⟨_, _, _, hU⟩ := hUnstable δ hδU' T.toHomeomorph μ du ds C
  have hCone (z : M) (hz : z ∈ C.reg) (p : Coord du ds) (hp : p ∈ C.chartUnstable z) :
      ‖p‖ ≤ ‖p.1‖ := by
    obtain ⟨g, hEq, hZero, _, hL, _⟩ := hU z hz
    have hp' : p.2 = g p.1 := by rwa [hEq] at hp
    have h := hL.dist_le_mul p.1 0
    rw [← hp', hZero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h
    exact max_le le_rfl h
  obtain ⟨τD, hτD, hDens⟩ := BoxFamily.exists_plaqueDisintegration_conditionalApprox hDensity hCone
  obtain ⟨γ, hγ, hGeometry⟩ := hGeom δ hδG' du ds C hC hdu γₘ hγₘ
  refine ⟨γ, hγ, fun ε hε A hA η hη hBudget τₘ hτₘ => ?_⟩
  obtain ⟨τP, hτP, hProducts⟩ := BoxFamily.exists_p8On_of_coherent_charts (γ := γ) hC hA hη hBudget
  obtain ⟨τ, hτ, D, hD, H, hH, S, hS, hComplete⟩ :=
    hGeometry ε hε (min (min τD τP) τₘ) (lt_min (lt_min hτD hτP) hτₘ)
  have hτDP := hτ.2.trans_le (min_le_left _ _)
  have hτD' : τ ∈ Ioo 0 τD := ⟨hτ.1, hτDP.trans_le (min_le_left _ _)⟩
  have hτP' : τ ∈ Ioo 0 τP := ⟨hτ.1, hτDP.trans_le (min_le_right _ _)⟩
  have hτBelow : τ ∈ Ioo 0 τₘ := ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
  obtain ⟨bD, hbD, hDensity'⟩ := hDens τ hτD' η hη
  obtain ⟨bP, hbP, ell, hEll, hProduct⟩ := hProducts τ hτP'
  refine ⟨τ, hτBelow, D, hD, H, hH, S, hS, fun l r ξ hs => ?_⟩
  have hNorm0 : Tendsto (fun n => (2 * τ⁻¹ ^ 2 + 1) * ξ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.2.1.const_mul (2 * τ⁻¹ ^ 2 + 1)
  have hDiam0 : Tendsto (fun n => τ⁻¹ * (2 * ξ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hs.2.1.const_mul 2).const_mul τ⁻¹
  have hSlope0 : Tendsto (fun n => S * (ξ n) ^ γ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hs.2.1.rpow_const_nhds_zero hγ.1).const_mul S
  filter_upwards [hComplete l r ξ hs, hNorm0.eventually_lt_const hbP,
    hDiam0.eventually_lt_const hbD, hSlope0.eventually_lt_const hEll,
    hs.2.2.2.2.eventually_lt_const one_pos, eventually_box_crossing_width (K := S) hs]
    with n hBoxes hNorm hDiam hSlope hWidths hCross
  obtain ⟨B, hB, ⟨P⟩, hGraphs⟩ := hBoxes
  obtain ⟨hl, hr, hξ⟩ := hs.1 n
  have hrξ := ((div_lt_one hξ).mp hWidths).le
  have hSmall (i : Fin B.N) : B.hat (ξ n) (r n) i ⊆ ball 0 bP := by
    intro p hp
    apply mem_ball_zero_iff.mpr
    calc
      _ < ‖B.c i‖ + ξ n := GoodBoxesMixing.norm_lt_of_mem_boxSet hξ hrξ hp
      _ ≤ (2 * τ⁻¹ ^ 2 + 1) * ξ n := by
        rw [add_mul, one_mul]
        exact add_le_add (hB.norm_c_lt i).le le_rfl
      _ < bP := hNorm
  have hSrc (i : Fin B.N) : B.hat (ξ n) (r n) i ⊆ (C.chart (B.z i)).source :=
    (hB.hat_subset i).trans (C.ball_subset_source _ (hB.center_mem i).1)
  have hOpen (i : Fin B.N) : IsOpen (B.box C (ξ n) (r n) i) :=
    (C.chart (B.z i)).isOpen_image_of_subset_source (GoodBoxesMixing.isOpen_boxSet _ _ _) (hSrc i)
  have hApprox := hDensity' B P hOpen (fun w =>
    (BoxFamily.diam_plaqueOf_le_of_good_box hB hτ.1 hξ hr hrξ (P.boxIndex w) (P.ctr w)).trans_lt hDiam)
  choose g hg hd hSlopeG using fun w : P.Ξ =>
    hGraphs (P.boxIndex w) (P.ctr w) (P.centers w).1.1
  have hMargin (w : P.Ξ) : MapsTo (g w) (closure (chartCube (B.c (P.boxIndex w)).1 (ξ n)))
      (chartCube (B.c (P.boxIndex w)).2 (r n)) := by
    let i := P.boxIndex w
    obtain ⟨a₀, ha₀, he₀⟩ := (hd w).center
    obtain ⟨p, hp, he⟩ := (P.centers w).1.1.1
    have hEq : (a₀, g w a₀) = p := (C.chart (B.z i)).injOn
      (hSrc i ((hd w).inside a₀ ha₀)) (hSrc i hp.1) (he₀.trans he.symm)
    have hCore : (a₀, g w a₀) ∈ boxSet (B.c i) (ξ n) (r n) \
        boundaryLayer (boxSet (B.c i) (ξ n) (r n)) (l n) := by
      rwa [hEq]
    exact BoxFamily.mapsTo_closure_chartCube_of_small_slope hξ hl
      (mul_nonneg hS (Real.rpow_nonneg hξ.le _)) hCore (hg w).1 (hSlopeG w) hCross
  refine ⟨B, hB, ⟨P, ?_⟩, hGraphs⟩
  refine hProduct P hB.disjoint hB.center_mem hSmall hξ hr (fun _ w => g w)
    (fun i w hw => by subst i; exact (hd w).graph)
    (fun _ w _ => (hg w).1)
    (fun i w hw a ha => by subst i; exact (hSlopeG w a ha).trans hSlope.le)
    (fun i w hw => by subst i; exact hMargin w) ?_
  intro i A hA'
  refine hApprox.mono fun w hw hwi => ?_
  subst i
  exact hw A hA'

/-- The good-box construction with a free choice of the Pesin block. -/
theorem exists_goodBoxes_with_product_of_density (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ du ds : ℕ,
      ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
        HasCoherentAffineCharts (I := I) C → HasIndexedPlaqueDensity C → 0 < du →
        ∀ γₘ > 0, ∃ γ ∈ Ioc 0 γₘ, ∀ ε > 0, ∀ A > 0, ∀ η > 0,
          (1 + η) ^ 5 ≤ 1 + ε → ∃ τ > 0, ∃ D > 0, ∃ H ≥ (0 : ℝ), ∃ S ≥ (0 : ℝ),
            ∀ l r ξ : ℕ → ℝ, BoxScales γ l r ξ → ∀ᶠ n in atTop,
              ∃ B : BoxFamily M du ds,
                IsGoodBoxFamily C τ ε D γ (l n) (r n) (ξ n) B ∧
                (∃ P : B.PlaqueDisintegration C (ξ n) (r n) (l n) τ,
                  BoxFamily.P8On P γ A η ε (du + ds)) ∧
                ∀ i, ∀ y ∈ B.goodCenters C (ξ n) (r n) (l n) τ i, ∃ g,
                  IsC1Hol γ H g ∧ BoxFamily.PlaqueChartData C B (ξ n) (r n) τ i y g ∧
                  ∀ a ∈ chartCube (B.c i).1 (ξ n), ‖fderiv ℝ g a‖ ≤ S * (ξ n) ^ γ := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_goodBoxes_with_product_of_density_below (T := T) (μ := μ) hlam
  refine ⟨δ₀, hδ₀, fun δ hδ du ds C hC hDensity hdu γₘ hγₘ => ?_⟩
  obtain ⟨γ, hγ, hγ'⟩ := h δ hδ du ds C hC hDensity hdu γₘ hγₘ
  refine ⟨γ, hγ, fun ε hε A hA η hη hBudget => ?_⟩
  obtain ⟨τ, hτ, hτ'⟩ := hγ' ε hε A hA η hη hBudget 1 one_pos
  exact ⟨τ, hτ.1, hτ'⟩

end RenormalisationCLT.Pesin.Maldonado
