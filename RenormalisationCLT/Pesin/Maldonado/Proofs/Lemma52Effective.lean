import RenormalisationCLT.Pesin.Maldonado.Proofs.ManifoldCharts
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesB1
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma51GoodBoxes
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52FixedTime
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52FullCrossings
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Scales
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52ErrorBudget

/-! Effective equidistribution and the uniform orbit bound of Lemma 5.2. -/

open Set Filter Topology Metric Manifold MeasureTheory ProbabilityTheory Bundle
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [CompactSpace M] [ConnectedSpace M] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- The retained pieces are entire good-box plaques of width at most the
given scale. Selecting labels preserves the source box and plaque. -/
def UnstablePieces.HasWholeGoodBoxPlaques {T : M ≃ₜ M} {μ : Measure M} {lam δ τ ε ρ : ℝ}
    {du ds : ℕ} {C : LyapunovCharts T μ lam δ du ds} (P : UnstablePieces C τ ε ρ)
    (width : ℝ) : Prop :=
  ∃ (a D γ l r ξ : ℝ) (B : BoxFamily M du ds),
    IsGoodBoxFamily C τ a D γ l r ξ B ∧ 0 < r ∧ r ≤ ξ ∧ ξ ≤ width ∧
      ∀ w, ∃ i, ∃ z ∈ B.goodCenters C ξ r l τ i,
        P.piece w = B.plaqueOf C ξ r τ i z ∧ ∃ g : Eu du → Eu ds, ContDiff ℝ 1 g ∧
          (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i z = hGraph (B.c i) ξ g

attribute [local irreducible] deltaOf

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Lemma 5.2 with the quantitative orbit bound, for the same affine charts
used in the construction of the equidistributed unstable partition. -/
theorem maldonado_lemma52_effective_with_good_box_plaques_of_density {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    (∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasAffineCharts (I := I) C → HasFullHolderCharts C.toLocalLyapunovCharts β →
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C → 0 < du →
      HasIndexedPlaqueDensity C) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ ξ : ℕ → ℝ, (∀ k, 0 < ξ k) →
      SmallO (fun k => Real.exp (-(β₀ / (4 * Module.finrank ℝ E + 2) * k))) ξ →
      SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k))) →
      ∃ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds),
        HasAffineCharts (I := I) C ∧ HasCoherentAffineCharts (I := I) C ∧
        ∃ (τ Λ : ℝ), 0 < τ ∧ 0 < Λ ∧ ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ Dn : Lemma52Data C τ ε Λ (2 * τ⁻¹ ^ 2 + 1) ξ n,
          Dn.toUnstablePieces.HasMeasurableIndex ∧ (∀ w, IsPathConnected (Dn.piece w)) ∧
          Dn.toUnstablePieces.HasWholeGoodBoxPlaques (ξ ⌊ε * n⌋₊) := by
  intro hSRBDensity
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : LocallyConnectedSpace H := I.toHomeomorph.symm.isQuotientMap.isCoinducing.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let hT : MeasurePreserving T.toHomeomorph μ μ := hμ
  let hEM' : EMBound 1 T.toHomeomorph μ C₀ β₀ := hEM
  obtain ⟨du, ds, hdu, hd, K₀, _, δC, hδC, hCharts⟩ :=
    exists_affineLyapunovCharts_of_smallestPositiveExponent_with_uniform_K T μ hμ herg lam hlam
  obtain ⟨δ₁, hδ₁, J₁, hJ₁, hD1⟩ :=
    exists_lemma51_for_goodBoxDisintegrations_with_labels (I := I) T.toHomeomorph μ hT lam hlam.1 K₀ du ds
  obtain ⟨δ₂, hδ₂, J₂, hJ₂, hCS⟩ :=
    exists_fakeCS_selectedFoliation (I := I) T.toHomeomorph μ hT lam hlam.1 K₀ du ds
  obtain ⟨δ₃, hδ₃, hCross⟩ := exists_lemma52_pulledBack_full_plaque (I := I) (M := M) lam hlam.1
  obtain ⟨δ₄, hδ₄, hDensity⟩ := hSRBDensity
  obtain ⟨δ₅, hδ₅, hBoxes⟩ := exists_goodBoxes_with_product_of_density_below (T := T.toDiffeomorph)
    (μ := μ) hlam.1
  let δ₀ := min δC (min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ 1)))))
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  let J₀ := max J₁ J₂
  obtain ⟨εP, hεP, hPrecision⟩ :=
    exists_lemma52_precision_budget (A := J₀ * du) (by have : 0 < J₀ := hJ₁.trans_le (le_max_left _ _); positivity) hδ₀
  let b := β₀ / (4 * ((du + ds : ℕ) : ℝ) + 2)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨u, c, Γ, hu, hc, hΓ, hΓ₁, hInter, hub, hBackRate⟩ :=
    exists_lemma52_boundary_rate_choices hb (half_pos hlam.1)
  obtain ⟨εR, hεR, hScales⟩ := exists_lemma52_scaleData_uniform hu hc hInter hub hΓ₁
  let εB := (lam / 2) / ((1 + Γ) * c)
  have hεB : 0 < εB := by dsimp [εB]; positivity [hlam.1]
  obtain ⟨K₁, hK₁⟩ := Manifold.exists_lipschitzWith_of_contMDiff T.toDiffeomorph T.toDiffeomorph.contMDiff
  let K := max K₁ (Real.exp 1).toNNReal
  have hLip : LipschitzWith K T.toHomeomorph := hK₁.weaken (le_max_left _ _)
  have hKexp : Real.exp 1 ≤ (K : ℝ) := by
    rw [← Real.coe_toNNReal _ (Real.exp_nonneg 1)]
    exact_mod_cast (le_max_right K₁ (Real.exp 1).toNNReal)
  have hK : 1 ≤ K := by exact_mod_cast (Real.one_le_exp_iff.mpr zero_le_one).trans hKexp
  have hLog : 1 ≤ Real.log K := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hKexp
  let ε₀ := min (1 / 128 : ℝ) (min εP (min εR εB))
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  refine ⟨ε₀, hε₀, fun ε hε ξ hξ hMix _ => ?_⟩
  have hεLim : ε < 1 / 128 ∧ ε < εP ∧ ε < εR ∧ ε < εB := by
    simpa only [ε₀, lt_min_iff] using hε.2
  obtain ⟨hεone, he, hη, hProduct, hδ, hJac⟩ := hPrecision ε ⟨hε.1, hεLim.2.1⟩
  let δ := deltaOf ε
  let p := ε ^ 8
  let e := p / 128
  let a := e ^ 1000
  let s₀ := e ^ 2000
  let η₀ := s₀ / 32
  let t := ε ^ 2 / 128
  let θ := t / 64
  obtain ⟨hp, hpε, hpt, hp₂, hθ, hs, hsa, h8, hat, ha₁, hs₁, hLoss, hePow, ha₁₀, h10⟩ :=
    lemma52_final_error_budget ⟨hε.1, hεLim.1⟩
  change 0 < η₀ at hη
  change (1 + η₀) ^ 5 ≤ 1 + s₀ at hProduct
  change J₀ * du * δ < Real.log (1 + η₀) / 2 at hJac
  change a + e ^ 2 + (1 + a) ^ 2 * (1 + η₀) ^ 2 * θ ≤ t at hLoss
  generalize hη_eq : η₀ = η at hη hProduct hJac hLoss
  clear hη_eq η₀
  change 0 < s₀ at hs
  change s₀ ≤ a at hsa
  change 8 * s₀ < a at h8
  change s₀ < 1 / 2 at hs₁
  generalize hs_eq : s₀ = s at hs hsa h8 hs₁ hProduct
  clear hs_eq s₀
  have ha : 0 < a := pow_pos he.1 1000
  have hδLimits : δ < δC ∧ δ < δ₁ ∧ δ < δ₂ ∧ δ < δ₃ ∧ δ < δ₄ ∧ δ < δ₅ ∧ δ < 1 := by
    simpa only [δ₀, lt_min_iff] using hδ.2
  obtain ⟨C, hAff, hHolder, hCoh, hCollar, hCK⟩ := hCharts δ ⟨hδ.1, hδLimits.1⟩
  have hOpen := chartOpen_of_riemannian (I := I) C
  have hAffine := uniformAffineChartTransitions_of_coherent hCoh
  have hSmooth : UniformSmoothChartTransitions C := by
    obtain ⟨centre, frame, hChart, _⟩ := hCoh
    exact uniformSmoothChartTransitions_of_affine centre frame hChart
  obtain ⟨α₁, hα₁, hD1'⟩ := hD1 δ ⟨hδ.1, hδLimits.2.1⟩ C hCK hOpen hAffine hSmooth
  obtain ⟨α₂, hα₂, hCS'⟩ := hCS δ ⟨hδ.1, hδLimits.2.2.1⟩ C hCK hOpen hAffine hSmooth
  have hDense := hDensity δ ⟨hδ.1, hδLimits.2.2.2.2.1⟩ du ds C hAff hHolder hCoh hCollar hdu
  have hJac₁ : J₁ * du * δ < Real.log (1 + η) / 2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left J₁ J₂) (Nat.cast_nonneg du)) hδ.1.le).trans_lt hJac
  have hJac₂ : J₂ * du * δ < Real.log (1 + η) / 2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right J₁ J₂) (Nat.cast_nonneg du)) hδ.1.le).trans_lt hJac
  obtain ⟨τₘ, hτₘ, hAmbient⟩ :=
    exists_uniform_ambientVolumeComparison_of_coherent (I := I) (C := C) (η := η) hCoh hη
  obtain ⟨γ, hγ, hFactory⟩ := hBoxes δ ⟨hδ.1, hδLimits.2.2.2.2.2.1⟩ du ds C hCoh hDense hdu
    (min Γ (min α₁ α₂)) (lt_min hΓ (lt_min hα₁ hα₂))
  have hγΓ := hγ.2.trans (min_le_left _ _)
  have hγα := hγ.2.trans (min_le_right _ _)
  obtain ⟨τ, hτ, D, hD, Hölder, _, S, hS, hFactory'⟩ :=
    hFactory s hs (1 / 2) (by norm_num) η hη hProduct τₘ hτₘ
  obtain ⟨rA, hrA, hAmbient'⟩ := hAmbient τ hτ
  have hMix' : SmallO (fun k => Real.exp (-(b * k))) ξ := by
    simpa only [b, hd] using hMix
  obtain ⟨Scale, hCap, hMiddle⟩ := hScales ε ⟨hε.1, hεLim.2.2.1⟩ γ ⟨hγ.1, hγΓ⟩ ξ hξ hMix'
  let m (n : ℕ) := ⌊ε * n⌋₊
  let l := Scale.initialBoundary
  let r := Scale.initialWidth
  let ξ₁ := Scale.initialRadius
  let lb := Scale.middleBoundary
  let rb := Scale.middleWidth
  let ξb := Scale.middleRadius
  let lf := Scale.finalBoundary
  let rf := Scale.finalWidth
  let ξf := Scale.finalRadius
  have hMid (n : ℕ) : ξb n = Real.exp (-(c * n)) := by rw [show ξb n = _ from Scale.middleRadius_eq n, hMiddle]
  have hEnd (n : ℕ) : ξf n = Real.exp (-(ε * c / 4 * n)) := by rw [show ξf n = _ from Scale.finalRadius_eq n, hMiddle]
  have hInv₁ : SmallO (fun n => Real.exp (-(lam / 2 * n)) * ξb n) l := by
    have hCap' (n : ℕ) : ξ₁ n = min (ξ n) (Real.exp (-(u * n))) := hCap n
    have hW : SmallO (fun n => (min (ξ n) (Real.exp (-(u * n)))) ^ (1 + γ)) l := by
      simp_rw [← hCap']
      exact Scale.first.1.2.2.1
    simp_rw [hMid]
    refine smallO_lemma52_first_pulledBack_boundary hub hγ.1.le ?_ hξ
      (fun n => (Scale.first.1.1 n).1) hMix' hW
    exact (mul_le_mul_of_nonneg_right (add_le_add_right hγΓ 1) hb.le).trans hBackRate.le
  have hInv₂ : SmallO (fun n => Real.exp (-(lam / 2 * n)) * ξf n) (lb ∘ m) := by
    have hW : SmallO (fun n => ξb (m n) ^ (1 + γ)) (lb ∘ m) := Scale.second.1.2.2.1
    simp_rw [hMid] at hW
    simp_rw [hEnd]
    refine smallO_lemma52_second_pulledBack_boundary hc.le hε.1.le hγ.1.le ?_
      (fun n => (Scale.second.1.1 n).1) hW
    have hRate := (lt_div_iff₀ (show 0 < (1 + Γ) * c by positivity)).mp hεLim.2.2.2
    have hΓle := mul_le_mul_of_nonneg_right (add_le_add_right hγΓ 1) (mul_nonneg hc.le hε.1.le)
    change ε * ((1 + Γ) * c) < lam / 2 at hRate
    nlinarith only [hRate, hΓle, mul_pos hε.1 hc]
  let SourceData (k : ℕ) (B : BoxFamily M du ds) : Prop :=
    IsGoodBoxFamily C τ s D γ (l k) (r k) (ξ₁ k) B ∧
      ∀ i, ∀ y ∈ B.goodCenters C (ξ₁ k) (r k) (l k) τ i, ∃ g : Eu du → Eu ds, ContDiff ℝ 1 g ∧
        (C.chart (B.z i)).symm '' B.plaqueOf C (ξ₁ k) (r k) τ i y = hGraph (B.c i) (ξ₁ k) g
  have hInitial : ∀ᶠ k in atTop, ∃ B : BoxFamily M du ds,
      IsGoodBoxFamily C τ a D γ (l k) (r k) (ξ₁ k) B ∧ SourceData k B ∧
      ∃ (Q : PlaqueDisintegration C B (ξ₁ k) (r k) (l k) τ) (A : ℝ),
        A ≤ 1 / 2 ∧ P8On Q γ A η a (du + ds) :=
    (hFactory' l r ξ₁ Scale.first.1).mono (fun _ ⟨B, hB, ⟨Q, hP8⟩, hSlope⟩ =>
      ⟨B, hB.of_le_precision hsa, ⟨hB, fun i y hy => by
        obtain ⟨g, hReg, hGraph, _⟩ := hSlope i y hy
        exact ⟨g, hReg.1, hGraph.graph⟩⟩, Q, 1 / 2, le_rfl, hP8.of_le_precision hsa⟩)
  have hMiddleBoxes := hFactory' lb rb ξb Scale.first.2.1
  have hFinalBoxes := hFactory' lf rf ξf Scale.second.2.1
  obtain ⟨_, hFactors, hCover, hCut⟩ :=
    lemma51_selection_precision_of_le hp (hpε.trans hεone.le) he.1 le_rfl
  obtain ⟨Λ, hΛ, N₁, hFirst⟩ := hD1' τ hτ.1 e he η hη hJac₁ D hD β₀ γ S hγ.1
    (hγα.trans (min_le_left _ _)) hS C₀ hEM' l r ξ₁ lb rb ξb Scale.first hInv₁
    SourceData hInitial
    p hp (hpε.trans hεone.le) hFactors hCover hCut
  obtain ⟨N₂, hSecond⟩ := hCS' τ hτ.1 e he η hη hJac₂ D hD β₀ γ S hγ.1
    (hγα.trans (min_le_right _ _)) hS (lb ∘ m) (rb ∘ m) (ξb ∘ m) lf rf ξf Scale.second hInv₂
  obtain ⟨NM, hMix2⟩ := GoodBoxesMixing.goodBoxes_mixing_with_chartOpen_at_precision
    T.toHomeomorph μ β₀ C₀ hEM' lam δ du ds C hOpen γ (e ^ 10) a (pow_pos he.1 _) ha ha₁₀ h10
    (lb ∘ m) (rb ∘ m) (ξb ∘ m) lf rf ξf Scale.second.1 Scale.second.2.1
    Scale.second.smallO_goodBoxes_mixing τ hτ.1 D hD
  obtain ⟨R, _, hFull⟩ := hCross δ ⟨hδ.1, hδLimits.2.2.2.1⟩ T.toHomeomorph μ du ds C τ hτ.1
  have hFullScales := eventually_lemma52_full_crossing_scales (δ := δ) (Λ := R)
    hτ.1 hlam.1 Scale.first.1 Scale.first.2.1 hInv₁
  have hm : Tendsto m atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε.1)
  have hWidth := Scale.effectiveWidth (2 * τ⁻¹) (by positivity [hτ.1])
  have hSize : Tendsto (fun n => (2 * τ⁻¹ ^ 2 + 1) * ξb (m n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, ξb] using
      (Scale.first.2.1.2.1.comp hm).const_mul (2 * τ⁻¹ ^ 2 + 1)
  have hhe : e ^ 2 < 1 := (pow_le_pow_left₀ he.1.le he.2.le 2).trans_lt (by norm_num)
  have hAll : ∀ᶠ n in atTop, ∃ Dn : Lemma52Data C τ ε Λ (2 * τ⁻¹ ^ 2 + 1) ξ n,
      Dn.toUnstablePieces.HasMeasurableIndex ∧ (∀ w, IsPathConnected (Dn.piece w)) ∧
          Dn.toUnstablePieces.HasWholeGoodBoxPlaques (ξ ⌊ε * n⌋₊) := by
    filter_upwards [hm.eventually_gt_atTop N₁, eventually_gt_atTop N₂, eventually_gt_atTop NM,
      hm.eventually hMiddleBoxes, hFinalBoxes, hm.eventually hFullScales, hWidth,
      hSize.eventually_lt_const hrA] with n hn₁ hn₂ hnM hMb hFb hFullSc hWidth' hSize'
    obtain ⟨Bb, hBb, ⟨Q, hQ⟩, hSlopeB⟩ := hMb
    obtain ⟨Bf, hBf, _, hSlopeF⟩ := hFb
    have hBb' := hBb.of_le_precision hsa
    have hBf' := hBf.of_le_precision hsa
    obtain ⟨B, _, ⟨hB, hSourceSlope⟩, P₀, hPieces⟩ := hFirst (m n) hn₁ Bb hBb'
      (fun i y hy => by obtain ⟨g, hg, hChart, hDeriv⟩ := hSlopeB i y hy
                        exact ⟨g, hg.1.differentiable one_ne_zero, hChart.graph, hDeriv⟩)
    have hH := lemma52_badCrossingSet_bound hT (m n) hB hBb hs.le Q
    have hH' : μ (lemma52_badCrossingSet B Bb C τ (ξ₁ (m n)) (r (m n)) (l (m n))
          (ξb (m n)) (rb (m n)) (lb (m n)) Q (m n)) < ENNReal.ofReal a := by
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      exact (ENNReal.ofReal_lt_ofReal_iff ha).mpr (hH.2.trans_lt h8)
    obtain ⟨P, q, lift, hq, hFiber, hPiece, _, hHP, hE1⟩ := hPieces _ hH.1 hH'
    obtain ⟨J, hJ, hSel⟩ := hSecond n hn₂ Bb Bf hBb' hBf'
      (fun i y hy => by obtain ⟨g, hg, hChart, hDeriv⟩ := hSlopeF i y hy
                        exact ⟨g, hg.1.differentiable one_ne_zero, hChart.graph, hDeriv⟩)
      (1 / 2) η hη.le Q (hQ.of_le_precision hsa) (hMix2 n hnM Bb Bf hBb' hBf')
    obtain ⟨hrξ, hrbξ, hRad, hRadb, hlSmall, hNorm, hShift, hBack⟩ := hFullSc
    have hSpos := Scale.first.1.1 (m n)
    have hMbpos := Scale.first.2.1.1 (m n)
    have hFull' := hFull hB hBb hSpos.2.1 hrξ hMbpos.2.1 hrbξ
      hRad hRadb hSpos.1 hlSmall hNorm (m n) hShift hBack
    have hResult := exists_lemma52Data_of_refined_good_boxes hT n P q hq hFiber
      (mul_le_mul_of_nonneg_left (Scale.initial_le (m n)) hΛ.le) hε.1 hεone.le hp hpε rfl hpt hp₂
      ha.le hat hs.le hsa hs₁ (fun w => P₀.boxIndex (lift w)) (fun w => P₀.ctr (lift w))
      (fun w => (P₀.centers (lift w)).1.1) hPiece hB hBb hτ.1 hSpos.2.2 hMbpos.2.2 Q hFull' hHP hE1 J
      (by exact (sub_le_sub_left hePow 1).trans_lt hJ)
    have hExtract : _ := hResult (by
      intro j hj
      obtain ⟨Ij, Good, _, hGood, hGU, hSat, hMass, _, hF1, hF2, hF3⟩ := hSel j hj
      have hHat : Bb.hat (ξb (m n)) (rb (m n)) j ⊆ ball 0 rA := by
        intro u hu
        apply mem_ball_zero_iff.mpr
        calc
          _ < ‖Bb.c j‖ + ξb (m n) := GoodBoxesMixing.norm_lt_of_mem_boxSet hMbpos.2.2 hrbξ hu
          _ ≤ (2 * τ⁻¹ ^ 2 + 1) * ξb (m n) := by
            rw [add_mul, one_mul]
            exact add_le_add (hBb.norm_c_lt j).le le_rfl
          _ < _ := hSize'
      exact exists_lemma52_refined_box hBb' hBf' hτ.1 hMbpos.2.1 hMbpos.2.2 hdu hD hLip hK
        (hδLimits.2.2.2.2.2.2.le.trans hLog) (by simpa only [mul_assoc] using hWidth') hη.le
        ⟨ha.le, ha₁⟩ hθ.1 hθ.2 hhe hLoss Q (hQ.of_le_precision hsa) hGood hMass hGU hSat hF1 hF2 hF3
        (fun A hA hABox => hAmbient' Bb j (hBb.center_mem j) hHat hA hABox))
    obtain ⟨Dn, hIndex, hConn, transport, hTransport⟩ := hExtract
    refine ⟨Dn, hIndex, hConn, s, D, γ, l (m n), r (m n), ξ₁ (m n), B, hB, hSpos.2.1,
      hrξ, ?_, fun w => ?_⟩
    · exact Scale.initial_le (m n)
    · refine ⟨P₀.boxIndex (lift (transport w)), P₀.ctr (lift (transport w)),
        (P₀.centers (lift (transport w))).1.1, ?_⟩
      refine ⟨(hTransport w).trans (hPiece (transport w)), ?_⟩
      exact hSourceSlope _ _ (P₀.centers (lift (transport w))).1.1

  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hAll
  exact ⟨du, ds, C, hAff, hCoh, τ, Λ, hτ.1, hΛ, n₀, fun n hn => hn₀ n hn.le⟩

/-- The connected-plate form of the effective equidistribution theorem. -/
theorem maldonado_lemma52_effective_whole_of_density {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    (∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasAffineCharts (I := I) C → HasFullHolderCharts C.toLocalLyapunovCharts β →
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C → 0 < du →
      HasIndexedPlaqueDensity C) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ ξ : ℕ → ℝ, (∀ k, 0 < ξ k) →
      SmallO (fun k => Real.exp (-(β₀ / (4 * Module.finrank ℝ E + 2) * k))) ξ →
      SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k))) →
      ∃ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds),
        HasAffineCharts (I := I) C ∧ HasCoherentAffineCharts (I := I) C ∧
        ∃ (τ Λ : ℝ), 0 < τ ∧ 0 < Λ ∧ ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ Dn : Lemma52Data C τ ε Λ (2 * τ⁻¹ ^ 2 + 1) ξ n,
          Dn.toUnstablePieces.HasMeasurableIndex ∧ ∀ w, IsPathConnected (Dn.piece w) := by
  intro hDensity
  obtain ⟨ε₁, hε₁, h⟩ := maldonado_lemma52_effective_with_good_box_plaques_of_density
    T μ hμ herg β₀ C₀ hβ₀ hEM lam hlam hDensity
  refine ⟨ε₁, hε₁, fun ε hε ξ hξ hMix hSmall => ?_⟩
  obtain ⟨du, ds, C, hA, hC, τ, Λ, hτ, hΛ, n₀, hData⟩ := h ε hε ξ hξ hMix hSmall
  exact ⟨du, ds, C, hA, hC, τ, Λ, hτ, hΛ, n₀, fun n hn => by
    obtain ⟨Dn, hIndex, hConn, _⟩ := hData n hn
    exact ⟨Dn, hIndex, hConn⟩⟩

/-- The bridge may additionally restrict the carrier to a prescribed
measurable conull set. -/
theorem maldonado_lemma52_effective_of_density {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    (∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasAffineCharts (I := I) C → HasFullHolderCharts C.toLocalLyapunovCharts β →
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C → 0 < du →
      HasIndexedPlaqueDensity C) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ ξ : ℕ → ℝ, (∀ k, 0 < ξ k) →
      SmallO (fun k => Real.exp (-(β₀ / (4 * Module.finrank ℝ E + 2) * k))) ξ →
      SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k))) →
      ∀ G : Set M, MeasurableSet G → μ Gᶜ = 0 →
      ∃ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds),
        HasAffineCharts (I := I) C ∧ HasCoherentAffineCharts (I := I) C ∧
        ∃ (τ Λ CB : ℝ), 0 < τ ∧ 0 ≤ CB ∧ ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ Dn : Lemma52Data C τ ε Λ CB ξ n, Dn.K ⊆ G := by
  intro hDensity
  obtain ⟨ε₁, hε₁, hWhole⟩ :=
    maldonado_lemma52_effective_whole_of_density T μ hμ herg β₀ C₀ hβ₀ hEM lam hlam hDensity
  refine ⟨ε₁, hε₁, fun ε hε ξ hξ hlo hhi G hG hGnull => ?_⟩
  obtain ⟨du, ds, C, hAff, hCoh, τ, Λ, hτ, _, n₀, hData⟩ := hWhole ε hε ξ hξ hlo hhi
  refine ⟨du, ds, C, hAff, hCoh, τ, Λ, 2 * τ⁻¹ ^ 2 + 1, hτ, by positivity, n₀, fun n hn => ?_⟩
  obtain ⟨Dn, _⟩ := hData n hn
  obtain ⟨Dn', hDn', _, _⟩ := Dn.exists_cut_conull hG hGnull
  exact ⟨Dn', by rw [hDn']; exact inter_subset_right⟩

end RenormalisationCLT.Pesin.Maldonado
