import RenormalisationCLT.Pesin.Maldonado.Lemma52Connected
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Pruning
import RenormalisationCLT.Pesin.Maldonado.Proofs.IntrinsicPlaques

/-! Intrinsic radius control of the original connected plaques. -/

open Bundle Filter Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {β : ℝ}

/-- Diameter of the part of a leaf contained in an ambient set, measured
using lengths along the leaf. -/
def ImmersedLeaf.intrinsicEDiam (L : ImmersedLeaf I M β) (S : Set M) : ℝ≥0∞ :=
  @Metric.ediam _ L.pseudoEMetricSpace.toEDist (L.param ⁻¹' S)

theorem ImmersedLeaf.intrinsicEDiam_le_of_subset_ball
    (L : ImmersedLeaf I M β) {S : Set M} {r : ℝ} (hr : 0 ≤ r) (hS : S ⊆ L.ball r) :
    L.intrinsicEDiam S ≤ ENNReal.ofReal (2 * r) := by
  simp only [intrinsicEDiam, Metric.ediam, iSup_le_iff]
  exact fun _ ha _ hb => Maldonado.intrinsic_edist_le_of_subset_leafBall L hr hS ha hb

end RenormalisationCLT.Pesin

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

attribute [local irreducible] deltaOf

/-- The retained pieces are whole connected plaques indexed by a measurable
quotient map. Each plaque contains a Pesin point whose intrinsic unstable
ball of radius `A * ξ(n')` contains the plaque. The bound and the charts
are uniform in `n`. -/
theorem maldonado_lemma52_effective_whole_with_intrinsic_radius_and_origin {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam)
    (L : M → ImmersedLeaf I M β)
    (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
      UniformUnstablePathLift I T.toHomeomorph x (lam / 4) (L x).param) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ ξ : ℕ → ℝ, (∀ k, 0 < ξ k) →
      SmallO (fun k => Real.exp (-(β₀ / (4 * Module.finrank ℝ E + 2) * k))) ξ →
      SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k))) →
      ∃ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds),
        HasAffineCharts (I := I) C ∧ HasCoherentAffineCharts (I := I) C ∧
        ∃ (τ Λ A : ℝ), 0 < τ ∧ 0 < Λ ∧ 0 < A ∧ ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ Dn : Lemma52Data C τ ε Λ (2 * τ⁻¹ ^ 2 + 1) ξ n,
          Dn.toUnstablePieces.HasMeasurableIndex ∧ (∀ w, IsPathConnected (Dn.piece w)) ∧
          (∀ w, ∃ y ∈ Dn.piece w, IsUnstableLeaf I M T.toHomeomorph y (L y) ∧
            UniformUnstablePathLift I T.toHomeomorph y (lam / 4) (L y).param ∧
            Dn.piece w ⊆ (L y).ball (A * ξ ⌊ε * n⌋₊) ∧
            (L y).intrinsicEDiam (Dn.piece w) ≤ ENNReal.ofReal (2 * (A * ξ ⌊ε * n⌋₊))) ∧
          Dn.toUnstablePieces.HasWholeGoodBoxPlaques (ξ ⌊ε * n⌋₊) := by
  let Good (x : M) := IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
    UniformUnstablePathLift I T.toHomeomorph x (lam / 4) (L x).param
  let G : Set M := (toMeasurable μ {x | ¬ Good x})ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG0 : μ Gᶜ = 0 := by
    simp only [G, compl_compl, measure_toMeasurable]
    exact ae_iff.mp hL
  have hGG : ∀ x ∈ G, Good x := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  obtain ⟨δ₀, hδ₀, hRadius⟩ := localUnstable_subset_leafBall_of_pathLift T μ lam hlam.1
  obtain ⟨ε₀, hε₀, hBoxes⟩ := maldonado_lemma52_effective_with_good_box_plaques_of_density
    T μ hμ herg β₀ C₀ hβ₀ hEM lam hlam (exists_srb_indexedPlaqueDensity T μ hμ herg hSRB lam hlam)
  refine ⟨min ε₀ (min 1 δ₀), lt_min hε₀ (lt_min one_pos hδ₀), ?_⟩
  intro ε hε ξ hξ hFast hSlow
  have hδ : deltaOf ε ∈ Ioo 0 δ₀ := by
    have hε₁ : ε ≤ 1 := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεδ : ε < δ₀ := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨deltaOf_pos hε.1, (deltaOf_le hε.1.le hε₁).trans_lt hεδ⟩
  obtain ⟨du, ds, C, hA, hC, τ, Λ, hτ, hΛ, n₀, hData⟩ :=
    hBoxes ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ ξ hξ hFast hSlow
  obtain ⟨Θ, ρ₀, hρ₀, hBall⟩ := hRadius _ hδ du ds C hA τ hτ
  let rate := deltaOf ε + 2 * Real.sqrt (deltaOf ε)
  have hRate : 0 < rate := add_pos_of_pos_of_nonneg hδ.1 (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  have hExp : Tendsto (fun k : ℕ => Real.exp (-(rate * k))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hRate)
  have hξLim : Tendsto ξ atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => ξ k / Real.exp (-(rate * k))) atTop (𝓝 0) at hSlow
    have hProd := hSlow.mul hExp
    rw [mul_zero] at hProd
    exact hProd.congr' (Eventually.of_forall fun k => div_mul_cancel₀ _ (Real.exp_pos _).ne')
  have hTime : Tendsto (fun n : ℕ => ⌊ε * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε.1)
  let ρ (n : ℕ) := Λ * ξ ⌊ε * n⌋₊
  have hρLim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, Function.comp_apply, mul_zero] using (hξLim.comp hTime).const_mul Λ
  obtain ⟨n₁, h₁⟩ := eventually_atTop.mp (hρLim.eventually_lt_const hρ₀)
  let A := (|Θ| + 1) * Λ
  refine ⟨du, ds, C, hA, hC, τ, Λ, A, hτ, hΛ, by positivity, max n₀ n₁, ?_⟩
  intro n hn
  obtain ⟨Dn, hIndex, hConnected, hOrigin⟩ := hData n ((le_max_left _ _).trans_lt hn)
  let : MeasurableSpace Dn.Ξ := Dn.mΞ
  let : IsMarkovKernel Dn.cond := Dn.cond_isMarkov
  have hPNull : μ (Gᶜ ∩ Dn.K) = 0 :=
    measure_mono_null inter_subset_left hG0
  have hAnchors : ∀ᵐ w ∂Dn.ζ, ∃ y ∈ Dn.piece w, IsUnstableLeaf I M T.toHomeomorph y (L y) ∧
      UniformUnstablePathLift I T.toHomeomorph y (lam / 4) (L y).param ∧
      Dn.piece w ⊆ (L y).ball (A * ξ ⌊ε * n⌋₊) ∧
      (L y).intrinsicEDiam (Dn.piece w) ≤ ENNReal.ofReal (2 * (A * ξ ⌊ε * n⌋₊)) := by
    filter_upwards [Dn.toUnstablePieces.ae_cond_null hGm.compl hPNull] with w hw
    have hAeg : ∀ᵐ x ∂Dn.cond w, x ∈ G := ae_iff.mpr hw
    obtain ⟨y, hy, hyG⟩ := ((Dn.cond_piece w).and hAeg).exists
    have hLg := hGG y hyG
    have hρPos : 0 < ρ n := mul_pos hΛ (hξ _)
    have hρLe := (h₁ n ((le_max_right _ _).trans hn.le)).le
    have hBound : Θ * ρ n ≤ A * ξ ⌊ε * n⌋₊ := by
      calc
        Θ * ρ n ≤ (|Θ| + 1) * ρ n :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hρPos.le
        _ = _ := by simp only [A, ρ, mul_assoc]
    have hSub : Dn.piece w ⊆ (L y).ball (A * ξ ⌊ε * n⌋₊) :=
      (Dn.piece_subset w).trans ((hBall (Dn.center w) (Dn.center_mem w) (ρ n) hρPos hρLe y
        (Dn.piece_subset w hy) (L y) hLg.1.1 hLg.2).trans ((L y).ball_mono hBound))
    exact ⟨y, hy, hLg.1, hLg.2, hSub,
      (L y).intrinsicEDiam_le_of_subset_ball (mul_nonneg (by positivity) (hξ _).le) hSub⟩
  obtain ⟨Dn', lift, hIndex', _, hPiece, hAnchor⟩ := Dn.exists_prune_indices hIndex hAnchors
  refine ⟨Dn', hIndex', (fun w => ?_), (fun w => ?_), ?_⟩
  · rw [hPiece w]
    exact hConnected (lift w)
  · rw [hPiece w]
    exact hAnchor w

  · obtain ⟨a, D, γ, l, r, w, B, hB, hr, hrw, hw, hGeom⟩ := hOrigin
    refine ⟨a, D, γ, l, r, w, B, hB, hr, hrw, hw, fun v => ?_⟩
    rw [hPiece v]
    exact hGeom (lift v)

/-- Whole plaques with an exact measurable quotient, intrinsic diameter
control and Pesin anchors. -/
theorem maldonado_lemma52_effective_whole_with_intrinsic_radius {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam)
    (L : M → ImmersedLeaf I M β)
    (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
      UniformUnstablePathLift I T.toHomeomorph x (lam / 4) (L x).param) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ ξ : ℕ → ℝ, (∀ k, 0 < ξ k) →
      SmallO (fun k => Real.exp (-(β₀ / (4 * Module.finrank ℝ E + 2) * k))) ξ →
      SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k))) →
      ∃ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds),
        HasAffineCharts (I := I) C ∧ HasCoherentAffineCharts (I := I) C ∧
        ∃ (τ Λ A : ℝ), 0 < τ ∧ 0 < Λ ∧ 0 < A ∧ ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ Dn : Lemma52Data C τ ε Λ (2 * τ⁻¹ ^ 2 + 1) ξ n,
          Dn.toUnstablePieces.HasMeasurableIndex ∧ (∀ w, IsPathConnected (Dn.piece w)) ∧
          ∀ w, ∃ y ∈ Dn.piece w, IsUnstableLeaf I M T.toHomeomorph y (L y) ∧
            Dn.piece w ⊆ (L y).ball (A * ξ ⌊ε * n⌋₊) ∧
            (L y).intrinsicEDiam (Dn.piece w) ≤ ENNReal.ofReal (2 * (A * ξ ⌊ε * n⌋₊)) := by
  obtain ⟨ε₁, hε₁, h⟩ := maldonado_lemma52_effective_whole_with_intrinsic_radius_and_origin
    T μ hμ herg hSRB β₀ C₀ hβ₀ hEM lam hlam L hL
  refine ⟨ε₁, hε₁, fun ε hε ξ hξ hMix hSlow => ?_⟩
  obtain ⟨du, ds, C, hA, hC, τ, Λ, A, hτ, hΛ, hApos, n₀, hData⟩ := h ε hε ξ hξ hMix hSlow
  exact ⟨du, ds, C, hA, hC, τ, Λ, A, hτ, hΛ, hApos, n₀, fun n hn => by
    obtain ⟨Dn, hIndex, hConn, hAnchors, _⟩ := hData n hn
    refine ⟨Dn, hIndex, hConn, fun w => ?_⟩
    obtain ⟨y, hy, hLeaf, _, hBall, hDiam⟩ := hAnchors w
    exact ⟨y, hy, hLeaf, hBall, hDiam⟩⟩


end RenormalisationCLT.Pesin.Maldonado
