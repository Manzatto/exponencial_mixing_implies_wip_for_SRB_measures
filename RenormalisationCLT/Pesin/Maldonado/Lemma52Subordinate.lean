import RenormalisationCLT.Pesin.Maldonado.Lemma52IntrinsicWhole
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyGoodBoxSubordination
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52IntrinsicPaths
import RenormalisationCLT.Pesin.UnstableHolonomyExhaustion

/-! The whole unstable plaques also contain intrinsic neighborhoods
at almost every point for the restricted measure. -/

open Set Filter Topology Metric Manifold MeasureTheory ProbabilityTheory Bundle
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

attribute [local irreducible] deltaOf

open PesinUnstable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [CompactSpace M] [ConnectedSpace M] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

set_option maxHeartbeats 1150000 in
/-- Whole plaques used for effective equidistribution are subordinate
to the intrinsic unstable manifolds on their exact measurable carrier. -/
theorem maldonado_lemma52_effective_whole_subordinate {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ L : M → ImmersedLeaf I M β, ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ ξ : ℕ → ℝ,
      (∀ k, 0 < ξ k) → SmallO (fun k => Real.exp (-(β₀ / (4 * Module.finrank ℝ E + 2) * k))) ξ →
      SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k))) →
      ∃ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds),
        HasAffineCharts (I := I) C ∧ HasCoherentAffineCharts (I := I) C ∧
        ∃ (τ Λ A : ℝ), 0 < τ ∧ 0 < Λ ∧ 0 < A ∧ ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ Dn : Lemma52Data C τ ε Λ (2 * τ⁻¹ ^ 2 + 1) ξ n,
          Dn.toUnstablePieces.HasMeasurableIndex ∧ (∀ w, IsPathConnected (Dn.piece w)) ∧
          (∀ w, ∃ y ∈ Dn.piece w, IsUnstableLeaf I M T.toHomeomorph y (L y) ∧
            Dn.piece w ⊆ (L y).ball (A * ξ ⌊ε * n⌋₊) ∧
            (L y).intrinsicEDiam (Dn.piece w) ≤ ENNReal.ofReal (2 * (A * ξ ⌊ε * n⌋₊)) ∧
            IsPathConnected ((L y).param ⁻¹' Dn.piece w)) ∧
          ∀ᵐ x ∂μ.restrict Dn.K, IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
            ∀ w, x ∈ Dn.piece w → Dn.piece w ⊆ globalUnstable T.toHomeomorph x ∧
              (L x).IsIntrinsicNhd (Dn.piece w) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨L, hL⟩ := exists_ae_contracted_intrinsic_unstable_neighborhood_with_path_lifts T μ hμ herg hlam
  obtain ⟨δₛ, hδₛ, hSub⟩ := exists_goodBox_plaque_subordination (I := I) (M := M) lam hlam.1
  obtain ⟨δᵦ, hδᵦ, hBack⟩ := exists_lemma52_pulledBack_plaque_bound (M := M) lam hlam.1
  let δ₀ := min δₛ δᵦ
  have hδ₀ : 0 < δ₀ := lt_min hδₛ hδᵦ
  obtain ⟨ε₀, hε₀, hAt⟩ := maldonado_lemma52_effective_whole_with_intrinsic_radius_and_origin
    T μ hμ herg hSRB β₀ C₀ hβ₀ hEM lam hlam L (hL.mono (fun _ hx => ⟨hx.1, hx.2.1⟩))
  let ε₁ := min ε₀ (min 1 δ₀)
  refine ⟨L, ε₁, lt_min hε₀ (lt_min zero_lt_one hδ₀), ?_⟩
  intro ε hε ξ hξ hMix hSlow
  have hεone : ε ≤ 1 := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd : deltaOf ε ∈ Ioo 0 δ₀ := ⟨deltaOf_pos hε.1,
    (deltaOf_le hε.1.le hεone).trans_lt
      (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨du, ds, C, hA, hCoherent, τ, Λ, A, hτ, hΛ, hAPos, n₀, hData⟩ :=
    hAt ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ ξ hξ hMix hSlow
  obtain ⟨widthLocal, hWidthLocal, hLocal⟩ :=
    hSub _ ⟨hd.1, hd.2.trans_le (min_le_left _ _)⟩ T.toHomeomorph μ du ds C τ hτ
  obtain ⟨S, hS, hPlaqueDecay⟩ := hBack _ ⟨hd.1, hd.2.trans_le (min_le_right _ _)⟩ T.toHomeomorph μ du ds C τ hτ
  let width := min widthLocal (Real.exp (-deltaOf ε) * τ / S)
  have hWidth : 0 < width := lt_min hWidthLocal (div_pos (mul_pos (Real.exp_pos _) hτ) hS)
  let rate := deltaOf ε + 2 * Real.sqrt (deltaOf ε)
  have hRate : 0 < rate := add_pos_of_pos_of_nonneg hd.1 (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  have hExp : Tendsto (fun k : ℕ => Real.exp (-(rate * k))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hRate)
  have hξLim : Tendsto ξ atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => ξ k / Real.exp (-(rate * k))) atTop (𝓝 0) at hSlow
    have hProd := hSlow.mul hExp
    rw [mul_zero] at hProd
    exact hProd.congr' (Eventually.of_forall fun k => div_mul_cancel₀ _ (Real.exp_pos _).ne')
  have hTime : Tendsto (fun n : ℕ => ⌊ε * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε.1)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp ((hξLim.comp hTime).eventually_lt_const hWidth)
  refine ⟨du, ds, C, hA, hCoherent, τ, Λ, A, hτ, hΛ, hAPos, max n₀ n₁, ?_⟩
  intro n hn
  obtain ⟨Dn, hIndex, hConnected, hAnchor, hOrigin⟩ := hData n ((le_max_left _ _).trans_lt hn)
  obtain ⟨a, D, γ, l, r, w, B, hB, hr, hrw, hw, hGeom⟩ := hOrigin
  have hSmall : w < width := hw.trans_lt (hn₁ n ((le_max_right _ _).trans hn.le))
  have hSize : S * w ≤ Real.exp (-deltaOf ε) * τ := by
    rw [mul_comm]
    exact (le_div_iff₀ hS).mp (hSmall.le.trans (min_le_right _ _))
  refine ⟨Dn, hIndex, hConnected, ?_, ?_⟩
  · intro v
    obtain ⟨y, hy, hLeaf, hLift, hBall, hDiam⟩ := hAnchor v
    refine ⟨y, hy, hLeaf, hBall, hDiam, ?_⟩
    obtain ⟨i, z, hz, heq, g, hg, hGraph⟩ := hGeom v
    rw [heq] at hy ⊢
    apply hB.isPathConnected_preimage_plaque hlam.1 hA hg hGraph (L y) hLeaf.1 hy hLift
      (K := 4 * τ⁻¹ ^ 3 * w)
    intro p hp t
    have hy' := hPlaqueDecay hB hr hrw hSize i z hz y hy t
    have hp' := hPlaqueDecay hB hr hrw hSize i z hz p hp t
    rw [dist_comm] at hp'
    refine (dist_triangle _ ((⇑T.toHomeomorph.symm)^[t] z) _).trans ?_
    calc
      _ ≤ _ := add_le_add hy' hp'
      _ = _ := by ring
  · filter_upwards [hL.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    refine ⟨hx.1, fun v hv => ?_⟩
    obtain ⟨i, z, hz, heq, _⟩ := hGeom v
    obtain ⟨K, R, hR, hContract⟩ := hx.2.2
    rw [heq] at hv ⊢
    exact hLocal hB hr hrw (hSmall.trans_le (min_le_left _ _)) i z hz x hv (L x) hx.1.1 K R hR hContract

end RenormalisationCLT.Pesin.Maldonado
