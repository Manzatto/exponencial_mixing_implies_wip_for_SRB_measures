import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableAssembly
import RenormalisationCLT.Pesin.Maldonado.Proofs.ManifoldCharts

/-! Assemble genuine global unstable leaves in the fixed charts of the SRB construction. -/

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {du ds : ℕ} {lam δ β : ℝ}

/-- The quarter-rate recognition uses arbitrarily fine charts, while the
immersion and locally uniform contraction use the given Lyapunov charts. -/
theorem ae_exists_assembled_unstable_locallyUniform
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hlam : IsSmallestPositiveExponent I T μ lam)
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds)
    (hAffine : HasAffineCharts (I := I) C) (hFull : HasFullHolderCharts C.toLocalLyapunovCharts β)
    (hδ : 0 ≤ δ) (hδsmall : δ < lam / 16)
    (hs : Real.exp δ + δ < Real.exp (lam / 8))
    (hu : Real.exp (lam / 8 - (lam - δ)) + δ * Real.exp (-(lam / 8)) < 1)
    (hgap : Real.exp δ + 3 * δ < Real.exp (lam - δ))
    (hbunch : Real.exp δ * (Real.exp δ + 2 * δ) < Real.exp (lam - δ) - δ)
    (hfast : Real.exp (3 * lam / 4 - (lam - δ)) + δ * Real.exp (-(3 * lam / 4)) < 1) :
    ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.dim = du ∧
      IsUnstableLeaf I M T.toHomeomorph x L ∧
      (∀ u, ∃ U ∈ 𝓝 u, ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
        dist ((⇑T.toHomeomorph.symm)^[n] (L.param v)) ((⇑T.toHomeomorph.symm)^[n] (L.param u)) ≤
          K * Real.exp (-((3 * lam / 4 - δ) * n))) ∧
      (∀ y ∈ globalUnstable T.toHomeomorph x, ∃ K ≥ 0, ∀ᶠ n : ℕ in atTop,
        dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] x) ≤
          K * Real.exp (-((3 * lam / 4 - δ) * n))) := by
  obtain ⟨g, hg, hMetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g, hg.continuous, hMetric⟩
  obtain ⟨_, _, _, _, δ₀, hδ₀, hCharts⟩ :=
    exists_affineLyapunovCharts_of_smallestPositiveExponent T μ hμ herg lam hlam
  let d (j : ℕ) := δ₀ / ((j : ℝ) + 2)
  have hd (j : ℕ) : 0 < d j := div_pos hδ₀ (by positivity)
  have hda (j : ℕ) : d j < δ₀ := div_lt_self hδ₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hdLim : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose D _ using fun j => hCharts (d j) ⟨hd j, hda j⟩
  have hG : ∀ᵐ x ∂μ, ∀ j : ℕ, x ∈ (D j).reg :=
    ae_all_iff.mpr fun j => ae_iff.mpr (D j).measure_reg_compl
  filter_upwards [hG, ae_iff.mpr C.measure_reg_compl] with x hx hxC
  obtain ⟨p, h0, hRange, hInj, hHolder, hImm, _, _, _, hUniform, hDecay⟩ :=
    exists_globalUnstable_of_affineCharts_locallyUniform T C hAffine hFull hxC hlam.1
      hδ hδsmall hs hu hgap hbunch hfast
      (fun y hy => globalUnstable_eventually_quarter_rate (I := I) hlam.1 d hd hdLim D hx hy)
  refine ⟨⟨du, p, hHolder, hInj, hImm⟩, rfl, ⟨h0, hRange⟩, hUniform, fun y hy => ?_⟩
  obtain ⟨u, rfl⟩ := hRange.symm ▸ hy
  exact hDecay u

end RenormalisationCLT.Pesin.Maldonado
