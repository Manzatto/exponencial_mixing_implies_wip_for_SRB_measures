import RenormalisationCLT.Pesin.Maldonado.GoodBoxes
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensity

/-! Instantiating the good-box product estimate with the SRB density formula. -/

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The indexed density comparison required by the good-box construction
follows from the SRB hypothesis on the genuine Lyapunov charts. -/
theorem exists_srb_indexedPlaqueDensity {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasAffineCharts (I := I) C → HasFullHolderCharts C.toLocalLyapunovCharts β →
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C → 0 < du →
      HasIndexedPlaqueDensity C :=
  srb_condMeasure_approx.{u} T μ hμ herg hSRB lam hlam

/-- **Lemma 3.1** for an SRB measure, including the native Rokhlin kernel
and the product estimate on the actual plaques of each good box. -/
theorem exists_srbGoodBoxes {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
    [SecondCountableTopology M] [StandardBorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasAffineCharts (I := I) C → HasFullHolderCharts C.toLocalLyapunovCharts β →
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C → 0 < du →
      ∀ γₘ > 0, ∃ γ ∈ Ioc 0 γₘ, ∀ ε > 0, ∀ A > 0, ∀ η > 0, (1 + η) ^ 5 ≤ 1 + ε →
        ∃ τ > 0, ∃ D > 0, ∃ H ≥ (0 : ℝ), ∃ S ≥ (0 : ℝ),
          ∀ l r ξ : ℕ → ℝ, BoxScales γ l r ξ → ∀ᶠ n in atTop,
            ∃ B : BoxFamily M du ds,
              IsGoodBoxFamily C τ ε D γ (l n) (r n) (ξ n) B ∧
              (∃ P : B.PlaqueDisintegration C (ξ n) (r n) (l n) τ,
                BoxFamily.P8On P γ A η ε (du + ds)) ∧
              ∀ i, ∀ y ∈ B.goodCenters C (ξ n) (r n) (l n) τ i, ∃ g,
                IsC1Hol γ H g ∧ BoxFamily.PlaqueChartData C B (ξ n) (r n) τ i y g ∧
                ∀ a ∈ chartCube (B.c i).1 (ξ n), ‖fderiv ℝ g a‖ ≤ S * (ξ n) ^ γ := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨δ₁, hδ₁, hGeom⟩ := exists_goodBoxes (T := T.toDiffeomorph) (μ := μ) hlam.1
  obtain ⟨δ₂, hδ₂, hDensity⟩ := exists_srb_indexedPlaqueDensity T μ hμ herg hSRB lam hlam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ du ds C hAffine hFull hCoherent hCollared hdu
  have hδ₁' : δ ∈ Ioo 0 δ₁ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hδ₂' : δ ∈ Ioo 0 δ₂ := ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩
  exact hGeom δ hδ₁' du ds C hCoherent (hDensity δ hδ₂' du ds C hAffine hFull hCoherent hCollared hdu) hdu

end RenormalisationCLT.Pesin.Maldonado
