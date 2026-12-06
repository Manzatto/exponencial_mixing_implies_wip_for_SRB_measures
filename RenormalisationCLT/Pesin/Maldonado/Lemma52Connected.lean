import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Effective
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesSRB

/-! The connected unstable pieces of the effective equidistribution theorem. -/

open Set Manifold MeasureTheory ProbabilityTheory Bundle
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

attribute [local irreducible] bigN

theorem deltaOf_pos {ε : ℝ} (hε : 0 < ε) : 0 < deltaOf ε := by
  unfold deltaOf
  positivity

theorem deltaOf_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) : deltaOf ε ≤ ε := by
  unfold deltaOf
  calc
    ε ^ bigN ≤ ε ^ 1 := pow_le_pow_of_le_one hε hε₁ bigN_pos
    _ = ε := pow_one ε

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [CompactSpace M] [ConnectedSpace M] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- The effective equidistribution theorem with the original whole unstable
plaques. The pieces are path connected and are the fibers of a measurable
quotient map. -/
theorem maldonado_lemma52_effective_whole {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ ξ : ℕ → ℝ, (∀ k, 0 < ξ k) →
      SmallO (fun k => Real.exp (-(β₀ / (4 * Module.finrank ℝ E + 2) * k))) ξ →
      SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k))) →
      ∃ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds),
        HasAffineCharts (I := I) C ∧ HasCoherentAffineCharts (I := I) C ∧
        ∃ (τ Λ : ℝ), 0 < τ ∧ 0 < Λ ∧ ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ Dn : Lemma52Data C τ ε Λ (2 * τ⁻¹ ^ 2 + 1) ξ n,
          Dn.toUnstablePieces.HasMeasurableIndex ∧ ∀ w, IsPathConnected (Dn.piece w) :=
  maldonado_lemma52_effective_whole_of_density T μ hμ herg β₀ C₀ hβ₀ hEM lam hlam
    (exists_srb_indexedPlaqueDensity T μ hμ herg hSRB lam hlam)

end RenormalisationCLT.Pesin.Maldonado
