import RenormalisationCLT.MainTheoremsRiemannian
import RenormalisationCLT.Manifold.Connected
import RenormalisationCLT.Pesin.UnstableHolonomyExhaustion
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyChartChoice
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyGlobalPartition

/-! Corollary B on compact Riemannian manifolds. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Manifold Bundle
open scoped ENNReal NNReal ContDiff Manifold

noncomputable section

set_option maxHeartbeats 1400000

namespace RenormalisationCLT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Corollary B.** An exponentially mixing invariant probability absolutely
continuous with respect to Riemannian volume is SRB. Here the volume is
normalized as the Hausdorff measure in the dimension of the manifold. -/
theorem Corollary_B_Riemannian
    {β : ℝ} (T : Pesin.C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ)
    (hac : μ ≪ μH[(Module.finrank ℝ E : ℝ)]) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hEM : ExpMixing α T μ) :
    letI : Nonempty M := nonempty_of_isProbabilityMeasure μ
    letI : PathConnectedSpace M := Manifold.pathConnectedSpace_of_riemannian_metric (I := I)
    Pesin.IsSRB I β T.toHomeomorph μ ∧
    (∀ α' ∈ Ioc (0 : ℝ) 1, ∀ f : M → ℝ, IsHolder α' f → ∫ x, f x ∂μ = 0 →
      Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n)) atTop
        (𝓝 (gaussian (greenKubo T μ f))) ∧
      ∃ Q : ProbabilityMeasure PathSpace,
        IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (Q : Measure PathSpace) ∧
        Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 Q)) ∧
    ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀ := by
  let : Nonempty M := nonempty_of_isProbabilityMeasure μ
  let : PathConnectedSpace M := Manifold.pathConnectedSpace_of_riemannian_metric (I := I)
  obtain ⟨g, hg, hMetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g, hg.continuous, hMetric⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨hPos, hVariance⟩ :=
    positive_exponent_and_variance_of_expMixing_ac T.toDiffeomorph μ hinv hac hα hα1 hEM
  have hErg : Ergodic T μ := hEM.ergodic hα hα1 hinv
  obtain ⟨lam, hlam⟩ := Pesin.exists_smallestPositiveExponent T.toDiffeomorph μ hErg hPos
  obtain ⟨L, hL⟩ := Pesin.exists_ae_contracted_intrinsic_unstable_neighborhood T μ hinv hErg hlam
  have hFactory (du ds : ℕ) :=
    Pesin.Maldonado.exists_subordinate_partition_of_goodBox_product_covers
      (T := T.toDiffeomorph) (μ := μ) (du := du) (ds := ds) ⟨T.β_pos, T.β_le_one⟩ hlam.1
  choose δ₀ hδ₀ hPartition using hFactory
  obtain ⟨du, ds, hdu, hDim, δ, hδ, C, hCoherent, hCollar, hFull, hK, hBudget, γ, hγ, hRate, hCone, hBack⟩ :=
    Pesin.Maldonado.exists_lyapunovCharts_for_unstableHolonomy_below T μ hinv hErg hlam δ₀ hδ₀
  obtain ⟨P, hSub, hCond⟩ := hPartition du ds δ hδ C hCoherent hCollar hFull hdu hK hBudget
    γ hγ hRate hCone hBack hDim hac L hL
  have hSRB : Pesin.IsSRB I β T.toHomeomorph μ := ⟨hPos, L, P, hSub, hCond⟩
  refine ⟨hSRB, ?_, hVariance⟩
  intro α' hα' f hf hf₀
  obtain ⟨C₀, rate, hRate', hMix⟩ :=
    hEM.holder_interpolate T.toHomeomorph.continuous.measurable hα hα1 hα'.1 hα'.2
  obtain ⟨⟨_, _, hCLT⟩, hWIP, _⟩ :=
    Theorem_A_Riemannian I T μ hinv hSRB α' C₀ rate hα'.1 hα'.2 hRate' hMix f hf hf₀
  exact ⟨hCLT, hWIP⟩

end RenormalisationCLT
