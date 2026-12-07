import RenormalisationCLT.MainTheorems
import RenormalisationCLT.Manifold.RiemannianModel
import RenormalisationCLT.Pesin.Maldonado.Bridge
import RenormalisationCLT.Pesin.VolumeConditionals
import RenormalisationCLT.Section7Volume
import RenormalisationCLT.Section2Interpolation

/-!
# Theorem A on a compact Riemannian manifold

The statement of the paper: `M` is a compact Riemannian manifold (Mathlib's `IsRiemannianManifold`:
the distance is the Riemannian distance), `T` is a `C^{1+β}` diffeomorphism, `μ` is an SRB measure
in the sense of Definition 1.1 (`Pesin.IsSRB`), and `(T, μ)` satisfies (EM) for `C^α`
observables.  The abstract hypotheses `ManifoldModel` and `SRBMeasure` are discharged by
`Manifold.riemannianManifoldModel` and by the bridge `Pesin.nonempty_srbMeasure` (Pesin theory and
Maldonado's construction, Section 4).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Manifold Bundle
open scoped ENNReal NNReal ContDiff Manifold

noncomputable section

namespace RenormalisationCLT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Theorem A**, on a compact Riemannian manifold. -/
theorem Theorem_A_Riemannian {β : ℝ} (T : Pesin.C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ)
    (hSRB : Pesin.IsSRB I β T.toHomeomorph μ) (α C₀ c : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : 0 < c) (hEM : EMBound α T μ C₀ c) (f : M → ℝ) (hf : IsHolder α f)
    (hf0 : ∫ x, f x ∂μ = 0) :
    (Summable (fun i : ℕ => |∫ x, f x * f (T^[i] x) ∂μ|) ∧ 0 ≤ greenKubo T μ f ∧
      Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n)) atTop
        (𝓝 (gaussian (greenKubo T μ f)))) ∧
    (∃ P : ProbabilityMeasure PathSpace,
      IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (P : Measure PathSpace) ∧
      Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 P)) ∧
    ((greenKubo T μ f = 0 ↔ ∃ g : M → ℝ, MemLp g 2 μ ∧ f =ᵐ[μ] fun x => g x - g (T x)) ∧
      ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀) := by
  obtain ⟨S⟩ := Pesin.nonempty_srbMeasure (I := I) T μ hinv hSRB α hα hα1 ⟨C₀, c, hc, hEM⟩
  obtain ⟨K, hK⟩ := Manifold.exists_lipschitzWith_of_contMDiff_self (I := I) T
    T.toDiffeomorph.contMDiff
  exact limitLaws_and_variance_of_srbMeasure (Manifold.riemannianManifoldModel I M)
    T.toHomeomorph ⟨K, hK⟩ μ hinv S α C₀ c hα hα1 hc hEM f hf hf0

/-- The measure-theoretic conclusion of the Riemannian Corollary B, given
absolute continuity of the ambient reference conditionals on a subordinate
partition of a set of full invariant measure. -/
theorem Corollary_B_Riemannian_of_unstable_volume_conditionals
    {β : ℝ} (T : Pesin.C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ)
    (hac : μ ≪ Manifold.riemannianVolume I) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hEM : ExpMixing α T μ) {R : Set M} (hR : ∀ᵐ x ∂μ, x ∈ R)
    (L : M → Pesin.ImmersedLeaf I M β) (P : Pesin.MeasurablePartition M)
    (hSub : Pesin.IsSubordinate I T.toHomeomorph μ L P)
    (hVolume : ∀ᵐ x ∂((Manifold.riemannianVolume I).restrict R),
      P.condMeasure ((Manifold.riemannianVolume I).restrict R) x ≪ (L x).volume) :
    Pesin.IsSRB I β T.toHomeomorph μ ∧
    (∀ α' ∈ Ioc (0 : ℝ) 1, ∀ f : M → ℝ, IsHolder α' f → ∫ x, f x ∂μ = 0 →
      Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n)) atTop
        (𝓝 (gaussian (greenKubo T μ f))) ∧
      ∃ Q : ProbabilityMeasure PathSpace,
        IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (Q : Measure PathSpace) ∧
        Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 Q)) ∧
    ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀ := by
  obtain ⟨hPos, hVariance⟩ :=
    positive_exponent_and_variance_of_expMixing_ac T.toDiffeomorph μ hinv hac hα hα1 hEM
  have hSRB : Pesin.IsSRB I β T.toHomeomorph μ :=
    Pesin.isSRB_of_absolutelyContinuous_restrict_reference hac hR hPos L P hSub hVolume
  refine ⟨hSRB, ?_, hVariance⟩
  intro α' hα' f hf hf₀
  obtain ⟨C₀, rate, hRate, hMix⟩ :=
    hEM.holder_interpolate T.toHomeomorph.continuous.measurable hα hα1 hα'.1 hα'.2
  obtain ⟨⟨_, _, hCLT⟩, hWIP, _⟩ :=
    Theorem_A_Riemannian I T μ hinv hSRB α' C₀ rate hα'.1 hα'.2 hRate hMix f hf hf₀
  exact ⟨hCLT, hWIP⟩

end RenormalisationCLT
