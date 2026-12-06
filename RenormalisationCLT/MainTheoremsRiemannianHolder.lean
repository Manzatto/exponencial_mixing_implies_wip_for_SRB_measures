import RenormalisationCLT.MainTheoremsRiemannian

/-! The Riemannian CLT and invariance principle for every metric Hölder exponent. -/

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Absolute convergence of the variance, both limit laws and the
criterion for zero variance for one centred observable. -/
def RiemannianObservableConclusions (T : M → M) (μ : Measure M) [IsProbabilityMeasure μ]
    (f : M → ℝ) : Prop :=
    (Summable (fun i : ℕ => |∫ x, f x * f (T^[i] x) ∂μ|) ∧ 0 ≤ greenKubo T μ f ∧
      Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n)) atTop
        (𝓝 (gaussian (greenKubo T μ f)))) ∧
    (∃ P : ProbabilityMeasure PathSpace,
      IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (P : Measure PathSpace) ∧
      Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 P)) ∧
    (greenKubo T μ f = 0 ↔ ∃ g : M → ℝ, MemLp g 2 μ ∧ f =ᵐ[μ] fun x => g x - g (T x))

/-- The variance and limit-law conclusions of Theorem A for all positive
metric Hölder exponents up to one. -/
def RiemannianTheoremAConclusions (T : M → M) (μ : Measure M) [IsProbabilityMeasure μ] : Prop :=
    (∀ b ∈ Ioc (0 : ℝ) 1, ∀ f : M → ℝ, IsHolder b f → ∫ x, f x ∂μ = 0 →
      RiemannianObservableConclusions T μ f) ∧
    (∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧
      0 < greenKubo T μ f₀)

/-- **Theorem A**, with one mixing exponent for the system and a separate
Hölder exponent for each observable. -/
theorem Theorem_A_Riemannian_all_holder {β : ℝ} (T : Pesin.C1PlusHolderDiffeo I M β)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ)
    (hSRB : Pesin.IsSRB I β T.toHomeomorph μ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hEM : ExpMixing α T μ) : RiemannianTheoremAConclusions I T μ := by
  constructor
  · intro b hb f hf hzero
    obtain ⟨C, c, hc, hMix⟩ := hEM.holder_interpolate hμ.measurable hα hα₁ hb.1 hb.2
    obtain ⟨hCLT, hWIP, hCob, _⟩ :=
      Theorem_A_Riemannian I T μ hμ hSRB b C c hb.1 hb.2 hc hMix f hf hzero
    exact ⟨hCLT, hWIP, hCob⟩
  · obtain ⟨C, c, hc, hMix⟩ := hEM
    have hzero : IsHolder α (fun _ : M => (0 : ℝ)) := by
      exact ⟨0, 0, 0, le_rfl, le_rfl, by simp, by simp, by simp⟩
    exact (Theorem_A_Riemannian I T μ hμ hSRB α C c hα hα₁ hc hMix
      (fun _ => 0) hzero (by simp)).2.2.2

end RenormalisationCLT
