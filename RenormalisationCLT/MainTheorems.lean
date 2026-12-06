import RenormalisationCLT.Section6Ident
import RenormalisationCLT.Section7

/-!
# Abstract limit laws and variance

* `M` is a compact metric space, standing for the compact Riemannian manifold with its Riemannian
  distance; `Mdl : ManifoldModel M` records the further properties of a Riemannian manifold used
  in Section 7 (smooth bump functions and the volume of balls).
* `T : M ≃ₜ M` is Lipschitz (a `C¹` diffeomorphism of a compact connected manifold is Lipschitz,
  Section 2.1); the `C^{1+β}` regularity is only used through Pesin theory, i.e. through `SRBMeasure`.
* `SRBMeasure T μ` records what the paper uses of the SRB property: Theorem 4.4 (iii),
  Propositions 4.7–4.8 and the absence of atoms.
* The exponent satisfies `0 < α ≤ 1`.  (For `α > 1` the paper reduces to `α = 1/2` by
  Lemma 2.5.)
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The `EMSystem` built from the hypotheses of Theorem A, with `L = max 2 K`. -/
def mkEMSystem (T : M ≃ₜ M) (K : ℝ≥0) (hK : LipschitzWith K T) (μ : Measure M)
    [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ) (α C₀ c : ℝ) (hα : 0 < α)
    (hα1 : α ≤ 1) (hc : 0 < c) (hEM : EMBound α T μ C₀ c) : EMSystem M where
  T := T
  L := max 2 K
  two_le_L := le_max_left _ _
  lip x y := by
    have h := hK.dist_le_mul x y
    have hd : 0 ≤ dist x y := dist_nonneg
    calc dist (T x) (T y) ≤ K * dist x y := h
      _ ≤ max 2 (K : ℝ) * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) hd
  μ := μ
  isProb := inferInstance
  inv := hinv
  α := α
  α_pos := hα
  α_le_one := hα1
  C₀ := C₀
  c := c
  c_pos := hc
  em := hEM

/-- The abstract limit laws and variance conclusions from the SRB coupling input. -/
theorem limitLaws_and_variance_of_srbMeasure (Mdl : ManifoldModel M) (T : M ≃ₜ M)
    (hT : ∃ K : ℝ≥0, LipschitzWith K T)
    (μ : Measure M) [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ)
    (hSRB : SRBMeasure T μ) (α C₀ c : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c)
    (hEM : EMBound α T μ C₀ c) (f : M → ℝ) (hf : IsHolder α f) (hf0 : ∫ x, f x ∂μ = 0) :
    -- (i) the central limit theorem, with the Green–Kubo variance
    (Summable (fun i : ℕ => |∫ x, f x * f (T^[i] x) ∂μ|) ∧ 0 ≤ greenKubo T μ f ∧
      Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n)) atTop
        (𝓝 (gaussian (greenKubo T μ f)))) ∧
    -- (ii) the weak invariance principle
    (∃ P : ProbabilityMeasure PathSpace,
      IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (P : Measure PathSpace) ∧
      Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 P)) ∧
    -- (iii) degenerate observables are coboundaries, and some smooth observable is not
    ((greenKubo T μ f = 0 ↔ ∃ g : M → ℝ, MemLp g 2 μ ∧ f =ᵐ[μ] fun x => g x - g (T x)) ∧
      ∃ f₀ ∈ Mdl.Smooth, ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀) := by
  obtain ⟨K, hK⟩ := hT
  let E := mkEMSystem T K hK μ hinv α C₀ c hα hα1 hc hEM
  let S : Standing M := { E with f := f, f_holder := hf, f_centred := hf0 }
  obtain ⟨h1, h2, h3, P, hP, h4⟩ := Theorem_A_i_ii S hSRB.toSRBInput
  refine ⟨⟨h1, h2, h3⟩, ⟨P, hP, h4⟩, Proposition_2_8 S, ?_⟩
  exact Proposition_7_3 E Mdl hSRB.noAtoms

/-- The limit laws in the abstract setting with an absolutely continuous invariant probability.
Here `vol` is the Riemannian volume (which has no atoms since `d_M ≥ 1`) and
`μ ≪ vol`.  The hypothesis `hinput` is the conclusion of Theorem 7.5 (Dolgopyat–Kanigowski–
Rodriguez Hertz: `μ` has a positive exponent), of the absolute continuity of the unstable
lamination (`μ` is then an SRB measure) and of Propositions 4.7–4.8. -/
theorem srbMeasure_and_limitLaws_of_absolutelyContinuous (Mdl : ManifoldModel M)
    (T : M ≃ₜ M) (hT : ∃ K : ℝ≥0, LipschitzWith K T)
    (vol : Measure M) (hvol : ∀ x, vol {x} = 0) (μ : Measure M) [IsProbabilityMeasure μ]
    (hinv : MeasurePreserving T μ μ) (hac : μ ≪ vol) (α C₀ c : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : 0 < c) (hEM : EMBound α T μ C₀ c) (hinput : SRBInput T μ) :
    Nonempty (SRBMeasure T μ) ∧
    (∀ f : M → ℝ, IsHolder α f → ∫ x, f x ∂μ = 0 →
      Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n)) atTop
        (𝓝 (gaussian (greenKubo T μ f))) ∧
      ∃ P : ProbabilityMeasure PathSpace,
        IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (P : Measure PathSpace) ∧
        Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 P)) ∧
    ∃ f₀ ∈ Mdl.Smooth, ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀ := by
  have hSRB : SRBMeasure T μ := { hinput with noAtoms := fun x => hac (hvol x) }
  refine ⟨⟨hSRB⟩, fun f hf hf0 => ?_, ?_⟩
  · obtain ⟨⟨-, -, h⟩, hW, -⟩ :=
      limitLaws_and_variance_of_srbMeasure Mdl T hT μ hinv hSRB α C₀ c hα hα1 hc hEM f hf hf0
    exact ⟨h, hW⟩
  · obtain ⟨K, hK⟩ := hT
    exact Proposition_7_3 (mkEMSystem T K hK μ hinv α C₀ c hα hα1 hc hEM) Mdl
      (fun x => hac (hvol x))

end RenormalisationCLT
