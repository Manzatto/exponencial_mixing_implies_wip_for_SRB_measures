import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Constructions.Pi
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityGraphArea

/-! Glue local log Jacobians on a countable collection of Borel plaque parametrizations. -/

open Bundle Function Manifold MeasureTheory Set
open scoped ContDiff Manifold NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*} [MeasurableSpace X]

/-- Measurable functions in countably many Borel parametrizations glue to a
measurable ambient function on the region of compatibility. -/
theorem exists_measurable_glue_on_countable_cover
    {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)] (f : ∀ n, A n → X)
    (hf : ∀ n, MeasurableEmbedding (f n)) (j : ∀ n, A n → ℝ)
    (hj : ∀ n, Measurable (j n)) (Z : Set X)
    (hAgree : ∀ n m (u : A n) (v : A m), f n u ∈ Z → f n u = f m v → j n u = j m v) :
    ∃ φ : X → ℝ, Measurable φ ∧
      ∀ n (u : A n), f n u ∈ Z → φ (f n u) = j n u := by
  classical
  let j' (n : ℕ) : X → ℝ := Function.extend (f n) (j n) (fun _ => 0)
  have hj' (n : ℕ) : Measurable (j' n) := (hf n).measurable_extend (hj n) measurable_const
  have hjEq (n : ℕ) (u : A n) : j' n (f n u) = j n u := (hf n).injective.extend_apply _ _ _
  let S (n : ℕ) := range (f n)
  have hS (n : ℕ) : MeasurableSet (S n) := (hf n).measurableSet_range
  let P (x : X) (n : ℕ) := x ∈ S n ∨ (n = 0 ∧ x ∉ ⋃ k, S k)
  have hP (n : ℕ) : MeasurableSet {x | P x n} := by
    by_cases h : n = 0
    · have hEq : {x | P x n} = S n ∪ (⋃ k, S k)ᶜ := by ext x; simp [P, h]
      rw [hEq]
      exact (hS n).union (MeasurableSet.iUnion hS).compl
    · have hEq : {x | P x n} = S n := by ext x; simp [P, h]
      rw [hEq]
      exact hS n
  have hExist (x : X) : ∃ n, P x n := by
    by_cases hx : x ∈ ⋃ k, S k
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨rfl, hx⟩⟩
  let choose (x : X) := Nat.find (hExist x)
  let φ (x : X) := j' (choose x) x
  have hφ : Measurable φ := Measurable.find hj' hP hExist
  refine ⟨φ, hφ, fun n u hu => ?_⟩
  have hx : f n u ∈ ⋃ k, S k := mem_iUnion.mpr ⟨n, mem_range_self u⟩
  have hChosen : f n u ∈ S (choose (f n u)) :=
    (Nat.find_spec (hExist (f n u))).resolve_right (fun h => h.2 hx)
  obtain ⟨v, hv⟩ := hChosen
  have hEq : φ (f n u) = j (choose (f n u)) v := calc
    _ = j' (choose (f n u)) (f (choose (f n u)) v) :=
      congrArg (j' (choose (f n u))) hv.symm
    _ = _ := hjEq _ _
  exact hEq.trans (hAgree n (choose (f n u)) u v hu hv.symm).symm

variable {E P Q A : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
  [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
  [MeasurableSpace (P →L[ℝ] Q)] [BorelSpace (P →L[ℝ] Q)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [SecondCountableTopology (TangentBundle I M)] [MeasurableSpace M]

/-- On the iterates of one Borel family of plaques, the pointwise Riemannian
log Jacobians glue as soon as their values agree on overlaps. -/
theorem exists_measurable_transported_graphLogJacobian
    {g : A → P → Q} {C : P × Q → M} {W : Set (P × Q)} (hW : IsOpen W)
    (hC : ContMDiffOn 𝓘(ℝ, P × Q) I 1 C W)
    {D : Set (A × P)}
    (hpos : Measurable (fun z : D => (z.val.2, g z.val.1 z.val.2)))
    (hDiff : ∀ z : D, DifferentiableAt ℝ (g z.val.1) z.val.2)
    (hInside : ∀ z : D, (z.val.2, g z.val.1 z.val.2) ∈ W)
    (hImm : ∀ z : D, Injective (plaqueTangentMap I (fun p => C (p, g z.val.1 p)) z.val.2))
    {K α : ℝ≥0} (hα : 0 < α)
    (hSlope : ∀ z z' : D,
      dist (fderiv ℝ (g z.val.1) z.val.2) (fderiv ℝ (g z'.val.1) z'.val.2) ≤
        K * dist (z.val.2, g z.val.1 z.val.2) (z'.val.2, g z'.val.1 z'.val.2) ^ (α : ℝ))
    {T : M → M} (hT : ContMDiff I I 1 T)
    (F : ℕ → M ≃ᵐ M) (hF : ∀ n, ContMDiff I I 1 (F n))
    (hDF : ∀ n y, Injective (mfderiv I I (F n) y))
    (hEmb : MeasurableEmbedding (fun z : D => C (z.val.2, g z.val.1 z.val.2))) (Z : Set M) :
    let p := fun n (z : D) => F n (C (z.val.2, g z.val.1 z.val.2))
    let j := fun n (z : D) => Real.log (plaqueTransportJacobian I I
        (fun a => F n (C (a, g z.val.1 a))) T z.val.2)
    (∀ n m z z', p n z ∈ Z → p n z = p m z' → j n z = j m z') →
    ∃ φ : M → ℝ, Measurable φ ∧ ∀ n z, p n z ∈ Z → φ (p n z) = j n z := by
  intro p j hCompat
  have hEmb' (n : ℕ) : MeasurableEmbedding (p n) := (F n).measurableEmbedding.comp hEmb
  have hj (n : ℕ) : Measurable (j n) := by
    apply measurable_log_plaqueTransportJacobian_graph hW ((hF n).comp_contMDiffOn hC) hT
      D hpos hDiff hInside ?_ hα hSlope
    intro z
    have hG : DifferentiableAt ℝ (fun a : P => (a, g z.val.1 a)) z.val.2 :=
      differentiableAt_id.prodMk (hDiff z)
    have hCf := (hC.contMDiffAt (hW.mem_nhds (hInside z))).mdifferentiableAt one_ne_zero
    have hf : MDifferentiableAt 𝓘(ℝ, P) I (fun a => C (a, g z.val.1 a)) z.val.2 :=
      hCf.comp z.val.2 hG.mdifferentiableAt
    change Injective (plaqueTangentMap I ((F n) ∘ fun a => C (a, g z.val.1 a)) z.val.2)
    rw [plaqueTangentMap_comp I I hf ((hF n).mdifferentiable one_ne_zero _)]
    exact (hDF n _).comp (hImm z)
  exact exists_measurable_glue_on_countable_cover p hEmb' j hj Z hCompat

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
