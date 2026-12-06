import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityGraphArea

/-! True Riemannian volumes of the iterated seed plaque cuts form measurable kernels. -/

open Set Function MeasureTheory Manifold Bundle ProbabilityTheory
open scoped ContDiff Manifold ENNReal NNReal MeasureTheory

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E P Q A : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
  [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
  [MeasurableSpace (P →L[ℝ] Q)] [BorelSpace (P →L[ℝ] Q)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [SecondCountableTopology (TangentBundle I M)]
  [IsRiemannianManifold I M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

/-- Cutting the plaques by an open set and transporting each cut by an
iterate of a smooth diffeomorphism gives a measurable kernel of volumes.
Only joint measurability on the original plaque domain is required. -/
theorem exists_riemannian_plaqueVolumeKernel_iterate_inter
    {g : A → P → Q} {C : P × Q → M} {W : Set (P × Q)} (hW : IsOpen W)
    (hC : ContMDiffOn 𝓘(ℝ, P × Q) I 1 C W)
    {D : Set (A × P)} (hD : MeasurableSet D)
    (hpos : Measurable (fun z : D => (z.val.2, g z.val.1 z.val.2)))
    (hDiff : ∀ z : D, DifferentiableAt ℝ (g z.val.1) z.val.2)
    (hInside : ∀ z : D, (z.val.2, g z.val.1 z.val.2) ∈ W)
    (hOpen : ∀ a, IsOpen {p | (a, p) ∈ D})
    (hSmooth : ∀ a, ContMDiffOn 𝓘(ℝ, P) I 1 (fun p => C (p, g a p)) {p | (a, p) ∈ D})
    (hInj : ∀ a, InjOn (fun p => C (p, g a p)) {p | (a, p) ∈ D})
    (hImm : ∀ a p, (a, p) ∈ D → Function.Injective
      (plaqueTangentMap I (fun q => C (q, g a q)) p))
    {K α : ℝ≥0} (hα : 0 < α)
    (hSlope : ∀ z z' : D,
      dist (fderiv ℝ (g z.val.1) z.val.2) (fderiv ℝ (g z'.val.1) z'.val.2) ≤
        K * dist (z.val.2, g z.val.1 z.val.2) (z'.val.2, g z'.val.1 z'.val.2) ^ (α : ℝ))
    {T : M → M} (hT : ContMDiff I I 1 T) (hTi : Injective T)
    (hDT : ∀ y, Injective (mfderiv I I T y)) {V : Set M} (hV : IsOpen V) (n : ℕ) :
    ∃ K : Kernel A M, IsSFiniteKernel K ∧ ∀ a,
      K a = (μH[(Module.finrank ℝ P : ℝ)] : Measure M).restrict
        (T^[n] '' (((fun p => C (p, g a p)) '' {p | (a, p) ∈ D}) ∩ V)) := by
  let f (a : A) (p : P) := C (p, g a p)
  let D' := {z : A × P | z ∈ D ∧ f z.1 z.2 ∈ V}
  have hF : Measurable (fun z : D => f z.val.1 z.val.2) :=
    (continuousOn_iff_continuous_domRestrict.mp hC.continuousOn).measurable.comp
      (hpos.subtype_mk (h := hInside))
  have hD' : MeasurableSet D' := by
    rw [show D' = Subtype.val '' ((fun z : D => f z.val.1 z.val.2) ⁻¹' V) by
      ext z
      constructor
      · intro hz
        exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, hz⟩]
    exact (MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr (hF hV.measurableSet)
  let incl (z : D') : D := ⟨z, z.property.1⟩
  have hIncl : Measurable incl := measurable_subtype_coe.subtype_mk
  have hDIter (j : ℕ) (y : M) : Injective (mfderiv I I (T^[j]) y) := by
    induction j generalizing y with
    | zero =>
      rw [Function.iterate_zero, mfderiv_id]
      exact fun _ _ h => h
    | succ j ih =>
      rw [Function.iterate_succ', mfderiv_comp y (hT.mdifferentiable one_ne_zero _)
        ((hT.iterate j).mdifferentiable one_ne_zero _)]
      exact (hDT _).comp (ih _)
  have hOpen' (a : A) : IsOpen {p | (a, p) ∈ D'} :=
    (hSmooth a).continuousOn.isOpen_inter_preimage (hOpen a) hV
  have hSmooth' (a : A) : ContMDiffOn 𝓘(ℝ, P) I 1
      (fun p => (T^[n] ∘ C) (p, g a p)) {p | (a, p) ∈ D'} :=
    (hT.iterate n).comp_contMDiffOn ((hSmooth a).mono fun _ hp => hp.1)
  obtain ⟨κ, hκ, hEq⟩ := exists_riemannian_plaqueVolumeKernel_graph_of_holder_in_position
    hW ((hT.iterate n).comp_contMDiffOn hC) hD' (hpos.comp hIncl) (fun z => hDiff (incl z))
    (fun z => hInside (incl z)) hOpen' hSmooth'
    (fun a => (hTi.iterate n).comp_injOn ((hInj a).mono fun _ hp => hp.1))
    (fun a p hp => by
      change Function.Injective (plaqueTangentMap I ((T^[n]) ∘ f a) p)
      rw [plaqueTangentMap_comp I I
        (((hSmooth a).contMDiffAt ((hOpen a).mem_nhds hp.1)).mdifferentiableAt one_ne_zero)
        ((hT.iterate n).mdifferentiable one_ne_zero _)]
      exact (hDIter n _).comp (hImm a p hp.1))
    hα (fun z z' => hSlope (incl z) (incl z'))
  refine ⟨κ, hκ, fun a => ?_⟩
  rw [hEq a]
  change _ = (μH[(Module.finrank ℝ P : ℝ)] : Measure M).restrict
    (T^[n] '' ((f a '' {p | (a, p) ∈ D}) ∩ V))
  have hImage : f a '' {p | (a, p) ∈ D'} = (f a '' {p | (a, p) ∈ D}) ∩ V := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp.1, rfl⟩, hp.2⟩
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      exact ⟨p, ⟨hp, hy⟩, rfl⟩
  have hTransport :
      (fun p => (T^[n] ∘ C) (p, g a p)) '' {p | (a, p) ∈ D'} =
        T^[n] '' (f a '' {p | (a, p) ∈ D'}) :=
    (image_image (T^[n]) (f a) _).symm
  rw [hTransport, hImage]

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
