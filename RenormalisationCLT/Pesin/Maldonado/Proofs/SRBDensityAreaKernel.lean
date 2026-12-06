import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianArea
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueKernel

/-! Measurable families of Riemannian plaque volumes. -/

open Set Bundle MeasureTheory ProbabilityTheory Manifold
open scoped ENNReal ContDiff Manifold MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {A E P : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Inner products of measurable vectors in the same tangent fibers are
measurable. -/
theorem measurable_inner_tangentBundle
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    [SecondCountableTopology (TangentBundle I M)]
    {z : A → M} {u v : ∀ a, TangentSpace I (z a)}
    (hu : Measurable (fun a => (u a : TangentBundle I M)))
    (hv : Measurable (fun a => (v a : TangentBundle I M))) :
    Measurable (fun a => inner ℝ (u a) (v a)) := by
  let G := {p : TangentBundle I M × TangentBundle I M | p.1.1 = p.2.1}
  let z' (p : G) := p.val.1.1
  let u' (p : G) : TangentSpace I (z' p) := p.val.1.2
  let v' (p : G) : TangentSpace I (z' p) :=
    cast (congrArg (TangentSpace I) p.property.symm) p.val.2.2
  have h₁ : Continuous (fun p : G => (u' p : TangentBundle I M)) :=
    continuous_fst.comp continuous_subtype_val
  have hEq : (fun p : G => (v' p : TangentBundle I M)) = fun p : G => p.val.2 := by
    funext p
    rcases p with ⟨⟨⟨x, vx⟩, ⟨y, vy⟩⟩, h⟩
    change x = y at h
    subst y
    rfl
  have h₂ : Continuous (fun p : G => (v' p : TangentBundle I M)) := by
    rw [hEq]
    exact continuous_snd.comp continuous_subtype_val
  let lift : A → G := fun a => ⟨((u a : TangentBundle I M), (v a : TangentBundle I M)), rfl⟩
  have hLift : Measurable lift := (hu.prodMk hv).subtype_mk
  exact (h₁.inner_bundle h₂).measurable.comp hLift

variable [MeasurableSpace P] [BorelSpace P]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [BorelSpace P] in
/-- Measurable Gram entries give a jointly measurable area factor on the joint
domain of a family of plaques. -/
theorem measurable_plaqueAreaJacobian_subtype_of_gram {φ : A × P → M}
    {D : Set (A × P)}
    (hGram : ∀ (i j : Fin (Module.finrank ℝ P)), Measurable (fun z : D =>
      inner ℝ
        (plaqueTangentMap I (fun p => φ (z.val.1, p)) z.val.2 (stdOrthonormalBasis ℝ P i))
        (plaqueTangentMap I (fun p => φ (z.val.1, p)) z.val.2 (stdOrthonormalBasis ℝ P j)))) :
    Measurable (fun z : D => plaqueAreaJacobian I (fun p => φ (z.val.1, p)) z.val.2) := by
  let G (z : D) := Matrix.gram ℝ (fun i : Fin (Module.finrank ℝ P) =>
    plaqueTangentMap I (fun p => φ (z.val.1, p)) z.val.2 (stdOrthonormalBasis ℝ P i))
  have hG : Measurable G := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact hGram i j
  have hVal (z : D) : plaqueAreaJacobian I (fun p => φ (z.val.1, p)) z.val.2 =
      Real.sqrt (G z).det := by
    have h := LinearMap.normDet_sq_eq_det_gram
      (plaqueTangentMap I (fun p => φ (z.val.1, p)) z.val.2).toLinearMap (stdOrthonormalBasis ℝ P)
    change plaqueAreaJacobian I (fun p => φ (z.val.1, p)) z.val.2 ^ 2 = (G z).det at h
    rw [← h]
    exact (Real.sqrt_sq (LinearMap.normDet_nonneg _)).symm
  simpa only [hVal, Function.comp_def, id_eq] using
    Real.continuous_sqrt.measurable.comp (continuous_id.matrix_det.measurable.comp hG)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [BorelSpace P] in
/-- Extend the jointly measurable area density by zero outside the joint
domain of the family. -/
theorem measurable_plaqueAreaJacobian_on_family {φ : A × P → M}
    {D : Set (A × P)} (hD : MeasurableSet D)
    (hGram : ∀ (i j : Fin (Module.finrank ℝ P)), Measurable (fun z : D =>
      inner ℝ
        (plaqueTangentMap I (fun p => φ (z.val.1, p)) z.val.2 (stdOrthonormalBasis ℝ P i))
        (plaqueTangentMap I (fun p => φ (z.val.1, p)) z.val.2 (stdOrthonormalBasis ℝ P j)))) :
    Measurable (D.indicator (fun z : A × P =>
      ENNReal.ofReal (plaqueAreaJacobian I (fun p => φ (z.1, p)) z.2))) := by
  classical
  have hMeas := ENNReal.measurable_ofReal.comp
    (measurable_plaqueAreaJacobian_subtype_of_gram hGram)
  have h := Measurable.dite hMeas measurable_const hD
    (f := fun z : D => ENNReal.ofReal (plaqueAreaJacobian I (fun p => φ (z.val.1, p)) z.val.2))
    (g := fun _ : (Dᶜ : Set (A × P)) => (0 : ℝ≥0∞))
  have hEq : (fun x : A × P => if hx : x ∈ D then
        ENNReal.ofReal (plaqueAreaJacobian I (fun p => φ (x.1, p)) x.2) else 0) =
      D.indicator (fun z => ENNReal.ofReal (plaqueAreaJacobian I (fun p => φ (z.1, p)) z.2)) := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  exact hEq ▸ h

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The area of a jointly measurable family of injective immersed plaques
defines an s-finite kernel when the Gram entries are jointly measurable. -/
theorem exists_riemannian_plaqueVolumeKernel {φ : A × P → M} (hφ : Measurable φ)
    {D : Set (A × P)} (hD : MeasurableSet D)
    (hOpen : ∀ a, IsOpen {p | (a, p) ∈ D})
    (hSmooth : ∀ a, ContMDiffOn 𝓘(ℝ, P) I 1 (fun p => φ (a, p)) {p | (a, p) ∈ D})
    (hInj : ∀ a, InjOn (fun p => φ (a, p)) {p | (a, p) ∈ D})
    (hImm : ∀ a p, (a, p) ∈ D → Function.Injective
      (plaqueTangentMap I (fun q => φ (a, q)) p))
    (hGram : ∀ (i j : Fin (Module.finrank ℝ P)), Measurable (fun z : D =>
      inner ℝ
        (plaqueTangentMap I (fun p => φ (z.val.1, p)) z.val.2 (stdOrthonormalBasis ℝ P i))
        (plaqueTangentMap I (fun p => φ (z.val.1, p)) z.val.2 (stdOrthonormalBasis ℝ P j)))) :
    ∃ K : Kernel A M, IsSFiniteKernel K ∧ ∀ a,
      K a = (μH[(Module.finrank ℝ P : ℝ)] : Measure M).restrict
        ((fun p => φ (a, p)) '' {p | (a, p) ∈ D}) := by
  let J := D.indicator (fun z : A × P =>
    ENNReal.ofReal (plaqueAreaJacobian I (fun p => φ (z.1, p)) z.2))
  have hJfin (z : A × P) : J z ≠ ⊤ := by
    dsimp only [J]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hz]
      exact ENNReal.zero_ne_top
  refine exists_hausdorff_plaqueKernel (μH[(Module.finrank ℝ P : ℝ)] : Measure P)
    _ hD (measurable_plaqueAreaJacobian_on_family (I := I) hD hGram) hJfin hφ
    (fun a s hs hs_meas => ?_)
  rw [hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I (hOpen a)
    (hSmooth a) (hInj a) (hImm a) s hs hs_meas]
  apply setLIntegral_congr_fun hs_meas
  intro p hp
  have hmem : (a, p) ∈ D := hs hp
  simp only [indicator_of_mem hmem]

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
