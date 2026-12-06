import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityAreaKernel
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueSlopes

/-! Riemannian area densities of jointly measurable families of plaque graphs. -/

open Set Function MeasureTheory Manifold Bundle ProbabilityTheory
open scoped ContDiff Manifold ENNReal NNReal MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E P Q A : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
  [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
  [MeasurableSpace (P →L[ℝ] Q)] [BorelSpace (P →L[ℝ] Q)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A smooth chart applied to jointly measurable graphs with jointly
measurable slopes gives jointly measurable tangent vectors. -/
theorem measurable_plaqueTangentMap_apply_graph
    {g : A → P → Q} {C : P × Q → M} {W : Set (P × Q)} (hW : IsOpen W)
    (hC : ContMDiffOn 𝓘(ℝ, P × Q) I 1 C W)
    (D : Set (A × P))
    (hpos : Measurable (fun z : D => (z.val.2, g z.val.1 z.val.2)))
    (hslope : Measurable (fun z : D => fderiv ℝ (g z.val.1) z.val.2))
    (hDiff : ∀ z : D, DifferentiableAt ℝ (g z.val.1) z.val.2)
    (hInside : ∀ z : D, (z.val.2, g z.val.1 z.val.2) ∈ W) (v : P) :
    Measurable (fun z : D =>
      (plaqueTangentMap I (fun p => C (p, g z.val.1 p)) z.val.2 v : TangentBundle I M)) := by
  let L := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, P × Q)
  let S := {w : (P × Q) × (P × Q) | w.1 ∈ W}
  let F (w : S) : TangentBundle I M := tangentMap 𝓘(ℝ, P × Q) I C (L.symm w.val)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro w
    have hCw := (hC.contMDiffAt (hW.mem_nhds w.property)).continuousAt_tangentMap
      (x₀ := L.symm w.val) le_rfl
    have hSource : Continuous (fun p : S => L.symm p.val) :=
      L.symm.continuous.comp continuous_subtype_val
    exact hCw.comp (x := w) hSource.continuousAt
  let lift (z : D) : S :=
    ⟨((z.val.2, g z.val.1 z.val.2), (v, fderiv ℝ (g z.val.1) z.val.2 v)), hInside z⟩
  have hEval : Measurable (fun z : D => fderiv ℝ (g z.val.1) z.val.2 v) :=
    (ContinuousLinearMap.apply ℝ Q v).continuous.measurable.comp hslope
  have hLift : Measurable lift := (hpos.prodMk (measurable_const.prodMk hEval)).subtype_mk
  have hEq : (fun z : D =>
      (plaqueTangentMap I (fun p => C (p, g z.val.1 p)) z.val.2 v : TangentBundle I M)) =
      F ∘ lift := by
    funext z
    have hG : HasFDerivAt (fun p : P => (p, g z.val.1 p))
        ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ (g z.val.1) z.val.2)) z.val.2 :=
      (hasFDerivAt_id z.val.2).prodMk (hDiff z).hasFDerivAt
    have hCD := (hC.contMDiffAt (hW.mem_nhds (hInside z))).mdifferentiableAt one_ne_zero
    unfold plaqueTangentMap
    rw [show (fun p => C (p, g z.val.1 p)) = C ∘ (fun p => (p, g z.val.1 p)) from rfl,
      mfderiv_comp z.val.2 hCD hG.hasMFDerivAt.mdifferentiableAt, hG.hasMFDerivAt.mfderiv]
    rfl
  rw [hEq]
  exact hF.measurable.comp hLift

variable [FiniteDimensional ℝ P] [SecondCountableTopology (TangentBundle I M)]

/-- The area factors are jointly measurable if the graph positions are
measurable and the slopes are Hölder in those positions. -/
theorem measurable_plaqueAreaJacobian_graph_of_holder_in_position
    {g : A → P → Q} {C : P × Q → M} {W : Set (P × Q)} (hW : IsOpen W)
    (hC : ContMDiffOn 𝓘(ℝ, P × Q) I 1 C W)
    (D : Set (A × P))
    (hpos : Measurable (fun z : D => (z.val.2, g z.val.1 z.val.2)))
    (hDiff : ∀ z : D, DifferentiableAt ℝ (g z.val.1) z.val.2)
    (hInside : ∀ z : D, (z.val.2, g z.val.1 z.val.2) ∈ W)
    {K α : ℝ≥0} (hα : 0 < α)
    (hSlope : ∀ z z' : D,
      dist (fderiv ℝ (g z.val.1) z.val.2) (fderiv ℝ (g z'.val.1) z'.val.2) ≤
        K * dist (z.val.2, g z.val.1 z.val.2) (z'.val.2, g z'.val.1 z'.val.2) ^ (α : ℝ)) :
    Measurable (fun z : D =>
      plaqueAreaJacobian I (fun p => C (p, g z.val.1 p)) z.val.2) := by
  have hD := measurable_of_dist_bound_in_image hpos hα hSlope
  have hVec (i : Fin (Module.finrank ℝ P)) :=
    measurable_plaqueTangentMap_apply_graph hW hC D hpos hD hDiff hInside (stdOrthonormalBasis ℝ P i)
  exact measurable_plaqueAreaJacobian_subtype_of_gram
    (φ := fun z : A × P => C (z.2, g z.1 z.2))
    (fun i j => measurable_inner_tangentBundle (hVec i) (hVec j))

/-- The log Jacobian along a measurable family of immersed plaque graphs is
jointly measurable. It is read as the log of the ratio of the two area
factors in the same plaque parameters. -/
theorem measurable_log_plaqueTransportJacobian_graph
    {g : A → P → Q} {C : P × Q → M} {W : Set (P × Q)} (hW : IsOpen W)
    (hC : ContMDiffOn 𝓘(ℝ, P × Q) I 1 C W) {T : M → M} (hT : ContMDiff I I 1 T)
    (D : Set (A × P))
    (hpos : Measurable (fun z : D => (z.val.2, g z.val.1 z.val.2)))
    (hDiff : ∀ z : D, DifferentiableAt ℝ (g z.val.1) z.val.2)
    (hInside : ∀ z : D, (z.val.2, g z.val.1 z.val.2) ∈ W)
    (hImm : ∀ z : D, Function.Injective
      (plaqueTangentMap I (fun p => C (p, g z.val.1 p)) z.val.2))
    {K α : ℝ≥0} (hα : 0 < α)
    (hSlope : ∀ z z' : D,
      dist (fderiv ℝ (g z.val.1) z.val.2) (fderiv ℝ (g z'.val.1) z'.val.2) ≤
        K * dist (z.val.2, g z.val.1 z.val.2) (z'.val.2, g z'.val.1 z'.val.2) ^ (α : ℝ)) :
    Measurable (fun z : D =>
      Real.log (plaqueTransportJacobian I I (fun p => C (p, g z.val.1 p)) T z.val.2)) := by
  have hIn := measurable_plaqueAreaJacobian_graph_of_holder_in_position
    hW hC D hpos hDiff hInside hα hSlope
  have hOut := measurable_plaqueAreaJacobian_graph_of_holder_in_position
    hW (hT.comp_contMDiffOn hC) D hpos hDiff hInside hα hSlope
  have hEq (z : D) :
      plaqueTransportJacobian I I (fun p => C (p, g z.val.1 p)) T z.val.2 =
        plaqueAreaJacobian I (fun p => (T ∘ C) (p, g z.val.1 p)) z.val.2 /
          plaqueAreaJacobian I (fun p => C (p, g z.val.1 p)) z.val.2 := by
    have hGraph : DifferentiableAt ℝ (fun p : P => (p, g z.val.1 p)) z.val.2 :=
      differentiableAt_id.prodMk (hDiff z)
    have hCf := (hC.contMDiffAt (hW.mem_nhds (hInside z))).mdifferentiableAt one_ne_zero
    have hf : MDifferentiableAt 𝓘(ℝ, P) I (fun p => C (p, g z.val.1 p)) z.val.2 :=
      hCf.comp z.val.2 (f := fun p : P => (p, g z.val.1 p)) hGraph.mdifferentiableAt
    exact plaqueTransportJacobian_eq_div I I hf (hT.mdifferentiable one_ne_zero _) (hImm z)
  simp_rw [hEq]
  exact Real.measurable_log.comp (hOut.div hIn)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- A Borel family of immersed graphs with slopes Hölder in graph position
gives the kernel of Riemannian volumes, even when the graph positions are
only measurable on the joint plaque domain. -/
theorem exists_riemannian_plaqueVolumeKernel_graph_of_holder_in_position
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
        K * dist (z.val.2, g z.val.1 z.val.2) (z'.val.2, g z'.val.1 z'.val.2) ^ (α : ℝ)) :
    ∃ K : Kernel A M, IsSFiniteKernel K ∧ ∀ a,
      K a = (μH[(Module.finrank ℝ P : ℝ)] : Measure M).restrict
        ((fun p => C (p, g a p)) '' {p | (a, p) ∈ D}) := by
  classical
  let f (a : A) (p : P) := C (p, g a p)
  let F (z : A × P) := if z ∈ D then f z.1 z.2 else C (0, 0)
  let J (z : A × P) := if z ∈ D then
    ENNReal.ofReal (plaqueAreaJacobian I (f z.1) z.2) else 0
  have hFsub : Measurable (fun z : D => f z.val.1 z.val.2) :=
    (continuousOn_iff_continuous_domRestrict.mp hC.continuousOn).measurable.comp
      (hpos.subtype_mk (h := hInside))
  have hF : Measurable F := by
    have h := Measurable.dite hFsub (g := fun _ : (Dᶜ : Set (A × P)) => C (0, 0))
      measurable_const hD
    simpa only [F, dite_eq_ite] using h
  have hJsub : Measurable (fun z : D => ENNReal.ofReal
      (plaqueAreaJacobian I (f z.val.1) z.val.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_plaqueAreaJacobian_graph_of_holder_in_position
      hW hC D hpos hDiff hInside hα hSlope)
  have hJ : Measurable J := by
    have h := Measurable.dite hJsub (g := fun _ : (Dᶜ : Set (A × P)) => (0 : ℝ≥0∞))
      measurable_const hD
    simpa only [J, dite_eq_ite] using h
  have hJfin (z : A × P) : J z ≠ ⊤ := by
    by_cases hz : z ∈ D <;> simp [J, hz]
  have hEq (a : A) : EqOn (fun p => F (a, p)) (f a) {p | (a, p) ∈ D} :=
    fun _ hp => ite_eq_left hp
  obtain ⟨K, hK, hFormula⟩ := exists_hausdorff_plaqueKernel
    (μH[(Module.finrank ℝ P : ℝ)] : Measure P) _ hD hJ hJfin hF (fun a s hs hs_meas => by
      rw [((hEq a).mono hs).image_eq, hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I
        (hOpen a) (hSmooth a) (hInj a) (hImm a) s hs hs_meas]
      apply setLIntegral_congr_fun hs_meas
      intro p hp
      have hmem : (a, p) ∈ D := hs hp
      exact (ite_eq_left hmem).symm)
  exact ⟨K, hK, fun a => by rw [hFormula a, (hEq a).image_eq]⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
