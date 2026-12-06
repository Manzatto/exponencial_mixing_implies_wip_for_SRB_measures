import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianArea

/-! Intrinsic meaning of the plaque transport Jacobian. -/

open Function Manifold Bundle Filter Set
open scoped Manifold Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E F P Q : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ F H')
  {M N : Type*} [MetricSpace M] [MetricSpace N] [ChartedSpace H M] [ChartedSpace H' N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : N ↦ TangentSpace I' x)]

/-- A differentiable change of parameters with a surjective derivative
leaves the tangent plane and the plaque transport Jacobian unchanged. -/
theorem plaqueTransportJacobian_comp_param
    {g : Q → P} {f : P → M} {x : Q} (hg : DifferentiableAt ℝ g x)
    (hf : MDifferentiableAt 𝓘(ℝ, P) I f (g x))
    (hgSurj : Surjective (fderiv ℝ g x)) (T : M → N) :
    plaqueTransportJacobian I I' (f ∘ g) T x = plaqueTransportJacobian I I' f T (g x) := by
  have hG : Surjective (plaqueTangentMap 𝓘(ℝ, P) g x) := by
    unfold plaqueTangentMap
    rw [hg.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact hgSurj.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.surjective
  have hSame : (plaqueTangentMap I (f ∘ g) x).toLinearMap.range =
      (plaqueTangentMap I f (g x)).toLinearMap.range := by
    rw [plaqueTangentMap_comp 𝓘(ℝ, P) I hg.mdifferentiableAt hf]
    change LinearMap.range ((mfderiv 𝓘(ℝ, P) I f (g x)).toLinearMap.comp
      (plaqueTangentMap 𝓘(ℝ, P) g x).toLinearMap) =
      LinearMap.range ((mfderiv 𝓘(ℝ, P) I f (g x)).toLinearMap.comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm.toLinearEquiv.toLinearMap)
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hG),
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  unfold plaqueTransportJacobian
  exact congrArg (fun V =>
    ((mfderiv I I' T (f (g x))).toLinearMap.domRestrict V).normDet) hSame

/-- The plaque transport Jacobian depends only on the germ of a parametrization. -/
theorem plaqueTransportJacobian_congr_germ
    {f g : P → M} {x : P} (h : f =ᶠ[𝓝 x] g) (T : M → N) :
    plaqueTransportJacobian I I' f T x = plaqueTransportJacobian I I' g T x := by
  have hD : @Eq (P →L[ℝ] E) (plaqueTangentMap I f x) (plaqueTangentMap I g x) := by
    unfold plaqueTangentMap
    rw [h.mfderiv_eq]
    rfl
  have hSame := congrArg (fun D : P →L[ℝ] E => D.toLinearMap.range) hD
  let j (y : M) (V : Submodule ℝ (TangentSpace I y)) :=
    ((mfderiv I I' T y).toLinearMap.domRestrict V).normDet
  change j (f x) (plaqueTangentMap I f x).toLinearMap.range =
    j (g x) (plaqueTangentMap I g x).toLinearMap.range
  calc
    _ = j (f x) (plaqueTangentMap I g x).toLinearMap.range :=
      congrArg (j (f x)) hSame
    _ = _ := congrArg (fun y => j y (plaqueTangentMap I g x).toLinearMap.range) h.eq_of_nhds

/-- Two immersed plaques of the same dimension have the same transport
Jacobian when the first lies locally in the second and the second has
smooth coordinates that recover its parameter. -/
theorem plaqueTransportJacobian_eq_of_eventually_mem_plaque
    {f : P → M} {g : Q → M} {x : P} {y : Q} {U : Set Q} {read : M → Q}
    (hDim : Module.finrank ℝ P = Module.finrank ℝ Q)
    (hx : f x = g y) (hy : y ∈ U)
    (hF : MDifferentiableAt 𝓘(ℝ, P) I f x)
    (hG : MDifferentiableAt 𝓘(ℝ, Q) I g y)
    (hImm : Injective (mfderiv 𝓘(ℝ, P) I f x))
    (hRead : MDifferentiableAt I 𝓘(ℝ, Q) read (f x))
    (hReadEq : ∀ z ∈ U, read (g z) = z)
    (hSub : ∀ᶠ z in 𝓝 x, f z ∈ g '' U) (T : M → N) :
    plaqueTransportJacobian I I' f T x = plaqueTransportJacobian I I' g T y := by
  let r := read ∘ f
  have hAt : r x = y := by simp only [r, comp_apply, hx, hReadEq y hy]
  have hDiff : DifferentiableAt ℝ r x := (hRead.comp x hF).differentiableAt
  have hEq : f =ᶠ[𝓝 x] g ∘ r := by
    filter_upwards [hSub] with z hz
    obtain ⟨w, hw, he⟩ := hz
    simp only [r, comp_apply, ← he, hReadEq w hw]
  have hDer : @Eq (P →L[ℝ] E) (mfderiv 𝓘(ℝ, P) I f x) (mfderiv 𝓘(ℝ, P) I (g ∘ r) x) := by
    ext v
    exact DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq hEq) v
  have hG' : MDifferentiableAt 𝓘(ℝ, Q) I g (r x) := hAt ▸ hG
  have hR : Injective (fderiv ℝ r x) := by
    rw [hDer, mfderiv_comp x hG' hDiff.mdifferentiableAt,
      hDiff.hasFDerivAt.hasMFDerivAt.mfderiv] at hImm
    intro u v huv
    apply hImm
    exact congrArg (mfderiv 𝓘(ℝ, Q) I g (r x)) huv
  have hSurj : Surjective (fderiv ℝ r x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hR
  rw [plaqueTransportJacobian_congr_germ I I' hEq T,
    plaqueTransportJacobian_comp_param I I' hDiff hG' hSurj, hAt]

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
