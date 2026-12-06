import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityOneStep
import RenormalisationCLT.Pesin.Unstable.AffineChartSmooth
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! The area ratio in Lyapunov coordinates is the ambient unstable Jacobian. -/

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
  {T : M ≃ₘ^1⟮I, I⟯ M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

theorem chart_mDifferentiableAt_and_injective (hC : HasAffineCharts (I := I) C)
    {x : M} (hx : x ∈ C.reg) {p : Coord du ds} (hp : p ∈ (C.chart x).source) :
    MDifferentiableAt 𝓘(ℝ, Coord du ds) I (C.chart x) p ∧
      Function.Injective (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) p) := by
  obtain ⟨c, L, hEq⟩ := hC x hx
  rw [hEq] at hp ⊢
  exact ⟨(contMDiffAt_affineChart hp).mdifferentiableAt (by simp),
    injective_mfderiv_affineChart hp⟩

private theorem plaqueAreaJacobian_eventuallyEq {f g : Eu du → M} {a : Eu du}
    (hEq : f =ᶠ[𝓝 a] g) : plaqueAreaJacobian I f a = plaqueAreaJacobian I g a := by
  have hPt : f a = g a := hEq.eq_of_nhds
  have hD : plaqueTangentMap I f a = plaqueTangentMap I g a := by
    unfold plaqueTangentMap
    rw [hEq.mfderiv_eq]
    rfl
  unfold plaqueAreaJacobian
  change (plaqueTangentMap I f a).toLinearMap.normDet = (plaqueTangentMap I g a).toLinearMap.normDet
  rw [hD]
  generalize hP : f a = p
  rw [hP] at hPt
  subst p
  rfl

set_option synthInstance.maxHeartbeats 100000 in
/-- On the region where both chart steps are defined, the coordinate area
ratio is exactly the Jacobian of the diffeomorphism along the plaque. -/
theorem chartGraphLogJac_eq_log_plaqueTransportJacobian
    (hC : HasAffineCharts (I := I) C) {x : M} (hx : x ∈ C.reg)
    {η : Eu du → Eu ds} {a : Eu du} (hη : DifferentiableAt ℝ η a)
    (ha : (a, η a) ∈ ball 0 (C.rad x))
    (ha' : C.fext x (a, η a) ∈ ball 0 (C.rad (T x))) :
    chartGraphLogJac C x η a =
      Real.log (plaqueTransportJacobian I I (fun u : Eu du => C.chart x (u, η u)) T a) := by
  let g (u : Eu du) : Coord du ds := (u, η u)
  let p := g a
  let h := (C.fext x : Coord du ds → Coord du ds) ∘ g
  let f₀ := (C.chart x : Coord du ds → M) ∘ g
  let f₁ := (C.chart (T.toHomeomorph x) : Coord du ds → M) ∘ h
  let A := graphCLM (fderiv ℝ η a)
  let B := fderiv ℝ (C.fext x) p ∘L A
  have hg : HasFDerivAt g A a := (hasFDerivAt_id a).prodMk hη.hasFDerivAt
  have hh : HasFDerivAt h B a :=
    ((C.contDiff_fext x).differentiable one_ne_zero p).hasFDerivAt.comp a hg
  obtain ⟨hC₀, hC₀i⟩ :=
    chart_mDifferentiableAt_and_injective hC hx (C.ball_subset_source x hx ha)
  have hx' := (C.apply_mem_reg_iff x).mpr hx
  obtain ⟨hC₁, _⟩ :=
    chart_mDifferentiableAt_and_injective hC hx' (C.ball_subset_source (T.toHomeomorph x) hx' ha')
  have hf₀ : MDifferentiableAt 𝓘(ℝ, Eu du) I f₀ a :=
    hC₀.comp a hg.hasMFDerivAt.mdifferentiableAt
  have hD₀ : plaqueTangentMap I f₀ a = (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) p).comp A := by
    unfold plaqueTangentMap
    rw [mfderiv_comp a hC₀ hg.hasMFDerivAt.mdifferentiableAt, hg.hasMFDerivAt.mfderiv]
    rfl
  have hD₁ : plaqueTangentMap I f₁ a =
      (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart (T.toHomeomorph x)) (C.fext x p)).comp B := by
    unfold plaqueTangentMap
    rw [mfderiv_comp a hC₁ hh.hasMFDerivAt.mdifferentiableAt, hh.hasMFDerivAt.mfderiv]
    rfl
  have hi₀ : Function.Injective (plaqueTangentMap I f₀ a) := by
    rw [hD₀]
    exact hC₀i.comp (fun u v huv => congrArg Prod.fst huv)
  have hT : MDifferentiableAt I I T (f₀ a) := T.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero
  have hTi : Function.Injective (mfderiv I I T (f₀ a)) :=
    (T.mfderivToContinuousLinearEquiv one_ne_zero (f₀ a)).injective
  have hiT : Function.Injective (plaqueTangentMap I (T ∘ f₀) a) := by
    rw [plaqueTangentMap_comp I I hf₀ hT]
    exact hTi.comp hi₀
  have hEq : f₁ =ᶠ[𝓝 a] (⇑T ∘ f₀) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ha)] with u hu
    exact (C.chart_fext x hx (g u) hu).2
  have hArea := plaqueAreaJacobian_eventuallyEq (I := I) hEq
  have hPos₀ := plaqueAreaJacobian_pos I hi₀
  have hPos₁ := plaqueAreaJacobian_pos I hiT
  change chartGraphLogJac C x η a = Real.log (plaqueTransportJacobian I I f₀ T a)
  rw [plaqueTransportJacobian_eq_div I I hf₀ hT hi₀, Real.log_div hPos₁.ne' hPos₀.ne', ← hArea]
  unfold plaqueAreaJacobian
  rw [hD₀, hD₁]
  rfl

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
