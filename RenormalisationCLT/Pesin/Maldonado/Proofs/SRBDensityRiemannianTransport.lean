import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianArea
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueKernel

/-! Change of variables on an embedded plaque. -/

open Set Manifold Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E E' P : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace P] [BorelSpace P]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I' x)]
  [IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace I' x)]
  [IsRiemannianManifold I' N] [MeasurableSpace N] [BorelSpace N]

/-- Transport the volume of an embedded plaque weighted by the tangential
Jacobian of the ambient map. The result is the Riemannian plaque volume on the
image, in the original plaque dimension. -/
theorem map_withDensity_plaqueTransportJacobian
    {U : Set P} (hU : IsOpen U)
    {f : P → M} (hf : ContMDiffOn 𝓘(ℝ, P) I 1 f U) (hInj : InjOn f U)
    (hD : ∀ x ∈ U, Function.Injective (plaqueTangentMap I f x))
    {T : M → N} (hT : ContMDiff I I' 1 T) (hTi : InjOn T (f '' U))
    (hDT : ∀ y ∈ f '' U, Function.Injective (mfderiv I I' T y))
    {J : M → ℝ≥0∞} (hJ : Measurable J)
    (hJac : ∀ x ∈ U, J (f x) = ENNReal.ofReal (plaqueTransportJacobian I I' f T x)) :
    (((μH[(Module.finrank ℝ P : ℝ)] : Measure M).restrict (f '' U)).withDensity J).map T =
      (μH[(Module.finrank ℝ P : ℝ)] : Measure N).restrict ((T ∘ f) '' U) := by
  classical
  let g := T ∘ f
  have hg : ContMDiffOn 𝓘(ℝ, P) I' 1 g U := hT.comp_contMDiffOn hf
  have hgi : InjOn g U := hTi.comp hInj (by intro _ hx; exact mem_image_of_mem f hx)
  have hgD (x : P) (hx : x ∈ U) : Function.Injective (plaqueTangentMap I' g x) := by
    change Function.Injective (plaqueTangentMap I' (T ∘ f) x)
    rw [plaqueTangentMap_comp I I' ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero)
      (hT.mdifferentiable one_ne_zero (f x))]
    exact (hDT (f x) (mem_image_of_mem _ hx)).comp (hD x hx)
  have hArea₀ := hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I hU hf hInj hD
  have hArea₁ := hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I' hU hg hgi hgD
  let F := U.piecewise f (fun _ => f 0)
  let J₀ := U.piecewise (fun x => ENNReal.ofReal (plaqueAreaJacobian I f x)) (fun _ => 0)
  let J₁ := U.piecewise (fun x => ENNReal.ofReal (plaqueAreaJacobian I' g x)) (fun _ => 0)
  have hUF : EqOn F f U := fun _ hx => piecewise_eq_of_mem U _ _ hx
  have hUg : EqOn (T ∘ F) g U := fun x hx => congrArg T (hUF hx)
  have hF : Measurable F :=
    hf.continuousOn.measurable_piecewise continuous_const.continuousOn hU.measurableSet
  have hJ₀ : Measurable J₀ :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_plaqueAreaJacobian I hU hf)).measurable_piecewise
        continuous_const.continuousOn hU.measurableSet
  have hA₀ (s : Set P) (hsU : s ⊆ U) (hs : MeasurableSet s) :
      μH[(Module.finrank ℝ P : ℝ)] (F '' s) =
        ∫⁻ x in s, J₀ x ∂(μH[(Module.finrank ℝ P : ℝ)] : Measure P) := by
    rw [(hUF.mono hsU).image_eq, hArea₀ s hsU hs]
    apply setLIntegral_congr_fun hs
    intro x hx
    simp only [J₀, piecewise_eq_of_mem U _ _ (hsU hx)]
  have hA₁ (s : Set P) (hsU : s ⊆ U) (hs : MeasurableSet s) :
      μH[(Module.finrank ℝ P : ℝ)] ((T ∘ F) '' s) =
        ∫⁻ x in s, J₁ x ∂(μH[(Module.finrank ℝ P : ℝ)] : Measure P) := by
    rw [(hUg.mono hsU).image_eq, hArea₁ s hsU hs]
    apply setLIntegral_congr_fun hs
    intro x hx
    simp only [J₁, piecewise_eq_of_mem U _ _ (hsU hx)]
  have hProd (x : P) (hx : x ∈ U) : J₀ x * J (F x) = J₁ x := by
    dsimp only [J₀, J₁]
    rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ hx, hUF hx, hJac x hx]
    have hNonneg : 0 ≤ plaqueTransportJacobian I I' f T x := LinearMap.normDet_nonneg _
    rw [show plaqueAreaJacobian I' g x =
      plaqueTransportJacobian I I' f T x * plaqueAreaJacobian I f x from
        plaqueAreaJacobian_comp I I' ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero)
          (hT.mdifferentiable one_ne_zero (f x)),
      ENNReal.ofReal_mul hNonneg, mul_comm]
  rw [← hUF.image_eq, ← hUg.image_eq]
  exact map_withDensity_hausdorff_plaque μH[(Module.finrank ℝ P : ℝ)] _ hU.measurableSet
    hF hT.continuous.measurable hJ₀ hJ hA₀ hA₁ hProd

/-- The change of variables on a whole plaque restricts to arbitrary
measurable cuts of that plaque, including measurable partition atoms. -/
theorem map_withDensity_plaqueTransportJacobian_restrict
    {U : Set P} (hU : IsOpen U)
    {f : P → M} (hf : ContMDiffOn 𝓘(ℝ, P) I 1 f U) (hInj : InjOn f U)
    (hD : ∀ x ∈ U, Function.Injective (plaqueTangentMap I f x))
    {T : M → N} (hT : ContMDiff I I' 1 T) (hEmb : MeasurableEmbedding T)
    (hDT : ∀ y ∈ f '' U, Function.Injective (mfderiv I I' T y))
    {J : M → ℝ≥0∞} (hJ : Measurable J)
    (hJac : ∀ x ∈ U, J (f x) = ENNReal.ofReal (plaqueTransportJacobian I I' f T x))
    {B : Set M} (hB : MeasurableSet B) (hSub : B ⊆ f '' U) :
    (((μH[(Module.finrank ℝ P : ℝ)] : Measure M).restrict B).withDensity J).map T =
      (μH[(Module.finrank ℝ P : ℝ)] : Measure N).restrict (T '' B) := by
  have h := map_withDensity_plaqueTransportJacobian I I' hU hf hInj hD hT
    hEmb.injective.injOn hDT hJ hJac
  have hImage : T '' B ⊆ (T ∘ f) '' U := by
    change T '' B ⊆ (fun x => T (f x)) '' U
    rw [← image_image T f U]
    exact image_mono hSub
  have hCut := congrArg (fun m : Measure N => m.restrict (T '' B)) h
  rw [Measure.restrict_map hEmb.measurable (hEmb.measurableSet_image.mpr hB),
    hEmb.injective.preimage_image, restrict_withDensity hB,
    Measure.restrict_restrict_of_subset hSub, Measure.restrict_restrict_of_subset hImage] at hCut
  exact hCut

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
