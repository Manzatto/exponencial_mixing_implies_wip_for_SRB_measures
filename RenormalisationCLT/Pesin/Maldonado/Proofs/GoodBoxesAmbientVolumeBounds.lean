import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesAmbientVolume
import RenormalisationCLT.Pesin.Unstable.AffineChartSmooth

/-! Uniform relative area bounds on a fixed Pesin block. -/

open Set Metric Filter Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- A positive continuous function on a compact set stays inside a narrow
relative interval near each point, with a uniform choice of radius. -/
theorem exists_uniform_relative_window {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {J : X → ℝ} (hJ : ContinuousOn J K) (hPos : ∀ x ∈ K, 0 < J x)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ x ∈ K, ∃ a > 0, ∀ y ∈ K, dist y x < r → a ≤ J y ∧ J y ≤ (1 + η) * a := by
  by_cases hEmpty : K.Nonempty
  · obtain ⟨x₀, hx₀, hMin⟩ := hK.exists_isMinOn hEmpty hJ
    let θ := η / (2 + η)
    have hDen : 0 < 2 + η := by positivity
    have hθ : 0 < θ := div_pos hη hDen
    have hθ₁ : θ < 1 := (div_lt_one hDen).mpr (by linarith)
    have hId : (1 + η) * (1 - θ) = 1 + θ := by dsimp [θ]; field_simp; ring
    obtain ⟨r, hr, hMod⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hJ)
      (θ * J x₀) (mul_pos hθ (hPos x₀ hx₀))
    refine ⟨r, hr, fun x hx => ⟨(1 - θ) * J x, mul_pos (sub_pos.mpr hθ₁) (hPos x hx), ?_⟩⟩
    intro y hy hd
    have hh := abs_lt.mp (by simpa only [Real.dist_eq] using hMod y hy x hx hd)
    have hLe := mul_le_mul_of_nonneg_left (hMin hx) hθ.le
    constructor
    · nlinarith only [hh.1, hLe]
    · rw [← mul_assoc, hId]
      nlinarith only [hh.2, hLe]
  · exact ⟨1, zero_lt_one, fun x hx => (hEmpty ⟨x, hx⟩).elim⟩

open SRBDensityAux PesinUnstable.Charts

variable {P E H M : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The area factor of the inverse ordinary chart, read as a function of the
manifold point. -/
def ordinaryChartArea (c x : M) : ℝ :=
  plaqueAreaJacobian I ((extChartAt I c).symm : E → M) (extChartAt I c x)

/-- The area factor of the ordinary chart is continuous throughout its
manifold domain. -/
theorem continuousOn_ordinaryChartArea (c : M) :
    ContinuousOn (ordinaryChartArea (I := I) c) (extChartAt I c).source := by
  have hOrd : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I c).symm (extChartAt I c).target :=
    contMDiffOn_extChartAt_symm c
  exact (continuousOn_plaqueAreaJacobian I (isOpen_extChartAt_target c) (hOrd.of_le (by simp))).comp
    (continuousOn_extChartAt (I := I) c) (fun _ hp => (extChartAt I c).map_source hp)

/-- The differential of the inverse ordinary chart is injective on its domain. -/
theorem injective_mfderiv_ordinaryChart_symm {c : M} {p : E} (hp : p ∈ (extChartAt I c).target) :
    Function.Injective (mfderiv 𝓘(ℝ, E) I (extChartAt I c).symm p) := by
  let e := extChartAt I c
  have hEq : e ∘ e.symm =ᶠ[𝓝 p] (id : E → E) :=
    Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target c).mem_nhds hp) (fun _ => e.right_inv)
  have hI' : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm p :=
    (contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds hp)
  have hI : MDifferentiableAt 𝓘(ℝ, E) I e.symm p := hI'.mdifferentiableAt (by simp)
  have hE : MDifferentiableAt I 𝓘(ℝ, E) e (e.symm p) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    apply contMDiffOn_extChartAt.contMDiffAt
    rw [← extChartAt_source I c]
    exact (isOpen_extChartAt_source c).mem_nhds (e.map_target hp)
  have hh := mfderiv_comp p hE hI
  rw [hEq.mfderiv_eq, mfderiv_id] at hh
  have hLeft : Function.LeftInverse (mfderiv I 𝓘(ℝ, E) e (e.symm p)) (mfderiv 𝓘(ℝ, E) I e.symm p) :=
    fun z => congrArg (fun D : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p => D z) hh.symm
  exact hLeft.injective

/-- The ordinary chart's area factor is positive throughout its domain. -/
theorem ordinaryChartArea_pos {c x : M} (hx : x ∈ (extChartAt I c).source) :
    0 < ordinaryChartArea (I := I) c x :=
  plaqueAreaJacobian_pos I ((injective_mfderiv_ordinaryChart_symm ((extChartAt I c).map_source hx)).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I c x)).symm.injective)

/-- An affine coordinate change multiplies the area factor of the ordinary
chart by the constant norm determinant of the linear frame. -/
theorem affineChart_areaJacobian_eq {c x : M} {L : P ≃L[ℝ] E} {p : P}
    (hp : p ∈ (affineChart I c x L).source) :
    plaqueAreaJacobian I (affineChart I c x L) p =
      ordinaryChartArea (I := I) c (affineChart I c x L p) * L.toLinearEquiv.toLinearMap.normDet := by
  let F (q : P) := L q + extChartAt I c x
  let e := extChartAt I c
  have hF : HasFDerivAt F L.toContinuousLinearMap p := L.toContinuousLinearMap.hasFDerivAt.add_const _
  have hFp : F p ∈ e.target := (mem_affineChart_source I).mp hp
  have hD' : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm (F p) :=
    (contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds hFp)
  have hD : MDifferentiableAt 𝓘(ℝ, E) I e.symm (F p) := hD'.mdifferentiableAt (by simp)
  have hDF : plaqueTangentMap 𝓘(ℝ, E) F p = L.toContinuousLinearMap := by
    unfold plaqueTangentMap
    rw [mfderiv_eq_fderiv, hF.fderiv]
    rfl
  have hComp : plaqueTangentMap I (e.symm ∘ F) p =
      (plaqueTangentMap I e.symm (F p)).comp L.toContinuousLinearMap := by
    rw [plaqueTangentMap_comp 𝓘(ℝ, E) I hF.differentiableAt.mdifferentiableAt hD, hDF]
    rfl
  change plaqueAreaJacobian I (e.symm ∘ F) p = ordinaryChartArea (I := I) c (e.symm (F p)) * _
  rw [plaqueAreaJacobian, hComp]
  change ((plaqueTangentMap I e.symm (F p)).toLinearMap ∘ₗ L.toLinearEquiv.toLinearMap).normDet = _
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ L.toLinearEquiv.finrank_eq, ordinaryChartArea, e.right_inv hFp]
  rfl

end RenormalisationCLT.Pesin.Maldonado
