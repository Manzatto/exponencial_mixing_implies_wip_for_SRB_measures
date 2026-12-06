import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianTransport
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedJacobian
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityTargetPlaques
import RenormalisationCLT.Manifold.RiemannianDistance

/-! The one-step volume rule for measurable cuts of a transported unstable plaque. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [SecondCountableTopology (TangentBundle I M)]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {du ds : ℕ} {lam δ κ : ℝ}

set_option maxHeartbeats 1000000 in
/-- A Borel cut of a forward image of a local unstable plaque has finite
leaf volume. It obeys change of variables under the geometric Jacobian. -/
theorem transported_localUnstable_volume_and_jacobian
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) (hAffine : HasAffineCharts (I := I) C)
    {x : M} (hx : x ∈ C.reg)
    {η : Eu du → Eu ds} (hη : ContDiff ℝ 1 η) (hηLip : LipschitzWith 1 η)
    (hGraph : ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1)
    (hNorm : ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hPair : ∀ y ∈ C.localUnstable x (C.rad x), ∀ z ∈ C.localUnstable x (C.rad x), ∀ n : ℕ,
      dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] z) ≤
        (C.rad x)⁻¹ ^ 2 * Real.exp (-κ * n) * dist y z)
    {φ : M → ℝ} (hφ : Measurable φ) {Z : Set M}
    (hRead : ∀ (f : Eu du → M) (u : Eu du), f u ∈ Z →
      MDifferentiableAt 𝓘(ℝ, Eu du) I f u → Injective (mfderiv 𝓘(ℝ, Eu du) I f u) →
      HasLocalBackwardBound T.toHomeomorph κ f u →
      φ (f u) = Real.log (plaqueTransportJacobian I I f T u))
    (k : ℕ) (hZ : (⇑T)^[k] '' C.localUnstable x (C.rad x) ⊆ Z)
    {W : Set M} (hW : MeasurableSet W) (hCut : W ⊆ (⇑T)^[k] '' C.localUnstable x (C.rad x)) :
    let vol := (μH[(du : ℝ)] : Measure M)
    vol W < ⊤ ∧ ((vol.restrict W).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map T =
      vol.restrict (T '' W) := by
  let vol := (μH[(du : ℝ)] : Measure M)
  let Y := C.localUnstable x (C.rad x)
  let f (u : Eu du) := C.chart x (u, η u)
  let F := ⇑(diffeoIterate T k) ∘ f
  obtain ⟨U, _, hU, hf, hfInj, hfImm, hfRange, _⟩ :=
    exists_open_param_of_localUnstable_cut C hAffine hx hη hGraph hNorm (W := Y)
      Subset.rfl (fun _ _ => ⟨1, zero_lt_one, inter_subset_left⟩)
  have hF : ContMDiffOn 𝓘(ℝ, Eu du) I 1 F U :=
    (diffeoIterate T k).contMDiff.comp_contMDiffOn hf
  have hFInj : InjOn F U := (diffeoIterate T k).injective.comp_injOn hfInj
  have hFImm (a : Eu du) (ha : a ∈ U) : Injective (plaqueTangentMap I F a) := by
    change Injective (plaqueTangentMap I (⇑(diffeoIterate T k) ∘ f) a)
    rw [plaqueTangentMap_comp I I ((hf.contMDiffAt (hU.mem_nhds ha)).mdifferentiableAt one_ne_zero)
      ((diffeoIterate T k).contMDiff.mdifferentiable one_ne_zero _)]
    exact (injective_mfderiv_diffeo _ _).comp (hfImm a ha)
  have hRange : F '' U = (⇑T)^[k] '' Y := by
    calc
      F '' U = (diffeoIterate T k) '' (f '' U) := by
        simpa only [F, Function.comp_def] using (image_image (⇑(diffeoIterate T k)) f U).symm
      _ = _ := by rw [show f '' U = Y from hfRange, coe_diffeoIterate]
  have hDim : (Module.finrank ℝ (Eu du) : ℝ) = (du : ℝ) := by simp [finrank_euclideanSpace]
  have hFinite : vol W < ⊤ := by
    obtain ⟨L, hL⟩ := Manifold.exists_lipschitzWith_of_contMDiff (⇑T)^[k] (T.contMDiff.iterate k)
    exact (measure_mono hCut).trans_lt ((hL.hausdorffMeasure_image_le (Nat.cast_nonneg du) Y).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
        (hausdorffMeasure_localUnstable_lt_top C hx hηLip hGraph hNorm)))
  refine ⟨hFinite, ?_⟩
  have hLocal (a : Eu du) (ha : a ∈ U) :
      HasLocalBackwardBound T.toHomeomorph κ F a := by
    have hNear : f ⁻¹' Y ∈ 𝓝 a :=
      mem_of_superset (hU.mem_nhds ha) (fun _ hu => hfRange ▸ mem_image_of_mem _ hu)
    obtain ⟨V, hV, hCon⟩ := exists_locallyUniform_backward_of_localUnstable C hPair
      ((hf.contMDiffAt (hU.mem_nhds ha)).continuousAt) hNear
    have hShift := eventually_locally_uniform_backward_forward_iterate
      (T := T.toHomeomorph) (K := (C.rad x)⁻¹ ^ 2) (q := κ) (f := f)
      (u := a) (U := V) (Eventually.of_forall fun n t ht => by
        simpa only [neg_mul] using hCon n t ht) k
    refine ⟨V, hV, (C.rad x)⁻¹ ^ 2 * Real.exp (κ * k), ?_⟩
    simpa only [F, Function.comp_apply, coe_diffeoIterate, Diffeomorph.coe_toHomeomorph] using hShift
  have hRead' (a : Eu du) (ha : a ∈ U) :
      ENNReal.ofReal (Real.exp (φ (F a))) =
        ENNReal.ofReal (plaqueTransportJacobian I I F T a) := by
    have hFa : F a ∈ Z := hZ (hRange ▸ mem_image_of_mem _ ha)
    have hFd := (hF.contMDiffAt (hU.mem_nhds ha)).mdifferentiableAt one_ne_zero
    have hFi : Injective (mfderiv 𝓘(ℝ, Eu du) I F a) := by
      intro v w hvw
      let L := NormedSpace.fromTangentSpace (𝕜 := ℝ) a
      apply L.injective
      apply hFImm a ha
      change mfderiv 𝓘(ℝ, Eu du) I F a (L.symm (L v)) =
        mfderiv 𝓘(ℝ, Eu du) I F a (L.symm (L w))
      simpa only [L.symm_apply_apply] using hvw
    have hJacPos : 0 < plaqueTransportJacobian I I F T a := by
      unfold plaqueTransportJacobian
      refine lt_of_le_of_ne (LinearMap.normDet_nonneg _)
        (Ne.symm ((LinearMap.normDet_ne_zero_tfae _).out 2 1 |>.mp (LinearMap.ker_eq_bot.mpr ?_)))
      exact (injective_mfderiv_diffeo T _).comp Subtype.val_injective
    rw [hRead F a hFa hFd hFi (hLocal a ha), Real.exp_log hJacPos]
  have hJac := map_withDensity_plaqueTransportJacobian_restrict I I hU hF hFInj hFImm
    T.contMDiff T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y _ => injective_mfderiv_diffeo T y)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hφ)) hRead' hW
    (hRange.symm ▸ hCut)
  rwa [hDim] at hJac

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
