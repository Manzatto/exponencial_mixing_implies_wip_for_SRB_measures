import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyMetricBounds
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyDistortion
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction

/-! Uniformly sized normalized tangent coordinates on the transverse model graphs. -/

open Set Metric MeasureTheory Manifold Bundle
open scoped ContDiff Manifold NNReal

noncomputable section

set_option synthInstance.maxHeartbeats 180000

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable.Charts SRBDensityAux

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

private theorem plaqueTangentMap_affine_transversal {c z : M} (L : Coord du ds ≃L[ℝ] E)
    {g : Eu ds → Eu du} {a : Eu ds} (hg : DifferentiableAt ℝ g a)
    (ha : (g a, a) ∈ (affineChart I c z L).source) :
    plaqueTangentMap I (fun b => affineChart I c z L (g b, b)) a =
      (plaqueTangentMap I (extChartAt I c).symm (L (g a, a) + extChartAt I c z)).comp
        (L.toContinuousLinearMap.comp (csGraphCLM (fderiv ℝ g a))) := by
  let ψ (b : Eu ds) := L (g b, b) + extChartAt I c z
  let e := extChartAt I c
  have hG : HasFDerivAt (fun b : Eu ds => (g b, b)) (csGraphCLM (fderiv ℝ g a)) a :=
    hg.hasFDerivAt.prodMk (hasFDerivAt_id a)
  have hψ : HasFDerivAt ψ (L.toContinuousLinearMap.comp (csGraphCLM (fderiv ℝ g a))) a :=
    (L.toContinuousLinearMap.hasFDerivAt.comp a hG).add_const _
  have hψm : MDifferentiableAt 𝓘(ℝ, Eu ds) 𝓘(ℝ, E) ψ a := hψ.differentiableAt.mdifferentiableAt
  have hD : MDifferentiableAt 𝓘(ℝ, E) I e.symm (ψ a) :=
    ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds ((mem_affineChart_source I).mp ha))).mdifferentiableAt
      (n := 1) one_ne_zero
  have hdf : fderiv ℝ ψ a = L.toContinuousLinearMap.comp (csGraphCLM (fderiv ℝ g a)) := hψ.fderiv
  change plaqueTangentMap I (e.symm ∘ ψ) a = _
  rw [plaqueTangentMap, mfderiv_comp a hD hψm, mfderiv_eq_fderiv, hdf]
  apply ContinuousLinearMap.ext
  intro w
  simp only [plaqueTangentMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- A positive power of the Lyapunov radius is a uniform parameter scale
on which every transverse graph with the prescribed slope regularity has
norms within a factor two of its frozen tangent norm. -/
theorem exists_transversal_metric_bounds_of_collared (hC : HasCollaredAffineCharts (I := I) C)
    {γ H₀ : ℝ} (hγ : γ ∈ Ioc 0 1) (hH₀ : 0 ≤ H₀) :
    ∃ c > 0, ∃ m > 0, ∃ B > 0, ∀ z ∈ C.reg, ∀ (g : Eu ds → Eu du),
      ContDiff ℝ 1 g → LipschitzWith 1 g →
      (∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ H₀ * (C.rad z)⁻¹ * ‖a - b‖ ^ γ) →
      ∀ b₀ : Eu ds, ‖((g b₀, b₀) : Coord du ds)‖ ≤ C.rad z / 2 →
      ∃ L₀ : Eu ds ≃L[ℝ] Eu ds,
        (∀ w, m * C.rad z * ‖w‖ ≤ ‖L₀ w‖ ∧ ‖L₀ w‖ ≤ B * ‖w‖) ∧
        ∀ a : Eu ds, ‖a - b₀‖ ≤ c * (C.rad z) ^ (2 * γ⁻¹) →
          (g a, a) ∈ ball (0 : Coord du ds) (C.rad z) ∧ ∀ w,
            ‖L₀ w‖ / 2 ≤ ‖plaqueTangentMap I (fun b => C.chart z (g b, b)) a w‖ ∧
            ‖plaqueTangentMap I (fun b => C.chart z (g b, b)) a w‖ ≤ 2 * ‖L₀ w‖ := by
  classical
  obtain ⟨A, frame, B, hB, R, hR, hFrame⟩ := hC
  obtain ⟨K, hK, hRelative⟩ := A.exists_inverseChart_relative_norm
  let N := A.coordinates.bound
  have hN : 0 < N := A.coordinates.bound_pos
  let m := (N * B)⁻¹
  have hm : 0 < m := inv_pos.mpr (mul_pos hN hB)
  let e := (8 * (N * B * H₀ / m + 1))⁻¹
  have he : 0 < e := inv_pos.mpr (by positivity)
  let c := min (min (1 / 4) ((8 * (K * B + 1))⁻¹)) (e ^ γ⁻¹)
  have hc : 0 < c := lt_min (lt_min (by norm_num) (inv_pos.mpr (by positivity))) (Real.rpow_pos_of_pos he _)
  have hc₄ : c ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hcK : c ≤ (8 * (K * B + 1))⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have hcPow : c ^ γ ≤ e := by
    refine (Real.rpow_le_rpow hc.le (min_le_right _ _) hγ.1.le).trans_eq ?_
    rw [← Real.rpow_mul he.le, inv_mul_cancel₀ hγ.1.ne', Real.rpow_one]
  refine ⟨c, hc, m, hm, N * B, mul_pos hN hB, fun z hz g hg hLip hHolder b₀ hb₀ => ?_⟩
  let ι := A.pick z
  let L := frame ⟨z, hz⟩
  let eOrd := extChartAt I (A.centre ι)
  let KOrd := eOrd '' closedBall (A.centre ι) (A.outer ι)
  let p (a : Eu ds) : Coord du ds := (g a, a)
  let Q (a : Eu ds) := L (p a) + eOrd z
  let r := C.rad z
  have hr : 0 < r := C.rad_pos z hz
  obtain ⟨hEq, hL, hInvL, _, hCollar⟩ := hFrame ⟨z, hz⟩
  have h₀ : p b₀ ∈ ball (0 : Coord du ds) r :=
    mem_ball_zero_iff.mpr (hb₀.trans_lt (half_lt_self hr))
  have hOrd (a : Eu ds) (ha : p a ∈ ball 0 r) : Q a ∈ KOrd := by
    have ha' : p a ∈ (affineChart I (A.centre ι) z L).source := by
      rw [← hEq]
      exact C.ball_subset_source _ hz ha
    have htar : Q a ∈ eOrd.target := (mem_affineChart_source I).mp ha'
    have hImage : C.chart z (p a) ∈ closedBall (A.centre ι) (A.outer ι) := hCollar ha
    refine ⟨C.chart z (p a), hImage, ?_⟩
    rw [hEq, affineChart_apply]
    exact eOrd.right_inv htar
  let S (a : Eu ds) := L.toContinuousLinearMap.comp (csGraphCLM (fderiv ℝ g a))
  let D := (plaqueTangentMap I eOrd.symm (Q b₀)).comp (S b₀)
  have hLower (w : Eu ds) : m * r * ‖w‖ ≤ ‖D w‖ := by
    have hVec : ‖w‖ ≤ ‖csGraphCLM (fderiv ℝ g b₀) w‖ := by
      change ‖w‖ ≤ max ‖fderiv ℝ g b₀ w‖ ‖w‖
      exact le_max_right _ _
    have hNw : ‖csGraphCLM (fderiv ℝ g b₀) w‖ ≤ (B * r⁻¹) * ‖S b₀ w‖ := by
      have hNorm := ((L.symm : E →L[ℝ] Coord du ds).le_opNorm (S b₀ w)).trans
        (mul_le_mul_of_nonneg_right hInvL (norm_nonneg _))
      change ‖L.symm (L (csGraphCLM (fderiv ℝ g b₀) w))‖ ≤ _ at hNorm
      rwa [L.symm_apply_apply] at hNorm
    have hDivide : r / B * ‖w‖ ≤ ‖S b₀ w‖ := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hB).mpr
      calc
        _ ≤ r * ((B * r⁻¹) * ‖S b₀ w‖) := mul_le_mul_of_nonneg_left (hVec.trans hNw) hr.le
        _ = _ := by field_simp
    have hOrdLow := (A.inverseChart_tangent_bounds ι (hOrd b₀ h₀) (S b₀ w)).1
    calc
      _ = N⁻¹ * (r / B * ‖w‖) := by dsimp [m]; field_simp
      _ ≤ N⁻¹ * ‖S b₀ w‖ := mul_le_mul_of_nonneg_left hDivide (inv_nonneg.mpr hN.le)
      _ ≤ _ := hOrdLow
  have hD : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro w hw
    have h := hLower w
    rw [hw, norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h (mul_pos hm hr)) (norm_nonneg _))
  obtain ⟨L₀, hL₀⟩ := exists_normalizing_transversalEquiv D hD
  have hUpper (w : Eu ds) : ‖D w‖ ≤ (N * B) * ‖w‖ := by
    have hSlope : ‖fderiv ℝ g b₀‖ ≤ 1 := by
      simpa only [NNReal.coe_one] using (norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := b₀))
    have hGraphBound : ‖csGraphCLM (fderiv ℝ g b₀) w‖ ≤ ‖w‖ := by
      change max ‖fderiv ℝ g b₀ w‖ ‖w‖ ≤ ‖w‖
      exact max_le (((fderiv ℝ g b₀).le_opNorm w).trans
        (mul_le_of_le_one_left (norm_nonneg _) hSlope)) le_rfl
    have hFrameBound : ‖S b₀ w‖ ≤ B * ‖w‖ :=
      ((L : Coord du ds →L[ℝ] E).le_opNorm _).trans
        (mul_le_mul hL hGraphBound (norm_nonneg _) hB.le)
    calc
      ‖D w‖ ≤ N * ‖S b₀ w‖ := (A.inverseChart_tangent_bounds ι (hOrd b₀ h₀) (S b₀ w)).2
      _ ≤ N * (B * ‖w‖) := mul_le_mul_of_nonneg_left hFrameBound hN.le
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨L₀, fun w => ⟨(hLower w).trans_eq (hL₀ w).symm, (hL₀ w).trans_le (hUpper w)⟩, fun a ha => ?_⟩
  have hRadPow : r ^ (2 * γ⁻¹) ≤ r := by
    have hExp : 1 ≤ 2 * γ⁻¹ := by linarith [(one_le_inv₀ hγ.1).mpr hγ.2]
    have h := Real.rpow_le_rpow_of_exponent_ge hr (C.rad_le_one z) hExp
    simpa only [Real.rpow_one] using h
  have ha₄ : ‖a - b₀‖ ≤ r / 4 :=
    (ha.trans (mul_le_mul hc₄ hRadPow (Real.rpow_nonneg hr.le _) (by norm_num))).trans_eq (by ring)
  have hBase : ‖p a - p b₀‖ = ‖a - b₀‖ := by
    have h := hLip.dist_le_mul a b₀
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
    exact max_eq_right h
  have haSrc : p a ∈ ball (0 : Coord du ds) r := by
    apply mem_ball_zero_iff.mpr
    have h := norm_le_norm_sub_add (p a) (p b₀)
    rw [hBase] at h
    linarith only [h, hb₀, ha₄, hr]
  have hDelta : dist (Q a) (Q b₀) ≤ B * ‖a - b₀‖ := by
    rw [dist_eq_norm]
    change ‖L (p a) + eOrd z - (L (p b₀) + eOrd z)‖ ≤ _
    rw [add_sub_add_right_eq_sub, ← map_sub]
    exact ((L : Coord du ds →L[ℝ] E).le_opNorm _).trans
      (by rw [hBase]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hΔsmall : K * dist (Q a) (Q b₀) ≤ 1 / 8 := by
    have haC : ‖a - b₀‖ ≤ c := ha.trans (mul_le_of_le_one_right hc.le
      (hRadPow.trans (C.rad_le_one z)))
    calc
      _ ≤ (K * B) * c := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hDelta.trans (mul_le_mul_of_nonneg_left haC hB.le)) hK
      _ ≤ _ := by
        have h1 := (le_inv_mul_iff₀ (show 0 < 8 * (K * B + 1) by positivity)).mp
          (show c ≤ (8 * (K * B + 1))⁻¹ * 1 from by simpa using hcK)
        nlinarith only [h1, hc.le]
  have hPert : ‖S a - S b₀‖ ≤ B * (H₀ * r⁻¹ * ‖a - b₀‖ ^ γ) := by
    change ‖L.toContinuousLinearMap.comp (csGraphCLM (fderiv ℝ g a)) -
      L.toContinuousLinearMap.comp (csGraphCLM (fderiv ℝ g b₀))‖ ≤ _
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hL
      ((norm_csGraphCLM_sub_le _ _).trans (hHolder a b₀)) (norm_nonneg _) hB.le)
  have hSmall : ‖plaqueTangentMap I eOrd.symm (Q b₀)‖ * (B * (H₀ * r⁻¹ * ‖a - b₀‖ ^ γ)) ≤
      (1 / 8) * (m * r) := by
    have hNorm : ‖plaqueTangentMap I eOrd.symm (Q b₀)‖ ≤ N :=
      ContinuousLinearMap.opNorm_le_bound _ hN.le (fun w => (A.inverseChart_tangent_bounds ι (hOrd b₀ h₀) w).2)
    have hPow : ‖a - b₀‖ ^ γ ≤ e * r ^ 2 := by
      refine (Real.rpow_le_rpow (norm_nonneg _) ha hγ.1.le).trans ?_
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
        mul_assoc, inv_mul_cancel₀ hγ.1.ne', mul_one, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right hcPow (sq_nonneg r)
    have hWeight : H₀ * r⁻¹ * ‖a - b₀‖ ^ γ ≤ H₀ * (e * r) := by
      calc
        _ ≤ H₀ * r⁻¹ * (e * r ^ 2) := mul_le_mul_of_nonneg_left hPow (by positivity)
        _ = _ := by field_simp
    calc
      _ ≤ N * (B * (H₀ * (e * r))) := mul_le_mul hNorm
        (mul_le_mul_of_nonneg_left hWeight hB.le) (by positivity) hN.le
      _ ≤ _ := by
        have hDen : 0 < 8 * (N * B * H₀ / m + 1) := by positivity
        have hStep : N * B * H₀ * e ≤ m / 8 := by
          dsimp [e]
          rw [← div_eq_mul_inv, div_le_iff₀ hDen]
          rw [show m / 8 * (8 * (N * B * H₀ / m + 1)) = N * B * H₀ + m by field_simp]
          linarith
        calc
          _ = (N * B * H₀ * e) * r := by ring
          _ ≤ (m / 8) * r := mul_le_mul_of_nonneg_right hStep hr.le
          _ = _ := by ring
  have hLen (w : E) :
      ‖plaqueTangentMap I eOrd.symm (Q a) w‖ ≤ (1 + (1 / 8 : ℝ)) * ‖plaqueTangentMap I eOrd.symm (Q b₀) w‖ ∧
      ‖plaqueTangentMap I eOrd.symm (Q b₀) w‖ ≤ (1 + (1 / 8 : ℝ)) * ‖plaqueTangentMap I eOrd.symm (Q a) w‖ := by
    constructor
    · exact (hRelative ι _ (hOrd a haSrc) _ (hOrd b₀ h₀) w).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hΔsmall]) (norm_nonneg _))
    · have h := hRelative ι _ (hOrd b₀ h₀) _ (hOrd a haSrc) w
      rw [dist_comm (Q b₀) (Q a)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hΔsmall]) (norm_nonneg _))
  refine ⟨haSrc, fun w => ?_⟩
  have hCompare := transverse_tangent_norm_comparison (plaqueTangentMap I eOrd.symm (Q a))
    (plaqueTangentMap I eOrd.symm (Q b₀)) (S a) (S b₀)
    (s := (1 / 8 : ℝ)) (by norm_num) (by norm_num) hPert hSmall hLower hLen w
  have ha' : p a ∈ (affineChart I (A.centre ι) z L).source := by
    rw [← hEq]
    exact C.ball_subset_source _ hz haSrc
  have hGraph : ‖plaqueTangentMap I (fun b => C.chart z (g b, b)) a w‖ =
      ‖plaqueTangentMap I eOrd.symm (Q a) (S a w)‖ := by
    rw [hEq, plaqueTangentMap_affine_transversal L (hg.differentiable one_ne_zero a) ha']
    rfl
  rw [hGraph, hL₀]
  change ‖plaqueTangentMap I eOrd.symm (Q b₀) (S b₀ w)‖ / 2 ≤ _ ∧
    _ ≤ 2 * ‖plaqueTangentMap I eOrd.symm (Q b₀) (S b₀ w)‖
  have hA := norm_nonneg (plaqueTangentMap I eOrd.symm (Q a) (S a w))
  have hB := norm_nonneg (plaqueTangentMap I eOrd.symm (Q b₀) (S b₀ w))
  constructor
  · norm_num at hCompare
    linarith only [hCompare.2, hA]
  · norm_num at hCompare
    linarith only [hCompare.1, hB]

end RenormalisationCLT.Pesin.Maldonado
