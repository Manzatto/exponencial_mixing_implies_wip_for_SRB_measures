import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityCollaredMetric
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityMetricDistortion

/-! A comparison for affine Lyapunov chart derivatives composed with
coordinate tangent maps, with one inverse Pesin radius in the error. -/

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

open PesinUnstable.Charts

variable {E V P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup P]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

omit [NormedAddCommGroup P] [FiniteDimensional ℝ E] [CompactSpace M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] in
theorem mfderiv_affineChart_eq (c x : M) (L : V ≃L[ℝ] E) {p : V}
    (hp : p ∈ (affineChart I c x L).source) :
    mfderiv 𝓘(ℝ, V) I (affineChart I c x L) p =
      (plaqueTangentMap I (extChartAt I c).symm (L p + extChartAt I c x)).comp L.toContinuousLinearMap := by
  let F (q : V) := L q + extChartAt I c x
  let e := extChartAt I c
  have hF : HasFDerivAt F L.toContinuousLinearMap p := L.toContinuousLinearMap.hasFDerivAt.add_const _
  have hFp : F p ∈ e.target := (mem_affineChart_source I).mp hp
  have hD : MDifferentiableAt 𝓘(ℝ, E) I e.symm (F p) :=
    ((contMDiffOn_extChartAt_symm c (n := 1)).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hFp)).mdifferentiableAt one_ne_zero
  have hDF : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) F p = L.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv, hF.fderiv]
    rfl
  change mfderiv 𝓘(ℝ, V) I (e.symm ∘ F) p = _
  rw [mfderiv_comp p hD hF.differentiableAt.mdifferentiableAt, hDF]
  rfl

/-- The same chart compares tangent vectors at two positions and with two
coordinate directions. Its metric term is uniform along the collars.
The direction term uses the tempered inverse frame bound. -/
theorem exists_affineChart_relative_norm
    [NormedSpace ℝ P]
    {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] {lam δ : ℝ} {du ds : ℕ}
    {C : LyapunovCharts T.toHomeomorph μ lam δ du ds} (hC : HasCollaredAffineCharts (I := I) C) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ C.reg, ∀ p ∈ ball 0 (C.rad x), ∀ q ∈ ball 0 (C.rad x),
      ∀ (A B : P →L[ℝ] Coord du ds) (m : ℝ), 0 < m →
      (∀ v, m * ‖v‖ ≤ ‖B v‖) → ∀ v : P,
      ‖mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) p (A v)‖ ≤
        (1 + K * (dist p q + (C.rad x)⁻¹ * ‖A - B‖ / m)) *
          ‖mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) q (B v)‖ := by
  obtain ⟨S, frame, b, hb, _, _, hChart⟩ := hC
  obtain ⟨L, hL, hMetric⟩ := S.exists_inverseChart_relative_norm
  let B₀ := S.coordinates.bound
  have hB₀ : 0 < B₀ := S.coordinates.bound_pos
  let c₁ := L * b
  let c₂ := (B₀ * b) ^ 2
  have hc₁ : 0 ≤ c₁ := mul_nonneg hL hb.le
  have hc₂ : 0 ≤ c₂ := sq_nonneg _
  refine ⟨c₁ + c₂, add_nonneg hc₁ hc₂, ?_⟩
  intro x hx p hp q hq A B m hm hB v
  let x' : C.reg := ⟨x, hx⟩
  let i := S.pick x
  let c := S.centre i
  let F := frame x'
  let e := extChartAt I c
  let t (w : Coord du ds) := F w + e x
  obtain ⟨hEq, hF, hFi, _, hIn⟩ := hChart x'
  have hpSrc : p ∈ (affineChart I c x F).source := hEq ▸ C.ball_subset_source x hx hp
  have hqSrc : q ∈ (affineChart I c x F).source := hEq ▸ C.ball_subset_source x hx hq
  have hK {w : Coord du ds} (hw : w ∈ ball 0 (C.rad x))
      (hwSrc : w ∈ (affineChart I c x F).source) :
      t w ∈ e '' closedBall c (S.outer i) := by
    have hh := hIn hw
    rw [hEq] at hh
    exact ⟨e.symm (t w), hh, e.right_inv ((mem_affineChart_source I).mp hwSrc)⟩
  have hpK := hK hp hpSrc
  have hqK := hK hq hqSrc
  have hdist : dist (t p) (t q) ≤ b * dist p q := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖F p + e x - (F q + e x)‖ ≤ _
    rw [add_sub_add_right_eq_sub, ← map_sub]
    exact (F.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  rw [hEq, mfderiv_affineChart_eq c x F hpSrc, mfderiv_affineChart_eq c x F hqSrc]
  change ‖plaqueTangentMap I e.symm (t p) (F (A v))‖ ≤ _ * ‖plaqueTangentMap I e.symm (t q) (F (B v))‖
  let U := plaqueTangentMap I e.symm (t p)
  let W := plaqueTangentMap I e.symm (t q)
  let z := W (F (B v))
  have hr : 0 ≤ (C.rad x)⁻¹ := inv_nonneg.mpr (C.rad_pos x hx).le
  have hControl : ‖v‖ ≤ B₀ * b * (C.rad x)⁻¹ / m * ‖z‖ := by
    have hFrame : ‖B v‖ ≤ (b * (C.rad x)⁻¹) * ‖F (B v)‖ := by
      calc
        ‖B v‖ = ‖F.symm (F (B v))‖ := by rw [F.symm_apply_apply]
        _ ≤ _ := (F.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hFi (norm_nonneg _))
    have hInv := (S.inverseChart_tangent_bounds i hqK (F (B v))).1
    have hLow : ‖F (B v)‖ ≤ B₀ * ‖z‖ := by
      rw [← div_eq_inv_mul] at hInv
      simpa only [mul_comm] using (div_le_iff₀ hB₀).mp hInv
    have hl := (hB v).trans (hFrame.trans (mul_le_mul_of_nonneg_left hLow (mul_nonneg hb.le hr)))
    rw [show b * (C.rad x)⁻¹ * (B₀ * ‖z‖) = B₀ * b * (C.rad x)⁻¹ * ‖z‖ by ring] at hl
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hl)
  have hChange : ‖U (F (A v - B v))‖ ≤ c₂ * ((C.rad x)⁻¹ * ‖A - B‖ / m) * ‖z‖ := by
    calc
      _ ≤ B₀ * ‖F (A v - B v)‖ := (S.inverseChart_tangent_bounds i hpK _).2
      _ ≤ B₀ * (b * ‖A v - B v‖) := by
        exact mul_le_mul_of_nonneg_left ((F.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hF (norm_nonneg _))) hB₀.le
      _ ≤ B₀ * (b * (‖A - B‖ * ‖v‖)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((A - B).le_opNorm _) hb.le) hB₀.le
      _ ≤ B₀ * (b * (‖A - B‖ * (B₀ * b * (C.rad x)⁻¹ / m * ‖z‖))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hControl (norm_nonneg _)) hb.le) hB₀.le
      _ = _ := by dsimp [c₂]; ring
  have hSame : ‖U (F (B v))‖ ≤ (1 + c₁ * dist p q) * ‖z‖ := by
    refine (hMetric i (t p) hpK (t q) hqK _).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right ?_ 1) (norm_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdist hL
  have hSum :
      c₁ * dist p q + c₂ * ((C.rad x)⁻¹ * ‖A - B‖ / m) ≤
        (c₁ + c₂) * (dist p q + (C.rad x)⁻¹ * ‖A - B‖ / m) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc₂) dist_nonneg)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc₁)
        (div_nonneg (mul_nonneg hr (norm_nonneg _)) hm.le))
  change ‖U (F (A v))‖ ≤ _ * ‖z‖
  calc
    _ = ‖U (F (B v)) + U (F (A v - B v))‖ := by simp
    _ ≤ ‖U (F (B v))‖ + ‖U (F (A v - B v))‖ := norm_add_le _ _
    _ ≤ (1 + c₁ * dist p q) * ‖z‖ + c₂ * ((C.rad x)⁻¹ * ‖A - B‖ / m) * ‖z‖ := add_le_add hSame hChange
    _ ≤ _ := by
      rw [← add_mul, add_assoc]
      exact mul_le_mul_of_nonneg_right (add_le_add_right hSum 1) (norm_nonneg _)

/-- The chart comparison in both directions controls the difference of log
area factors computed in the two tangent fibers. -/
theorem exists_affineChart_logArea_comparison
    [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] {lam δ : ℝ} {du ds : ℕ}
    {C : LyapunovCharts T.toHomeomorph μ lam δ du ds} (hC : HasCollaredAffineCharts (I := I) C) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ C.reg, ∀ p ∈ ball 0 (C.rad x), ∀ q ∈ ball 0 (C.rad x),
      ∀ (A B : P →L[ℝ] Coord du ds) (m : ℝ), 0 < m →
      (∀ v, m * ‖v‖ ≤ ‖A v‖) → (∀ v, m * ‖v‖ ≤ ‖B v‖) →
      let M₁ := (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) p).comp A
      let M₂ := (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) q).comp B
      |Real.log M₁.toLinearMap.normDet - Real.log M₂.toLinearMap.normDet| ≤
        K * (dist p q + (C.rad x)⁻¹ * ‖A - B‖ / m) := by
  obtain ⟨K, hK, hNorm⟩ := exists_affineChart_relative_norm (P := P) hC
  obtain ⟨S, frame, b, hb, _, _, hChart⟩ := hC
  refine ⟨(Module.finrank ℝ P : ℝ) * K, by positivity, ?_⟩
  intro x hx p hp q hq A B m hm hA hB
  dsimp only
  let M₁ := (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) p).comp A
  let M₂ := (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) q).comp B
  have hInj {z : Coord du ds} (hz : z ∈ ball 0 (C.rad x))
      (D : P →L[ℝ] Coord du ds) (hD : ∀ v, m * ‖v‖ ≤ ‖D v‖) :
      Function.Injective ((mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) z).comp D) := by
    let x' : C.reg := ⟨x, hx⟩
    let i := S.pick x
    let c := S.centre i
    let F := frame x'
    let e := extChartAt I c
    obtain ⟨hEq, _, _, _, hInto⟩ := hChart x'
    have hzSrc : z ∈ (affineChart I c x F).source := hEq ▸ C.ball_subset_source x hx hz
    have hIm := hInto hz
    rw [hEq] at hIm
    have hzK : F z + e x ∈ e '' closedBall c (S.outer i) :=
      ⟨e.symm (F z + e x), hIm, e.right_inv ((mem_affineChart_source I).mp hzSrc)⟩
    rw [hEq, mfderiv_affineChart_eq c x F hzSrc]
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective
      (((plaqueTangentMap I e.symm (F z + e x)).comp F.toContinuousLinearMap).comp D).toLinearMap)
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hLower := (S.inverseChart_tangent_bounds i hzK (F (D v))).1
    change plaqueTangentMap I e.symm (F z + e x) (F (D v)) = 0 at hv
    rw [hv, norm_zero] at hLower
    have hZero : F (D v) = 0 := norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hLower (inv_pos.mpr S.coordinates.bound_pos)) (norm_nonneg _))
    have hDzero : D v = 0 := F.injective (by simpa only [map_zero] using hZero)
    have h := hD v
    rw [hDzero, norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hm) (norm_nonneg _))
  let : MeasurableSpace (TangentSpace I (C.chart x p)) := borel _
  let : BorelSpace (TangentSpace I (C.chart x p)) := ⟨rfl⟩
  let : MeasurableSpace (TangentSpace I (C.chart x q)) := borel _
  let : BorelSpace (TangentSpace I (C.chart x q)) := ⟨rfl⟩
  have hError : 0 ≤ K * (dist p q + (C.rad x)⁻¹ * ‖A - B‖ / m) :=
    mul_nonneg hK (add_nonneg dist_nonneg
      (div_nonneg (mul_nonneg (inv_nonneg.mpr (C.rad_pos x hx).le) (norm_nonneg _)) hm.le))
  have h := abs_log_normDet_sub_le_of_norm_comparison M₁ M₂ (hInj hp A hA)
    (hInj hq B hB) hError (fun v => by
      refine ⟨hNorm x hx p hp q hq A B m hm hB v, ?_⟩
      dsimp only [M₁, M₂, ContinuousLinearMap.comp_apply]
      rw [dist_comm p q, norm_sub_rev A B]
      exact hNorm x hx q hq p hp B A m hm hA v)
  exact h.trans_eq (by rw [mul_assoc])

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
