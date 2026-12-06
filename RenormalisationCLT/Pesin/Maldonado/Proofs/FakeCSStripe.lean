import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSVertical
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesDisintegration
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesP8
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The unstable boundary strip has arbitrarily small relative SRB mass. -/

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

private theorem volume_boxSet_shrink {du ds : ℕ} (c : Coord du ds) {ξ r σ : ℝ}
    (hσ : σ ≤ 1) :
    volume (boxSet c ((1 - σ) * ξ) r) =
      ENNReal.ofReal ((1 - σ) ^ du) * volume (boxSet c ξ r) := by
  change volume (euclideanRectangle c (((1 - σ) * ξ) / Real.sqrt (Fintype.card (Fin du) + 1))
    (r / Real.sqrt (Fintype.card (Fin ds) + 1))) =
      _ * volume (euclideanRectangle c (ξ / Real.sqrt (Fintype.card (Fin du) + 1))
        (r / Real.sqrt (Fintype.card (Fin ds) + 1)))
  have h := sub_nonneg.mpr hσ
  simp only [volume_euclideanRectangle, Fintype.card_fin]
  rw [show 2 * (((1 - σ) * ξ) / Real.sqrt (du + 1)) =
    (1 - σ) * (2 * (ξ / Real.sqrt (du + 1))) by ring,
    ENNReal.ofReal_mul h, mul_pow, ENNReal.ofReal_pow h, mul_assoc]

private theorem hausdorff_boxSet_stripe {du ds : ℕ} (c : Coord du ds) {ξ r σ : ℝ} (hξ : 0 < ξ) (hr : 0 < r)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    μH[((du + ds : ℕ) : ℝ)] (boxSet c ξ r \ boxSet c ((1 - σ) * ξ) r) =
      ENNReal.ofReal (1 - (1 - σ) ^ du) * μH[((du + ds : ℕ) : ℝ)] (boxSet c ξ r) := by
  let m : Measure (Coord du ds) := μH[((du + ds : ℕ) : ℝ)]
  let ν := (volume : Measure (Eu du)).prod (volume : Measure (Eu ds))
  have hDim : Module.finrank ℝ (Coord du ds) = du + ds := by simp [Coord, Eu, Module.finrank_prod]
  let : m.IsAddHaarMeasure := by unfold m; rw [← hDim]; infer_instance
  let A := boxSet c ξ r
  let A₀ := boxSet c ((1 - σ) * ξ) r
  have hOpen : IsOpen A := (isOpen_chartCube _ _).prod (isOpen_chartCube _ _)
  have hOpen₀ : IsOpen A₀ := (isOpen_chartCube _ _).prod (isOpen_chartCube _ _)
  have hSub : A₀ ⊆ A :=
    prod_mono_left (chartCube_mono _ (mul_le_of_le_one_left hξ.le (by linarith only [hσ])))
  have hFin : m A ≠ ∞ := by
    have hC : IsCompact (closedBall c.1 ξ ×ˢ closedBall c.2 r) := by
      exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hA : A ⊆ closedBall c.1 ξ ×ˢ closedBall c.2 r :=
      prod_mono ((chartCube_subset_ball _ hξ).trans ball_subset_closedBall)
        ((chartCube_subset_ball _ hr).trans ball_subset_closedBall)
    exact ne_of_lt ((measure_mono hA).trans_lt hC.measure_lt_top)
  have hInner : m A₀ = ENNReal.ofReal ((1 - σ) ^ du) * m A := by
    rw [measure_isAddHaarMeasure_eq_smul_of_isOpen m ν hOpen₀,
      measure_isAddHaarMeasure_eq_smul_of_isOpen m ν hOpen]
    change (_ : ℝ≥0∞) * volume A₀ = ENNReal.ofReal ((1 - σ) ^ du) * ((_ : ℝ≥0∞) * volume A)
    rw [volume_boxSet_shrink c hσ₁, mul_left_comm]
  have hb : 0 ≤ (1 - σ) ^ du := pow_nonneg (sub_nonneg.mpr hσ₁) _
  change m (A \ A₀) = _
  rw [measure_sdiff hSub hOpen₀.measurableSet.nullMeasurableSet (measure_ne_top_of_subset hSub hFin), hInner,
    ENNReal.ofReal_sub _ hb, ENNReal.ofReal_one, ENNReal.sub_mul (fun _ _ => hFin), one_mul]

namespace BoxFamily

universe u

variable {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {C : LyapunovCharts T μ lam δ du ds}
  {τ ε D γ l r ξ : ℝ} {B : BoxFamily M du ds}

/-- The relative Hausdorff measure of the unstable strip is controlled uniformly
over the box centres by the two chart Lipschitz bounds. -/
theorem hausdorff_relative_stripe_le (hB : IsGoodBoxFamily C τ ε D γ l r ξ B)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hr : 0 < r) {σ : ℝ} (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (j : Fin B.N) :
    μH[((du + ds : ℕ) : ℝ)] (B.box C ξ r j \ B.horizontalCoreBox C ξ r σ j) /
        μH[((du + ds : ℕ) : ℝ)] (B.box C ξ r j) ≤
      ENNReal.ofReal ((τ⁻¹) ^ (2 * (du + ds)) * (1 - (1 - σ) ^ du)) := by
  let e := C.chart (B.z j)
  let A := B.hat ξ r j
  let A₀ := B.hat ((1 - σ) * ξ) r j
  let K : ℝ≥0 := (τ⁻¹).toNNReal
  let m (S : Set M) := μH[((du + ds : ℕ) : ℝ)] S
  let m' (S : Set (Coord du ds)) := μH[((du + ds : ℕ) : ℝ)] S
  have hK : (K : ℝ) = τ⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hτ.le)
  have hK' : (K : ℝ≥0∞) = ENNReal.ofReal τ⁻¹ := rfl
  have hSub : A₀ ⊆ A :=
    prod_mono_left (chartCube_mono _ (mul_le_of_le_one_left hξ.le (by linarith only [hσ])))
  have hSrc : A ⊆ e.source := (hB.hat_subset j).trans (C.ball_subset_source _ (hB.center_mem j).1)
  have hRad : (C.rad (B.z j))⁻¹ ≤ (K : ℝ) := by rw [hK]; exact inv_anti₀ hτ (hB.center_mem j).2
  have hLipschitz : LipschitzOnWith K e A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    exact (C.dist_chart_le _ (hB.center_mem j).1 _ (hB.hat_subset j hp) _ (hB.hat_subset j hq)).trans
      (mul_le_mul_of_nonneg_right hRad dist_nonneg)
  have hLipschitz' : LipschitzOnWith K e.symm (e '' A) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [e.left_inv (hSrc hp), e.left_inv (hSrc hq)]
    exact (C.dist_le_chart _ (hB.center_mem j).1 _ (hB.hat_subset j hp) _ (hB.hat_subset j hq)).trans
      (mul_le_mul_of_nonneg_right hRad dist_nonneg)
  have hDiff : e '' A \ e '' A₀ = e '' (A \ A₀) := by
    ext p
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      exact ⟨q, ⟨hq, fun hq₀ => h (mem_image_of_mem _ hq₀)⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq₀⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hq, ?_⟩
      rintro ⟨p, hp, hEq⟩
      exact hq₀ ((e.injOn (hSrc (hSub hp)) (hSrc hq) hEq) ▸ hp)
  have hInv : e.symm '' (e '' A) = A := by
    rw [image_image]
    change (⇑e.symm ∘ ⇑e) '' A = A
    have h : EqOn (e.symm ∘ e) id A := fun _ hp => e.left_inv (hSrc hp)
    rw [h.image_eq, image_id]
  have hFirst := (hLipschitz.mono (sdiff_subset : A \ A₀ ⊆ A)).hausdorffMeasure_image_le
    (Nat.cast_nonneg (du + ds) : (0 : ℝ) ≤ (↑(du + ds : ℕ) : ℝ))
  have hSecond := hLipschitz'.hausdorffMeasure_image_le
    (Nat.cast_nonneg (du + ds) : (0 : ℝ) ≤ (↑(du + ds : ℕ) : ℝ))
  rw [← hDiff, ENNReal.rpow_natCast] at hFirst
  rw [hInv, ENNReal.rpow_natCast] at hSecond
  have hCoef : 0 ≤ 1 - (1 - σ) ^ du :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hσ₁) (by linarith only [hσ]))
  change m (e '' A \ e '' A₀) / m (e '' A) ≤ _
  apply ENNReal.div_le_of_le_mul
  calc
    _ ≤ (K : ℝ≥0∞) ^ (du + ds) * m' (A \ A₀) := hFirst
    _ = (K : ℝ≥0∞) ^ (du + ds) * (ENNReal.ofReal (1 - (1 - σ) ^ du) * m' A) := by
      congr 1
      exact hausdorff_boxSet_stripe (B.c j) hξ hr hσ hσ₁
    _ ≤ (K : ℝ≥0∞) ^ (du + ds) * (ENNReal.ofReal (1 - (1 - σ) ^ du) *
        ((K : ℝ≥0∞) ^ (du + ds) * m (e '' A))) := by gcongr
    _ = _ := by
      rw [hK', ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hτ.le) _),
        ENNReal.ofReal_pow (inv_nonneg.mpr hτ.le), pow_mul, pow_two, mul_pow]
      ac_rfl

/-- (4.6) follows from (P8) on the ordinary vertical foliation, uniformly in
the box widths and centre. -/
theorem exists_uniform_stripe_mass_le [IsFiniteMeasure μ] (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 ≤ ε)
    {t : ℝ} (ht : 0 < t) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∀ {D γ l r ξ : ℝ} {B : BoxFamily M du ds},
      IsGoodBoxFamily C τ ε D γ l r ξ B → 0 < ξ → 0 < r →
      ∀ (A η : ℝ), 0 ≤ η → ∀ P : PlaqueDisintegration C B ξ r l τ, P8On P γ A η ε (du + ds) →
      ∀ j, μ.real (B.plaqueUnion C ξ r l τ j \ B.horizontalCoreBox C ξ r σ j) ≤
        t * μ.real (B.plaqueUnion C ξ r l τ j) := by
  let f (σ : ℝ) := (1 + ε) ^ 2 * ((τ⁻¹) ^ (2 * (du + ds)) * (1 - (1 - σ) ^ du))
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 < t := by simpa [f] using ht
  obtain ⟨s, hs, hSmall⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.eventually_lt continuousAt_const hf₀)
  let σ := min (s / 2) (1 / 2)
  have hσ : 0 < σ := lt_min (by positivity) (by norm_num)
  have hσ₁ : σ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hσs : σ < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  refine ⟨σ, ⟨hσ, hσ₁⟩, ?_⟩
  intro D γ l r ξ B hB hξ hr A η hη P hP8 j
  let : MeasurableSpace P.Ξ := P.mΞ
  let S := B.box C ξ r j \ B.horizontalCoreBox C ξ r σ j
  let X := P.boxIndex ⁻¹' {j}
  let v := (τ⁻¹) ^ (2 * (du + ds)) * (1 - (1 - σ) ^ du)
  have hv : 0 ≤ v := mul_nonneg (by positivity)
    (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hσ₁.le) (by linarith only [hσ])))
  have hJS : MeasurableSet X := P.measurable_boxIndex (measurableSet_singleton _)
  have hS : MeasurableSet S := (hB.measurableSet_box j).diff
    ((isOpen_horizontalCoreBox hB hξ.le hσ.le j).measurableSet)
  by_cases hp : μ (B.plaqueUnion C ξ r l τ j) = 0
  · have hzero := measure_mono_null (sdiff_subset : B.plaqueUnion C ξ r l τ j \
      B.horizontalCoreBox C ξ r σ j ⊆ B.plaqueUnion C ξ r l τ j) hp
    simp [measureReal_def, hzero, hp]
  have hPos : P.quotient.restrict X ≠ 0 := by
    intro h
    apply hp
    rw [← P.quotient_boxIndex_eq hB.disjoint j (hB.measurableSet_box j)]
    simpa using congrArg (fun ν => ν univ) h
  let : (ae (P.quotient.restrict X)).NeBot := ae_neBot.mpr hPos
  have hAE := hP8 j _ (ordinaryVerticals_admissible hB hε A j).1 (ordinaryVerticals_pairwiseDisjoint j)
    (ordinaryVerticals_holonomyJacBoundOn hB hη A j) S sdiff_subset hS
    (stripe_is_saturated_by_ordinaryVerticals hB hξ.le hσ.le j)
  obtain ⟨w, _, hProd, hVol⟩ := ((ae_restrict_mem hJS).and ((ae_restrict_iff' hJS).mpr hAE)).exists
  have hLoss := measureReal_stripe_le_of_approxMul j σ hε (P.kernel w) hv hProd hVol
    (hausdorff_relative_stripe_le hB hτ hξ hr hσ.le hσ₁.le j)
  have hcoef : f σ < t := hSmall (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ]; exact hσs)
  exact hLoss.trans (mul_le_mul_of_nonneg_right hcoef.le ENNReal.toReal_nonneg)

end BoxFamily

end RenormalisationCLT.Pesin.Maldonado
