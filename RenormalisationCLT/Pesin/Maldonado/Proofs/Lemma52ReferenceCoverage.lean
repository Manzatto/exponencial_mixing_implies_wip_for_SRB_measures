import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52FlatReference
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesP8

/-! Transfer discarded reference volume to SRB mass in a good box. -/

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds}
  {τ ε D γ l r ξ : ℝ}

/-- A loss measured on one flat section controls the SRB loss inside the
plaque cover. The estimate is uniform over the number of refined cells. -/
theorem measureReal_saturated_loss_le_of_reference
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hr : 0 < r)
    {A₀ η θ : ℝ} (hA₀ : 0 ≤ A₀) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hθ : 0 ≤ θ)
    (P : PlaqueDisintegration C B ξ r l τ) (hP8 : P8On P γ A₀ η ε (du + ds))
    (j : Fin B.N) (𝓛 : Set (Set M))
    (hLeaves : ∀ L ∈ 𝓛, L ⊆ B.box C ξ r j ∧
      IsMostlyVertical γ 1 (B.c j) ξ r ((C.chart (B.z j)).symm '' L))
    (hDisj : 𝓛.PairwiseDisjoint id)
    (hHol : HolonomyJacBoundOn (B.inChart C j 𝓛) A₀ η (B.c j) ξ r)
    (S : Set M) (hS : MeasurableSet S) (hSBox : S ⊆ B.box C ξ r j)
    (hSat : ∃ 𝓛' ⊆ 𝓛, S = ⋃₀ 𝓛')
    (hAmbient : ApproxMul (1 + η) (μH[((du + ds : ℕ) : ℝ)] S / μH[((du + ds : ℕ) : ℝ)] (B.box C ξ r j))
      (volume ((C.chart (B.z j)).symm '' S) / volume (B.hat ξ r j)))
    (hRef : volume {a | a ∈ chartCube (B.c j).1 ξ ∧
      (a, (B.c j).2) ∈ (C.chart (B.z j)).symm '' S} ≤ ENNReal.ofReal θ * volume (chartCube (B.c j).1 ξ)) :
    μ.real (S ∩ B.plaqueUnion C ξ r l τ j) ≤
      ((1 + ε) ^ 2 * (1 + η) ^ 2 * θ) * μ.real (B.plaqueUnion C ξ r l τ j) := by
  let e := C.chart (B.z j)
  let Q := B.plaqueUnion C ξ r l τ j
  let A := e.symm '' S
  let U := chartCube (B.c j).1 ξ
  let V := chartCube (B.c j).2 r
  let c := (B.c j).2
  have hSrc : B.hat ξ r j ⊆ e.source := (hB.hat_subset j).trans (C.ball_subset_source _ (hB.center_mem j).1)
  have hAM : MeasurableSet A := measurableSet_in_boxChart hSrc hS hSBox
  have hAI : A ⊆ B.hat ξ r j := by
    rintro _ ⟨p, hp, rfl⟩
    exact symm_mem_hat_of_mem_box hB (hSBox hp)
  obtain ⟨𝓢, h𝓢, hSEq⟩ := hSat
  have hCov : S ⊆ ⋃₀ 𝓛 := hSEq ▸ sUnion_mono h𝓢
  have hMem (L : Set M) (hL : L ∈ 𝓛) (x : M) (hx : x ∈ L) (y : M) (hy : y ∈ L) (hxS : x ∈ S) :
      y ∈ S := by
    rw [hSEq] at hxS ⊢
    obtain ⟨L', hL', hxL'⟩ := mem_sUnion.mp hxS
    have he : L' = L := by
      by_contra hne
      exact (Set.disjoint_left.mp (hDisj (h𝓢 hL') hL hne)) hxL' hx
    exact mem_sUnion.mpr ⟨L', hL', he.symm ▸ hy⟩
  obtain ⟨hCov', hSat'⟩ := saturated_in_boxChart hSrc hSBox (fun L hL => (hLeaves L hL).1) hCov hMem
  have hCross (b : Eu ds) (hb : b ∈ V) :
      ∀ L ∈ B.inChart C j 𝓛, ∃ a ∈ U, (a, b) ∈ L := by
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨v, _, hv, hEq⟩ := (hLeaves L hL).2
    change ∃ a ∈ U, (a, b) ∈ e.symm '' L
    rw [hEq]
    exact ⟨v b, hv b hb, hb, rfl⟩
  have hc : c ∈ V := mem_chartCube_self _ hr
  have hHol' (b : Eu ds) (hb : b ∈ V) :
      HolonomyJacClose (B.inChart C j 𝓛) η (B.c j) ξ (fun _ => c) (fun _ => b) :=
    hHol _ _ contDiff_const contDiff_const
      (fun a _ => by simpa only [fderiv_const_apply, norm_zero] using hA₀)
      (fun a _ => by simpa only [fderiv_const_apply, norm_zero] using hA₀)
      (fun _ _ => ⟨hc, hb⟩)
  have hFlat := approxMul_normalized_coordinateVolume_of_holonomy hr hAM hAI hCov' hSat'
    continuous_const (hCross c hc) hCross hHol'
  have hH := hAmbient.trans_factor (by positivity : 0 ≤ 1 + η) (by positivity) hFlat
  have hBound : μH[((du + ds : ℕ) : ℝ)] S / μH[((du + ds : ℕ) : ℝ)] (B.box C ξ r j) ≤
      ENNReal.ofReal ((1 + η) ^ 2 * θ) := by
    refine hH.1.trans ?_
    have hRef' := ENNReal.div_le_of_le_mul hRef
    exact (mul_le_mul_of_nonneg_left hRef' (show 0 ≤ ENNReal.ofReal ((1 + η) * (1 + η)) from bot_le)).trans_eq
      (by rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + η) * (1 + η)), pow_two])
  by_cases hQ : μ Q = 0
  · have hz := measure_mono_null (inter_subset_right : S ∩ Q ⊆ Q) hQ
    change μ.real (S ∩ Q) ≤ _ * μ.real Q
    simp only [measureReal_def, hz, hQ, ENNReal.toReal_zero, mul_zero, le_refl]
  let : MeasurableSpace P.Ξ := P.mΞ
  let J := P.boxIndex ⁻¹' {j}
  have hJ : MeasurableSet J := P.measurable_boxIndex (measurableSet_singleton _)
  have hNe : P.quotient.restrict J ≠ 0 := by
    intro hz
    apply hQ
    rw [← P.quotient_boxIndex_eq hB.disjoint j (hB.measurableSet_box j)]
    simpa using congrArg (fun m => m univ) hz
  let : (ae (P.quotient.restrict J)).NeBot := ae_neBot.mpr hNe
  have hP8' := hP8 j 𝓛 hLeaves hDisj hHol S hSBox hS ⟨𝓢, h𝓢, hSEq⟩
  obtain ⟨w, _, hProd, hVol⟩ := ((ae_restrict_mem hJ).and ((ae_restrict_iff' hJ).mpr hP8')).exists
  have hCmp := hProd.trans_factor (by positivity : 0 ≤ 1 + ε) (by positivity) (show ApproxMul (1 + ε)
    (P.kernel w S) (μH[((du + ds : ℕ) : ℝ)] S / μH[((du + ds : ℕ) : ℝ)] (B.box C ξ r j)) from ⟨hVol.2, hVol.1⟩)
  have hE : μ (S ∩ Q) / μ Q ≤ ENNReal.ofReal ((1 + ε) ^ 2 * (1 + η) ^ 2 * θ) := by
    refine hCmp.1.trans ((mul_le_mul_of_nonneg_left hBound bot_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + ε) * (1 + ε)), pow_two (1 + ε), ← mul_assoc]
  have hPos : 0 < μ.real Q := ENNReal.toReal_pos hQ (measure_ne_top μ Q)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)] at h
  exact (div_le_iff₀ hPos).mp h

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
