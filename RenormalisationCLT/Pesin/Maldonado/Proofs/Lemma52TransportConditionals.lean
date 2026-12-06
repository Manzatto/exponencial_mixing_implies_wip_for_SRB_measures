import RenormalisationCLT.Pesin.Maldonado.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Transfer a uniform conditional comparison through full crossings. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

private theorem measure_inter_preimage_eq_indicator_of_ae_const
    {X Z : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → Z) (z : Z)
    (hf : f =ᵐ[μ] fun _ => z) (A : Set X) (s : Set Z) :
    μ (A ∩ f ⁻¹' s) = s.indicator (fun _ => μ A) z := by
  by_cases hz : z ∈ s
  · rw [indicator_of_mem hz]
    apply measure_congr
    filter_upwards [hf] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, by change f x ∈ s; rwa [hx]⟩⟩
  · rw [indicator_of_notMem hz, ← measure_empty (μ := μ)]
    apply measure_congr
    filter_upwards [hf] with x hx
    exact ⟨fun h => (hz (hx ▸ h.2)).elim, fun h => False.elim h⟩

/-- After pulling back the target disintegration, a complete target plaque
has a single source label. A uniform ratio between the two target
conditional masses then transfers to almost every source conditional. -/
theorem ae_approxMul_of_full_crossing_disintegrations
    {X Z W : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure Z) [SigmaFinite ν] (ω : Measure W)
    (P : Kernel Z X) (Q : Kernel W X) {idx : X → Z} (hidx : Measurable idx)
    (tag : W → Z) {S V A : Set X} (hV : MeasurableSet V) (hA : MeasurableSet A)
    (hVS : V ⊆ S) (hAV : A ⊆ V)
    (hP : ∀ E, MeasurableSet E → μ (E ∩ S) = ∫⁻ z, P z E ∂ν)
    (hQ : ∀ E, MeasurableSet E → μ (E ∩ V) = ∫⁻ w, Q w E ∂ω)
    (hPidx : ∀ z, idx =ᵐ[P z] (fun _ => z))
    (hQidx : ∀ w, idx =ᵐ[Q w] (fun _ => tag w))
    {a : ℝ} {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hRatio : ∀ᵐ w ∂ω, ApproxMul a (Q w A) (b * Q w V)) :
    ∀ᵐ z ∂ν, ApproxMul a (P z A) (b * P z V) := by
  let c := ENNReal.ofReal a
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hEval (E : Set X) (hE : MeasurableSet E) (hEV : E ⊆ V)
      (s : Set Z) (hs : MeasurableSet s) :
      (∫⁻ z in s, P z E ∂ν) = ∫⁻ w, s.indicator (fun _ => Q w E) (tag w) ∂ω := by
    calc
      _ = ∫⁻ z, s.indicator (fun z => P z E) z ∂ν := (lintegral_indicator hs _).symm
      _ = ∫⁻ z, P z (E ∩ idx ⁻¹' s) ∂ν := by
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ s
        · rw [indicator_of_mem hz]
          simpa only [indicator_of_mem hz] using
            (measure_inter_preimage_eq_indicator_of_ae_const (P z) idx z (hPidx z) E s).symm
        · rw [indicator_of_notMem hz]
          simpa only [indicator_of_notMem hz] using
            (measure_inter_preimage_eq_indicator_of_ae_const (P z) idx z (hPidx z) E s).symm
      _ = μ (E ∩ idx ⁻¹' s) := by
        rw [← hP _ (hE.inter (hidx hs)), inter_eq_left.mpr (inter_subset_left.trans (hEV.trans hVS))]
      _ = ∫⁻ w, Q w (E ∩ idx ⁻¹' s) ∂ω := by
        rw [← hQ _ (hE.inter (hidx hs)), inter_eq_left.mpr (inter_subset_left.trans hEV)]
      _ = _ := lintegral_congr (fun w =>
        measure_inter_preimage_eq_indicator_of_ae_const (Q w) idx (tag w) (hQidx w) E s)
  have hOne : (fun z => P z A) ≤ᵐ[ν] fun z => c * (b * P z V) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (P.measurable_coe hA)
    intro s hs _
    rw [lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hb, hEval A hA hAV s hs,
      hEval V hV Subset.rfl s hs, ← lintegral_const_mul' _ _ hb, ← lintegral_const_mul' _ _ hc]
    apply lintegral_mono_ae
    filter_upwards [hRatio] with w hw
    by_cases h : tag w ∈ s
    · simpa only [indicator_of_mem h] using hw.1
    · simp only [indicator_of_notMem h, mul_zero, le_refl]
  have hTwo : (fun z => b * P z V) ≤ᵐ[ν] fun z => c * P z A := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_const.mul (P.measurable_coe hV))
    intro s hs _
    change (∫⁻ z in s, b * P z V ∂ν) ≤ ∫⁻ z in s, c * P z A ∂ν
    rw [lintegral_const_mul' _ _ hb, lintegral_const_mul' _ _ hc, hEval A hA hAV s hs,
      hEval V hV Subset.rfl s hs, ← lintegral_const_mul' _ _ hb, ← lintegral_const_mul' _ _ hc]
    apply lintegral_mono_ae
    filter_upwards [hRatio] with w hw
    by_cases h : tag w ∈ s
    · simpa only [indicator_of_mem h] using hw.2
    · simp only [indicator_of_notMem h, mul_zero, le_refl]
  exact hOne.and hTwo

/-- Pulling a disintegration back by an invariant homeomorphism gives the
disintegration on the preimage of its carrier. -/
theorem disintegration_pullback_iterate
    {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace W]
    {T : X ≃ₜ X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    (ω : Measure W) (Q : Kernel W X) {V : Set X} (hV : MeasurableSet V)
    (hDisint : ∀ A, MeasurableSet A → μ (A ∩ V) = ∫⁻ w, Q w A ∂ω)
    (n : ℕ) (A : Set X) (hA : MeasurableSet A) :
    μ (A ∩ (⇑T)^[n] ⁻¹' V) = ∫⁻ w, (Q.map ((⇑T.symm)^[n])) w A ∂ω := by
  have hMeas : Measurable (⇑T.symm)^[n] := T.symm.continuous.measurable.iterate n
  have hInv := (show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n
  have hSet : (⇑T)^[n] ⁻¹' (((⇑T.symm)^[n] ⁻¹' A) ∩ V) = A ∩ (⇑T)^[n] ⁻¹' V := by
    ext x
    simp only [mem_preimage, mem_inter_iff, hInv x]
  calc
    _ = μ ((⇑T.symm)^[n] ⁻¹' A ∩ V) := by
      rw [← hSet, (hT.iterate n).measure_preimage ((hMeas hA).inter hV).nullMeasurableSet]
    _ = _ := by
      rw [hDisint _ (hMeas hA)]
      exact lintegral_congr (fun w => (Kernel.map_apply' Q hMeas w hA).symm)

theorem eval_pullback_kernel_iterate
    {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace W]
    (T : X ≃ₜ X) (Q : Kernel W X) (n : ℕ) (w : W) {A : Set X} (hA : MeasurableSet A) :
    (Q.map ((⇑T.symm)^[n])) w ((⇑T)^[n] ⁻¹' A) = Q w A := by
  have hInv := (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate n
  rw [Kernel.map_apply' Q (T.symm.continuous.measurable.iterate n) w (T.continuous.measurable.iterate n hA)]
  congr 1
  ext y
  simp only [mem_preimage, hInv y]

/-- A comparison on terminal plaques transfers to the source conditions
after one pullback. Each retained terminal plaque has a unique source label. -/
theorem ae_approxMul_on_pulled_selected_crossings
    {X Z W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Z] [MeasurableSpace W]
    {T : X ≃ₜ X} (μ : Measure X) (hT : MeasurePreserving T μ μ) (n : ℕ)
    (ν : Measure Z) [SigmaFinite ν] (ω : Measure W)
    (P : Kernel Z X) (Q : Kernel W X) {idx : X → Z} (hidx : Measurable idx)
    (tag : W → Z) (plaques : W → Set X) {S V A : Set X} (hV : MeasurableSet V) (hA : MeasurableSet A)
    (hVS : (⇑T)^[n] ⁻¹' V ⊆ S) (hAV : A ⊆ V)
    (hP : ∀ E, MeasurableSet E → μ (E ∩ S) = ∫⁻ z, P z E ∂ν)
    (hQ : ∀ E, MeasurableSet E → μ (E ∩ V) = ∫⁻ w, Q w E ∂ω)
    (hPidx : ∀ z, idx =ᵐ[P z] (fun _ => z))
    (hPlaques : ∀ w, MeasurableSet (plaques w))
    (hSupport : ∀ w, ∀ᵐ y ∂Q w, y ∈ plaques w)
    (hTag : ∀ w, ∀ y ∈ plaques w, idx (((⇑T.symm)^[n]) y) = tag w)
    {a : ℝ} {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hRatio : ∀ᵐ w ∂ω, ApproxMul a (Q w A) (b * Q w V)) :
    ∀ᵐ z ∂ν, ApproxMul a (P z ((⇑T)^[n] ⁻¹' A)) (b * P z ((⇑T)^[n] ⁻¹' V)) := by
  let Q' := Q.map ((⇑T.symm)^[n])
  have hIdx' (w : W) : idx =ᵐ[Q' w] (fun _ => tag w) := by
    have hMeas : Measurable (⇑T)^[n] := T.continuous.measurable.iterate n
    have hMeas' : Measurable (⇑T.symm)^[n] := T.symm.continuous.measurable.iterate n
    have hInv := (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate n
    rw [show Q' w = (Q w).map ((⇑T.symm)^[n]) from Kernel.map_apply _ hMeas' w]
    have hSupp : ∀ᵐ x ∂((Q w).map ((⇑T.symm)^[n])), (⇑T)^[n] x ∈ plaques w := by
      apply (ae_map_iff hMeas'.aemeasurable (hMeas (hPlaques w))).2
      exact (hSupport w).mono fun y hy => by rwa [hInv]
    filter_upwards [hSupp] with x hx
    have h := hTag w _ hx
    rwa [(show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n x] at h
  exact ae_approxMul_of_full_crossing_disintegrations μ ν ω P Q' hidx tag
    ((hT.measurable.iterate n) hV) ((hT.measurable.iterate n) hA) hVS (preimage_mono hAV)
    hP (disintegration_pullback_iterate hT ω Q hV hQ n) hPidx hIdx' hb
    (hRatio.mono fun w hw => by
      simpa only [Q', eval_pullback_kernel_iterate T Q n w hA, eval_pullback_kernel_iterate T Q n w hV] using hw)

end RenormalisationCLT.Pesin.Maldonado
