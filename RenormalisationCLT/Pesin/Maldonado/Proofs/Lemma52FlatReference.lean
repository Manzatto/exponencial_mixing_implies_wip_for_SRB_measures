import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52FakeCSProjection

/-! Use the unstable coordinate measure on the flat section of a good box. -/

open Set Metric MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds}
  {τ ε D γ l r ξ : ℝ}

/-- The flat reference section has the pushforward of the unstable coordinate
volume. This measure is finite, atomless and positive on every nonempty
section cut out by an open good set. -/
theorem exists_lemma52_flat_reference_measure
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hdu : 0 < du)
    (hξ : 0 < ξ) (hr : 0 < r) (j : Fin B.N) (x₀ : M) {Good : Set M} (hGood : IsOpen Good)
    (hRef : (Good ∩ (C.chart (B.z j)) '' (chartCube (B.c j).1 ξ ×ˢ {(B.c j).2})).Nonempty) :
    let f (a : Eu du) := C.chart (B.z j) (a, (B.c j).2)
    let U := chartCube (B.c j).1 ξ
    let R := Good ∩ (C.chart (B.z j)) '' (U ×ˢ {(B.c j).2})
    ∃ κ : Measure M, IsFiniteMeasure κ ∧ NullSingletonClass κ ∧ κ R ≠ 0 ∧
      ∀ S, MeasurableSet S → κ S = volume (U ∩ f ⁻¹' (Good ∩ S)) := by
  classical
  let e := C.chart (B.z j)
  let f (a : Eu du) := e (a, (B.c j).2)
  let U := chartCube (B.c j).1 ξ
  let R := Good ∩ e '' (U ×ˢ {(B.c j).2})
  let W := U ∩ f ⁻¹' Good
  have hSrc (a : Eu du) (ha : a ∈ U) : (a, (B.c j).2) ∈ e.source :=
    C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j ⟨ha, mem_chartCube_self _ hr⟩)
  have hF : ContinuousOn f U := e.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hSrc
  have hW : IsOpen W := hF.isOpen_inter_preimage (isOpen_chartCube _ _) hGood
  have hFR : f '' W = R := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha.2, ⟨(a, (B.c j).2), ⟨ha.1, rfl⟩, rfl⟩⟩
    · rintro ⟨hy, q, hq, hqy⟩
      obtain ⟨hq₁, hq₂⟩ := hq
      have heq : (q.1, (B.c j).2) = q := Prod.ext rfl (mem_singleton_iff.mp hq₂).symm
      have hfy : f q.1 = y := (congrArg e heq).trans hqy
      exact ⟨q.1, ⟨hq₁, by rw [mem_preimage, hfy]; exact hy⟩, hfy⟩
  have hInj : InjOn f W := by
    intro a ha b hb hab
    exact congrArg Prod.fst (e.injOn (hSrc a ha.1) (hSrc b hb.1) hab)
  have hNe : W.Nonempty := image_nonempty.mp (by rw [hFR]; exact hRef)
  let f' := W.piecewise f (fun _ => x₀)
  have hRead (a : Eu du) (ha : a ∈ W) : f' a = f a := piecewise_eq_of_mem _ _ _ ha
  have hf' : Measurable f' :=
    (hF.mono inter_subset_left).measurable_piecewise continuousOn_const hW.measurableSet
  let κ := (volume.restrict W).map f'
  have hW_lt : volume W < ∞ :=
    (measure_mono (inter_subset_left.trans ((chartCube_subset_ball _ hξ).trans ball_subset_closedBall))).trans_lt
      ((isCompact_closedBall _ _).measure_lt_top (μ := volume))
  let : IsFiniteMeasure ((volume : Measure (Eu du)).restrict W) := ⟨by simpa using hW_lt⟩
  have hApply (S : Set M) (hS : MeasurableSet S) : κ S = volume (U ∩ f ⁻¹' (Good ∩ S)) := by
    rw [Measure.map_apply hf' hS, Measure.restrict_apply (hf' hS)]
    congr 1
    ext a
    constructor
    · rintro ⟨ha, haW⟩
      rw [mem_preimage, hRead a haW] at ha
      exact ⟨haW.1, haW.2, ha⟩
    · rintro ⟨ha, haG, haS⟩
      have h : a ∈ W := ⟨ha, haG⟩
      refine ⟨?_, h⟩
      rwa [mem_preimage, hRead a h]
  have hR : MeasurableSet R := by
    rw [← hFR]
    exact hW.measurableSet.image_of_continuousOn_injOn (hF.mono inter_subset_left) hInj
  have hR_mass : κ R ≠ 0 := by
    rw [hApply R hR]
    have heq : U ∩ f ⁻¹' (Good ∩ R) = W := by
      ext a
      refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
      rw [← hFR]
      exact mem_image_of_mem f h
    rw [heq]
    exact (hW.measure_pos (μ := volume) hNe).ne'
  let : Nonempty (Fin du) := ⟨⟨0, hdu⟩⟩
  have hK : NullSingletonClass κ := by
    constructor
    intro y
    rw [hApply {y} (measurableSet_singleton _)]
    let S := U ∩ f ⁻¹' (Good ∩ {y})
    by_cases hS : S.Nonempty
    · obtain ⟨a, ha⟩ := hS
      refine measure_mono_null (show S ⊆ {a} from fun b hb => ?_) (measure_singleton (μ := volume) a)
      exact mem_singleton_iff.mpr (hInj ⟨hb.1, hb.2.1⟩ ⟨ha.1, ha.2.1⟩
        ((mem_singleton_iff.mp hb.2.2).trans (mem_singleton_iff.mp ha.2.2).symm))
    · change volume S = 0
      rw [not_nonempty_iff_eq_empty.mp hS, measure_empty]
  exact ⟨κ, (volume.restrict W).isFiniteMeasure_map f', hK, hR_mass, hApply⟩

end RenormalisationCLT.Pesin.Maldonado
