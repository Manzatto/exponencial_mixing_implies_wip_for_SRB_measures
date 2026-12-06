import RenormalisationCLT.Pesin.Defs.HigherRegularity
import RenormalisationCLT.Pesin.Charts.AtlasHigherDerivatives
import RenormalisationCLT.Pesin.Regularity.HigherHolder

/-! The Hölder bound on the last derivative is independent of the
choice of compatible smooth charts. -/

open Bundle Set Filter Function Metric Manifold
open scoped Bundle ContDiff Manifold Topology

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The manifold Hölder condition implies the local two-point estimate
in any fixed pair of charts on the natural domain of its representative. -/
theorem contDiffLocHolderAt_chartRep {T : M → M} {k : ℕ} {α : ℝ}
    (hT : Pesin.IsContMDiffHolder I I k α T) (hα : α ∈ Ioc (0 : ℝ) 1)
    {c c' : M} {a : E} (ha : a ∈ chartDom I T c c') :
    ContDiffLocHolderAt k α (chartRep I T c c') a := by
  let y := (extChartAt I c).symm a
  let τ₁ := trans I c y
  let τ₂ := trans I (T y) c'
  let w := writtenInExtChartAt I I y T
  have hy : y ∈ (extChartAt I c).source := (extChartAt I c).map_target ha.1
  have hTy : T y ∈ (extChartAt I c').source := ha.2
  have hay : extChartAt I c y = a := (extChartAt I c).right_inv ha.1
  have hτ₁a : τ₁ a = extChartAt I y y := rfl
  have hwτ : w (τ₁ a) = extChartAt I (T y) (T y) := by
    rw [hτ₁a]
    simp only [w, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hSrc₁ : a ∈ ((extChartAt I c).symm ≫ extChartAt I y).source := by
    rw [← hay]
    exact mem_trans_source hy
  have hSrc₂ : w (τ₁ a) ∈ ((extChartAt I (T y)).symm ≫ extChartAt I c').source := by
    rw [hwτ]
    exact mem_trans_source' hTy
  have h₁ : ContDiffAt ℝ (k + 1 : ℕ) τ₁ a := contDiffAt_trans hSrc₁
  have h₂ : ContDiffAt ℝ (k + 1 : ℕ) τ₂ (w (τ₁ a)) := contDiffAt_trans hSrc₂
  have hw : ContDiffLocHolderAt k α w (τ₁ a) := by
    rw [hτ₁a]
    have hDom : extChartAt I y y ∈ chartDom I T y (T y) := by
      refine ⟨(extChartAt I y).map_source (mem_extChartAt_source y), ?_⟩
      simp only [mem_preimage, extChartAt_to_inv]
      exact mem_extChartAt_source (T y)
    have hwDiff : ContDiffOn ℝ k w (chartDom I T y (T y)) := (contMDiff_iff.mp hT.1).2 y (T y)
    obtain ⟨C, U, hU, hHolder⟩ := hT.2 hα.1 y
    refine ⟨hwDiff.contDiffAt ((isOpen_chartDom hT.1.continuous y (T y)).mem_nhds hDom),
      max C 0, le_max_right _ _, U, ?_, ?_⟩
    · simpa only [I.range_eq_univ, nhdsWithin_univ] using hU
    · simp only [I.range_eq_univ, iteratedFDerivWithin_univ] at hHolder
      exact fun p hp q hq => (hHolder p hp q hq).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hα' : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have hOne : (1 : ℕ∞ω) ≤ (↑(k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos k
  have hL := hw.comp hα' (ContDiffLocHolderAt.from_contDiffAt_succ hα.2 h₁) (Or.inr (h₁.of_le hOne))
  exact (ContDiffLocHolderAt.comp (f := w ∘ τ₁) (g := τ₂) hα'
    (ContDiffLocHolderAt.from_contDiffAt_succ hα.2 h₂) hL
    (Or.inl (h₂.of_le hOne))).congr_of_eventuallyEq
    (hay ▸ chartRep_eventuallyEq hT.1.continuous hy hTy)

set_option maxHeartbeats 2000000 in
/-- The Hölder constant in adapted coordinates takes one inverse output
frame, `m` input frames for the derivative, and an additional factor for
the Hölder power of the input distance. -/
theorem norm_iteratedFDeriv_affineRep_sub_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : M → M} {c c' x : M} {Lx Ly : V ≃L[ℝ] E} {p q : V} {m : ℕ} {α B : ℝ}
    (hm : m ≠ 0) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hp : ContDiffAt ℝ m (chartRep I T c c') (Lx p + extChartAt I c x))
    (hq : ContDiffAt ℝ m (chartRep I T c c') (Lx q + extChartAt I c x))
    (hBound : ‖iteratedFDeriv ℝ m (chartRep I T c c') (Lx p + extChartAt I c x) -
        iteratedFDeriv ℝ m (chartRep I T c c') (Lx q + extChartAt I c x)‖ ≤
      B * ‖(Lx p + extChartAt I c x) - (Lx q + extChartAt I c x)‖ ^ α) :
    ‖iteratedFDeriv ℝ m (affineRep (I := I) T c c' x Lx Ly) p -
      iteratedFDeriv ℝ m (affineRep (I := I) T c c' x Lx Ly) q‖ ≤
        (‖(Ly.symm : E →L[ℝ] V)‖ * ‖(Lx : V →L[ℝ] E)‖ ^ m * B *
          ‖(Lx : V →L[ℝ] E)‖ ^ α) * ‖p - q‖ ^ α := by
  let P := iteratedFDeriv ℝ m (chartRep I T c c') (Lx p + extChartAt I c x)
  let Q := iteratedFDeriv ℝ m (chartRep I T c c') (Lx q + extChartAt I c x)
  let A := Ly.symm.toContinuousLinearMap
  let L := Lx.toContinuousLinearMap
  let C (D : E [×m]→L[ℝ] E) := A.compContinuousMultilinearMap (D.compContinuousLinearMap fun _ => L)
  have hC : C P - C Q = C (P - Q) := by
    ext v
    simp [C, map_sub]
  have hInput : ‖(Lx p + extChartAt I c x) - (Lx q + extChartAt I c x)‖ ≤ ‖L‖ * ‖p - q‖ := by
    rw [add_sub_add_right_eq_sub, ← Lx.map_sub]
    exact L.le_opNorm _
  have hNorm : ‖P - Q‖ ≤ B * (‖L‖ * ‖p - q‖) ^ α :=
    hBound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hInput hα) hB)
  have hCompNorm :
      ‖(P - Q).compContinuousLinearMap (fun _ => L)‖ ≤ ‖P - Q‖ * ‖L‖ ^ m := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le (P - Q) (fun _ => L)
  rw [iteratedFDeriv_affineRep_formula hm hp, iteratedFDeriv_affineRep_formula hm hq]
  change ‖C P - C Q‖ ≤ (‖A‖ * ‖L‖ ^ m * B * ‖L‖ ^ α) * ‖p - q‖ ^ α
  rw [hC]
  calc
    _ ≤ ‖A‖ * ‖(P - Q).compContinuousLinearMap (fun _ => L)‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le A _
    _ ≤ ‖A‖ * (‖P - Q‖ * ‖L‖ ^ m) := mul_le_mul_of_nonneg_left hCompNorm (norm_nonneg _)
    _ ≤ ‖A‖ * ((B * (‖L‖ * ‖p - q‖) ^ α) * ‖L‖ ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNorm (pow_nonneg (norm_nonneg _) _))
        (norm_nonneg _)
    _ = _ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring

end RenormalisationCLT.PesinUnstable.Charts

namespace RenormalisationCLT.Pesin.CollaredTangentAtlas

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  {μ : MeasureTheory.Measure M} (A : CollaredTangentAtlas I μ)

/-- The last derivative of the ordinary representative satisfies a
uniform Hölder bound on the compact part of a collared chart pair. -/
theorem exists_holderOn_iteratedFDeriv_chartRep {T : M → M} {k : ℕ} {α : ℝ}
    (hT : IsContMDiffHolder I I k α T) (hα : α ∈ Ioc (0 : ℝ) 1) (i j : Fin A.N) :
    let S := closedBall (A.centre i) (A.outer i) ∩ T ⁻¹' closedBall (A.centre j) (A.outer j)
    let φ := extChartAt I (A.centre i)
    ∃ B ≥ (0 : ℝ), HolderOn (iteratedFDeriv ℝ k (chartRep I T (A.centre i) (A.centre j)))
      (φ '' S) B α := by
  let c := A.centre i
  let c' := A.centre j
  let S := closedBall c (A.outer i) ∩ T ⁻¹' closedBall c' (A.outer j)
  let φ := extChartAt I c
  have hS : IsCompact S :=
    (isClosed_closedBall.inter (isClosed_closedBall.preimage hT.1.continuous)).isCompact
  have hSrc : S ⊆ φ.source := fun _ hx => A.closedBall_subset_source i hx.1
  have hK : IsCompact (φ '' S) :=
    hS.image_of_continuousOn ((continuousOn_extChartAt _).mono hSrc)
  have hDom : φ '' S ⊆ chartDom I T c c' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨φ.map_source (hSrc hx), ?_⟩
    change T (φ.symm (φ x)) ∈ (extChartAt I c').source
    rw [φ.left_inv (hSrc hx)]
    exact A.closedBall_subset_source j hx.2
  obtain ⟨B, _, hB⟩ := A.exists_iteratedFDeriv_chartRep_bound hT.1
  refine exists_holderOn_of_isCompact hα.1 hK (fun p hp => ?_) (B := B) ?_
  · exact (contDiffLocHolderAt_chartRep hT hα (hDom hp)).holder
  · rintro _ ⟨x, hx, rfl⟩
    exact hB i j k le_rfl x hx.1 hx.2

end RenormalisationCLT.Pesin.CollaredTangentAtlas
