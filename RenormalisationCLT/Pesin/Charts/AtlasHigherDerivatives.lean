import RenormalisationCLT.Pesin.Charts.AtlasBounds
import RenormalisationCLT.Pesin.Unstable.AffineRepresentatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Uniform higher derivatives in the finite collar atlas and their
transformation in adapted affine coordinates. -/

open Bundle Set Filter Function Metric Manifold
open scoped Bundle ContDiff Manifold Topology

namespace RenormalisationCLT.Pesin.CollaredTangentAtlas

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  {μ : MeasureTheory.Measure M} (A : CollaredTangentAtlas I μ)

/-- All derivatives of a prescribed finite order are uniformly bounded
in the finite atlas where both points belong to the corresponding collars. -/
theorem exists_iteratedFDeriv_chartRep_bound {T : M → M} {k : ℕ}
    (hT : ContMDiff I I k T) :
    ∃ B ≥ (0 : ℝ), ∀ i j : Fin A.N, ∀ m ≤ k, ∀ x : M,
      x ∈ closedBall (A.centre i) (A.outer i) →
      T x ∈ closedBall (A.centre j) (A.outer j) →
      ‖iteratedFDeriv ℝ m (chartRep I T (A.centre i) (A.centre j))
        (extChartAt I (A.centre i) x)‖ ≤ B := by
  classical
  let P := Fin A.N × Fin A.N × Fin (k + 1)
  have hFixed (p : P) :
      ∃ B ≥ (0 : ℝ), ∀ x : M,
        x ∈ closedBall (A.centre p.1) (A.outer p.1) →
        T x ∈ closedBall (A.centre p.2.1) (A.outer p.2.1) →
        ‖iteratedFDeriv ℝ (p.2.2 : ℕ) (chartRep I T (A.centre p.1) (A.centre p.2.1))
          (extChartAt I (A.centre p.1) x)‖ ≤ B := by
    let c := A.centre p.1
    let c' := A.centre p.2.1
    let S := closedBall c (A.outer p.1) ∩ T ⁻¹' closedBall c' (A.outer p.2.1)
    let φ := extChartAt I c
    let g := chartRep I T c c'
    let m := (p.2.2 : ℕ)
    have hS : IsCompact S :=
      (isClosed_closedBall.inter (isClosed_closedBall.preimage hT.continuous)).isCompact
    have hSrc : S ⊆ φ.source := fun _ hz => A.closedBall_subset_source p.1 hz.1
    have hK : IsCompact (φ '' S) :=
      hS.image_of_continuousOn ((continuousOn_extChartAt _).mono hSrc)
    have hDom : φ '' S ⊆ chartDom I T c c' := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨φ.map_source (hSrc hx), ?_⟩
      change T (φ.symm (φ x)) ∈ (extChartAt I c').source
      rw [φ.left_inv (hSrc hx)]
      exact A.closedBall_subset_source p.2.1 hx.2
    have hg : ContDiffOn ℝ k g (chartDom I T c c') := (contMDiff_iff.mp hT).2 c c'
    have hm : (m : ℕ∞ω) ≤ k := by exact_mod_cast Nat.le_of_lt_succ p.2.2.isLt
    have hCont : ContinuousOn (fun u => ‖iteratedFDeriv ℝ m g u‖) (φ '' S) := by
      intro u hu
      have hAt : ContDiffAt ℝ k g u := hg.contDiffAt ((isOpen_chartDom hT.continuous c c').mem_nhds (hDom hu))
      exact ((hAt.continuousAt_iteratedFDeriv hm).norm).continuousWithinAt
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hCont).bddAbove
    refine ⟨max B 0, le_max_right _ _, fun x hx hy => ?_⟩
    exact (hB (mem_image_of_mem _ (mem_image_of_mem φ ⟨hx, hy⟩))).trans
      (le_max_left _ _)
  choose b hb hB using hFixed
  refine ⟨∑ p : P, b p, Finset.sum_nonneg fun p _ => hb p, fun i j m hm x hx hy => ?_⟩
  let p : P := (i, j, ⟨m, Nat.lt_succ_of_le hm⟩)
  exact (hB p x hx hy).trans (Finset.single_le_sum (fun q _ => hb q) (Finset.mem_univ p))

end RenormalisationCLT.Pesin.CollaredTangentAtlas

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

set_option maxHeartbeats 3000000 in
/-- The derivatives of positive order in affine coordinates are the
ordinary derivatives conjugated by the two adapted frames. -/
theorem iteratedFDeriv_affineRep_formula {T : M → M} {c c' x : M} {Lx Ly : V ≃L[ℝ] E}
    {v : V} {m : ℕ} (hm : m ≠ 0)
    (hg : ContDiffAt ℝ m (chartRep I T c c') (Lx v + extChartAt I c x)) :
    iteratedFDeriv ℝ m (affineRep (I := I) T c c' x Lx Ly) v =
      Ly.symm.toContinuousLinearMap.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m (chartRep I T c c') (Lx v + extChartAt I c x)).compContinuousLinearMap
          (fun _ => Lx.toContinuousLinearMap)) := by
  let f := chartRep I T c c'
  let a := extChartAt I c x
  let d := extChartAt I c' (T x)
  let q (v : V) := f (Lx v + a)
  have hLin : ContDiffAt ℝ m (fun w : V => Lx w + a) v :=
    (Lx.contDiff.add contDiff_const).contDiffAt
  have hGeom : ContDiffAt ℝ m f (Lx v + a) := hg
  have hq : ContDiffAt ℝ m q v := ContDiffAt.comp (f := fun w : V => Lx w + a)
    (g := f) v hGeom hLin
  have hOuter : iteratedFDeriv ℝ m (affineRep (I := I) T c c' x Lx Ly) v =
      Ly.symm.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ m (q - fun _ : V => d) v) :=
    Ly.symm.iteratedFDeriv_comp_left (f := q - fun _ : V => d) (x := v) (i := m)
  have hConst : iteratedFDeriv ℝ m (q - fun _ : V => d) v = iteratedFDeriv ℝ m q v := by
    rw [iteratedFDeriv_sub_apply (f := q) (g := fun _ : V => d) hq contDiffAt_const]
    simp only [iteratedFDeriv_const_of_ne hm, Pi.zero_apply, sub_zero]
  have hEq : iteratedFDeriv ℝ m q v =
      (iteratedFDeriv ℝ m f (Lx v + a)).compContinuousLinearMap (fun _ => Lx.toContinuousLinearMap) := by
    have h := Lx.iteratedFDerivWithin_comp_right (fun u => f (u + a))
      (s := univ) uniqueDiffOn_univ (mem_univ (Lx v)) m
    change iteratedFDeriv ℝ m ((fun u : E => f (u + a)) ∘ ⇑Lx) v = _
    simpa only [preimage_univ, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_right] using h
  rw [hOuter, hConst, hEq]

set_option maxHeartbeats 3000000 in
/-- In positive order the affine representative has one inverse output
frame and one input frame per derivative argument. -/
theorem norm_iteratedFDeriv_affineRep_le {T : M → M} {c c' x : M} {Lx Ly : V ≃L[ℝ] E}
    {v : V} {m : ℕ} (hm : m ≠ 0)
    (hg : ContDiffAt ℝ m (chartRep I T c c') (Lx v + extChartAt I c x)) :
    ‖iteratedFDeriv ℝ m (affineRep (I := I) T c c' x Lx Ly) v‖ ≤
      ‖(Ly.symm : E →L[ℝ] V)‖ * ‖(Lx : V →L[ℝ] E)‖ ^ m *
        ‖iteratedFDeriv ℝ m (chartRep I T c c') (Lx v + extChartAt I c x)‖ := by
  rw [iteratedFDeriv_affineRep_formula hm hg]
  calc
    _ ≤ ‖(Ly.symm : E →L[ℝ] V)‖ *
        ‖(iteratedFDeriv ℝ m (chartRep I T c c') (Lx v + extChartAt I c x)).compContinuousLinearMap
          (fun _ => Lx.toContinuousLinearMap)‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le Ly.symm.toContinuousLinearMap _
    _ ≤ _ := by
      have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ m (chartRep I T c c') (Lx v + extChartAt I c x)) (fun _ => Lx.toContinuousLinearMap)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

end RenormalisationCLT.PesinUnstable.Charts
