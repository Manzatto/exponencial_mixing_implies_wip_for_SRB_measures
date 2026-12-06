import RenormalisationCLT.Pesin.Charts.AdaptedRepresentatives

/-! Uniform domains and quantitative estimates for the adapted local representatives. -/

open Bundle Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT.PesinCharts

open Pesin PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : MeasureTheory.Measure M} {d du ds : ℕ} {lam ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  (D : LyapunovLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) lam ε du ds)

local notation "V" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)

/-- The chart maps and representatives are defined on a common ball.
Only the inverse chart comparison and the derivative Hölder constant carry
the tempered factor. -/
theorem exists_adapted_local_bounds {β : ℝ} (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ s > 0, ∃ B ≥ (1 : ℝ), ∀ x : D.reg,
      let U := closedBall (0 : V) s
      let φ := adaptedChart D x
      let x' : D.reg := ⟨T x, (D.apply_mem_reg_iff x).mpr x.property⟩
      let F := adaptedRep D x
      U ⊆ φ.source ∧
      (∀ p ∈ U, ∀ q ∈ U, dist (φ p) (φ q) ≤ B * dist p q ∧
        dist p q ≤ (B * D.K x) * dist (φ p) (φ q)) ∧
      (∀ p ∈ U, F p ∈ (adaptedChart D x').source ∧ adaptedChart D x' (F p) = T (φ p)) ∧
      (∀ p ∈ U, ContDiffAt ℝ 1 F p) ∧ HolderOn (fderiv ℝ F) U (B * D.K x) β ∧
      MapsTo φ U (closedBall (C.centre (C.pick x)) (C.outer (C.pick x))) := by
  classical
  have : Nonempty (Fin C.N) := ⟨C.pick (Classical.choice ‹Nonempty M›)⟩
  let mid (i : Fin C.N) := (C.inner i + C.outer i) / 2
  have hMid₁ (i : Fin C.N) : C.inner i < mid i := by dsimp [mid]; linarith [C.inner_lt_outer i]
  have hMid₂ (i : Fin C.N) : mid i < C.outer i := by dsimp [mid]; linarith [C.inner_lt_outer i]
  have hI (i : Fin C.N) := C.exists_inverseBounds i (hMid₁ i) (hMid₂ i).le
  choose Ri hRi hInv using hI
  have hL (i : Fin C.N) := C.exists_lipschitzOn_collar i (hMid₂ i)
  choose Li hLi hLipschitz using hL
  have hRep (i j : Fin C.N) := C.exists_chartRep_bounds hT hβ hβ1 i j
  choose Rij hRij Hij hHij hBounds using hRep
  let R₁ := Finset.univ.inf' Finset.univ_nonempty Ri
  let R₂ := Finset.univ.inf' Finset.univ_nonempty (fun p : Fin C.N × Fin C.N => Rij p.1 p.2)
  have hR₁ : 0 < R₁ := by
    dsimp [R₁]
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hRi i
  have hR₂ : 0 < R₂ := by
    dsimp [R₂]
    rw [Finset.lt_inf'_iff]
    exact fun p _ => hRij p.1 p.2
  have hR₁le (i : Fin C.N) : R₁ ≤ Ri i := Finset.inf'_le _ (Finset.mem_univ i)
  have hR₂le (i j : Fin C.N) : R₂ ≤ Rij i j :=
    Finset.inf'_le (fun p : Fin C.N × Fin C.N => Rij p.1 p.2) (Finset.mem_univ (i, j))
  let Z := 2 * ‖(J.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖
  have hZ : 0 ≤ Z := by positivity
  let s := min R₁ R₂ / (Z + 1)
  have hs : 0 < s := div_pos (lt_min hR₁ hR₂) (by positivity)
  have hsR : Z * s < min R₁ R₂ := by
    have h := div_mul_cancel₀ (min R₁ R₂) (show Z + 1 ≠ 0 by positivity)
    change s * (Z + 1) = _ at h
    nlinarith only [h, hs]
  let LH := ∑ i, Li i
  let HH := ∑ p : Fin C.N × Fin C.N, Hij p.1 p.2
  let UJ := ‖(J : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖
  let B₁ := C.coordinates.bound * Z
  let B₂ := LH * UJ
  let B₃ := (Real.exp ε * UJ) * HH * Z ^ (1 + β)
  let B := max 1 (max B₁ (max B₂ B₃))
  have hB₁ : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂ : B₂ ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB₃ : B₃ ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLH : 0 ≤ LH := Finset.sum_nonneg fun i _ => zero_le_one.trans (hLi i)
  have hHH : 0 ≤ HH := Finset.sum_nonneg fun p _ => hHij p.1 p.2
  refine ⟨s, hs, B, le_max_left _ _, ?_⟩
  intro x
  let i := C.pick x
  let j := C.pick (T x)
  let x' : D.reg := ⟨T x, (D.apply_mem_reg_iff x).mpr x.property⟩
  let a := extChartAt I (C.centre i) x
  let L := frameInChart D x
  let L' := frameInChart D x'
  let P (v : V) := L v + a
  let g := chartRep I T (C.centre i) (C.centre j)
  let U := closedBall (0 : V) s
  let S := closedBall (C.centre i) (C.outer i) ∩ T ⁻¹' closedBall (C.centre j) (C.outer j)
  let K := cthickening (Rij i j) ((extChartAt I (C.centre i)) '' S)
  have hDom : K ⊆ chartDom I T (C.centre i) (C.centre j) := (hBounds i j).1
  have hOp := isOpen_chartDom (I := I) T.continuous (C.centre i) (C.centre j)
  have hxin : (x : M) ∈ closedBall (C.centre i) (C.inner i) :=
    ball_subset_closedBall (C.pick_mem _)
  have hxout : (x : M) ∈ S :=
    ⟨closedBall_subset_closedBall (C.inner_lt_outer i).le hxin,
      closedBall_subset_closedBall (C.inner_lt_outer j).le (ball_subset_closedBall (C.pick_mem _))⟩
  have ha : a ∈ extChartAt I (C.centre i) '' S :=
    mem_image_of_mem (extChartAt I (C.centre i)) hxout
  have hdist (v : V) (hv : v ∈ U) : dist (P v) a ≤ Z * s := by
    rw [dist_eq_norm]
    change ‖L v + a - a‖ ≤ _
    rw [add_sub_cancel_right]
    exact (L.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul (norm_frameInChart_bounds D x).1 (mem_closedBall_zero_iff.mp hv) (norm_nonneg _) hZ)
  have hsmall₁ (v : V) (hv : v ∈ U) : P v ∈ ball a (Ri i) :=
    ((hdist v hv).trans_lt hsR).trans_le ((min_le_left _ _).trans (hR₁le i))
  have hsmall₂ (v : V) (hv : v ∈ U) : P v ∈ K :=
    closedBall_subset_cthickening ha _ (((hdist v hv).trans hsR.le).trans
      ((min_le_right _ _).trans (hR₂le i j)))
  have hDiff (v : V) (hv : v ∈ U) : ContDiffAt ℝ 1 g (P v) :=
    (contDiffOn_chartRep T.contMDiff (C.centre i) (C.centre j)).contDiffAt
      (hOp.mem_nhds (hDom (hsmall₂ v hv)))
  have hForward (v : V) (hv : v ∈ U) := affineRep_in_chart
    (Lx := L) (Ly := L') (hDom (hsmall₂ v hv))
  refine ⟨fun v hv => (hForward v hv).1, ?_, fun v hv => (hForward v hv).2, ?_, ?_, ?_⟩
  · intro p hp q hq
    have hP := hsmall₁ p hp
    have hQ := hsmall₁ q hq
    let φ := extChartAt I (C.centre i)
    have hpy : φ.symm (P p) ∈ closedBall (C.centre i) (mid i) :=
      ball_subset_closedBall ((hInv i x hxin).2.1 hP)
    have hqy : φ.symm (P q) ∈ closedBall (C.centre i) (mid i) :=
      ball_subset_closedBall ((hInv i x hxin).2.1 hQ)
    have hpp : φ (φ.symm (P p)) = P p := φ.right_inv ((hInv i x hxin).1 hP)
    have hqq : φ (φ.symm (P q)) = P q := φ.right_inv ((hInv i x hxin).1 hQ)
    have hdpq : dist (P p) (P q) = ‖L (p - q)‖ := by
      rw [dist_eq_norm]
      change ‖(L p + a) - (L q + a)‖ = _
      rw [add_sub_add_right_eq_sub, L.map_sub]
    constructor
    · change dist (φ.symm (P p)) (φ.symm (P q)) ≤ _
      calc
        _ ≤ C.coordinates.bound * dist (P p) (P q) := (hInv i x hxin).2.2 _ hP _ hQ
        _ ≤ B₁ * dist p q := by
          rw [hdpq, dist_eq_norm, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((L.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_frameInChart_bounds D x).1 (norm_nonneg _)))
            C.coordinates.bound_pos.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hB₁ dist_nonneg
    · have hLip := hLipschitz i _ hqy _ hpy
      change dist (φ (φ.symm (P p))) (φ (φ.symm (P q))) ≤ _ at hLip
      rw [hpp, hqq, hdpq] at hLip
      have hiSum : Li i ≤ LH := Finset.single_le_sum (fun i _ => zero_le_one.trans (hLi i)) (Finset.mem_univ i)
      change dist p q ≤ _ * dist (φ.symm (P p)) (φ.symm (P q))
      calc
        dist p q = ‖L.symm (L (p - q))‖ := by rw [L.symm_apply_apply, dist_eq_norm]
        _ ≤ ‖(L.symm : E →L[ℝ] V)‖ * ‖L (p - q)‖ := L.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ (D.K x * UJ) * (LH * dist (φ.symm (P p)) (φ.symm (P q))) := by
          refine mul_le_mul (norm_frameInChart_bounds D x).2 ?_ (norm_nonneg _) (by
            have := zero_le_one.trans (D.one_le_K x)
            positivity)
          exact hLip.trans (mul_le_mul_of_nonneg_right hiSum dist_nonneg)
        _ = (B₂ * D.K x) * dist (φ.symm (P p)) (φ.symm (P q)) := by dsimp [B₂]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₂
          (zero_le_one.trans (D.one_le_K x))) dist_nonneg
  · intro p hp
    have hpL : ContDiffAt ℝ 1 P p := L.contDiff.contDiffAt.add contDiffAt_const
    exact L'.symm.contDiff.contDiffAt.comp p (((hDiff p hp).comp p hpL).sub contDiffAt_const)
  · intro p hp q hq
    have hhold := (hBounds i j).2.2 _ (hsmall₂ p hp) _ (hsmall₂ q hq)
    have h := norm_fderiv_affineRep_sub_le (Ly := L') (hHij i j) hβ.le
      ((hDiff p hp).differentiableAt one_ne_zero) ((hDiff q hq).differentiableAt one_ne_zero) hhold
    have hHsum : Hij i j ≤ HH := Finset.single_le_sum
      (f := fun p : Fin C.N × Fin C.N => Hij p.1 p.2) (fun p _ => hHij p.1 p.2) (Finset.mem_univ (i, j))
    have hK₀ : 0 ≤ D.K x := zero_le_one.trans (D.one_le_K x)
    have hK' : ‖(L'.symm : E →L[ℝ] V)‖ ≤ (Real.exp ε * UJ) * D.K x :=
      (norm_frameInChart_bounds D x').2.trans
        ((mul_le_mul_of_nonneg_right (D.K_apply_le x) (norm_nonneg _)).trans_eq (by ring))
    have hPower : ‖(L : V →L[ℝ] E)‖ ^ (1 + β) ≤ Z ^ (1 + β) :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_frameInChart_bounds D x).1 (by positivity)
    refine h.trans ?_
    calc
      _ ≤ ((Real.exp ε * UJ) * D.K x * HH * Z ^ (1 + β)) * ‖p - q‖ ^ β := by
        gcongr
        exact hHij i j
      _ = (B₃ * D.K x) * ‖p - q‖ ^ β := by dsimp [B₃]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₃ hK₀)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro p hp
    exact ball_subset_closedBall ((ball_subset_ball (hMid₂ i).le)
      ((hInv i x hxin).2.1 (hsmall₁ p hp)))

end RenormalisationCLT.PesinCharts
