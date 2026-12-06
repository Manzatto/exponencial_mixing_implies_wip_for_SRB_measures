import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRectangles
import RenormalisationCLT.Pesin.Maldonado.ScaleConditions
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Real

/-! A bound on the relative volume lost by discarding a thin boundary band
in the horizontal coordinates of an unstable plaque. -/

open Set Filter Metric MeasureTheory
open scoped Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {ι : Type*} [Fintype ι]

/-- A partial crossing is confined to the boundary band when its closure
reaches the frontier. This uses a diameter bound on the crossing itself. -/
theorem subset_inner_boundary_of_closure_reaches_frontier
    {X : Type*} [PseudoMetricSpace X] {U C : Set X} (hU : IsOpen U) (hCU : C ⊆ U)
    {w h : ℝ} (hwh : w < h) (hDiam : ∀ x ∈ C, ∀ y ∈ C, dist y x ≤ w)
    (hPartial : (closure C \ U).Nonempty) : C ⊆ U ∩ thickening h (frontier U) := by
  obtain ⟨y, hy, hyU⟩ := hPartial
  have hFrontier : y ∈ frontier U :=
    ⟨closure_mono hCU hy, by rwa [hU.interior_eq]⟩
  intro x hx
  have hBall : closure C ⊆ closedBall x w :=
    closure_minimal (fun z hz => mem_closedBall.mpr (hDiam x hx z hz)) isClosed_closedBall
  have hDist : dist x y < h := by
    rw [dist_comm]
    exact (mem_closedBall.mp (hBall hy)).trans_lt hwh
  exact ⟨hCU hx, mem_thickening_iff.mpr ⟨y, hFrontier, hDist⟩⟩

/-- A parameter in the shrunken cube is separated from the frontier
of the original cube by at least the removed width. -/
theorem euclideanCube_shrunk_disjoint_thickening_frontier
    (c : EuclideanSpace ℝ ι) (r h : ℝ) :
    Disjoint (euclideanCube c (r - h)) (thickening h (frontier (euclideanCube c r))) := by
  refine Set.disjoint_left.mpr fun x hx hThick => ?_
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hThick
  have hy' : y ∉ euclideanCube c r := by
    rw [← (isOpen_euclideanCube c r).interior_eq]
    exact hy.2
  apply hy'
  intro i
  have hcoord : |y i - x i| ≤ dist y x := by
    rw [dist_eq_norm]
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) i
  calc
    |y i - c i| = |(y i - x i) + (x i - c i)| := by congr 1; ring
    _ ≤ |y i - x i| + |x i - c i| := abs_add_le _ _
    _ < r := by linarith [hx i, dist_comm x y]

/-- The relative coordinate volume of the inner boundary band is at most
`dim * h / r`. This also holds when the coordinate space has dimension zero. -/
theorem volumeReal_inner_boundary_cube_ratio_le
    (c : EuclideanSpace ℝ ι) {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) (hhr : h ≤ r) :
    volume.real (euclideanCube c r ∩ thickening h (frontier (euclideanCube c r))) /
      volume.real (euclideanCube c r) ≤ (Fintype.card ι : ℝ) * h / r := by
  let U := euclideanCube c r
  let V := euclideanCube c (r - h)
  let n := Fintype.card ι
  have hVU : V ⊆ U := fun x hx i => (hx i).trans_le (sub_le_self r hh)
  have hFin : volume U ≠ ⊤ := by
    rw [show U = euclideanCube c r from rfl, volume_euclideanCube]
    finiteness
  have hVMeas : MeasurableSet V := (isOpen_euclideanCube c _).measurableSet
  have hUPos : 0 < volume.real U := by
    simp only [U, measureReal_def, volume_euclideanCube, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg two_pos.le hr.le)]
    positivity
  have hUV : volume.real (U \ V) = volume.real U - volume.real V :=
    measureReal_sdiff hVU hVMeas hFin
  have hBand : U ∩ thickening h (frontier U) ⊆ U \ V := by
    intro x hx
    exact ⟨hx.1, fun hV => Set.disjoint_left.mp
      (euclideanCube_shrunk_disjoint_thickening_frontier c r h) hV hx.2⟩
  have hPosInner : 0 ≤ 2 * (r - h) := mul_nonneg two_pos.le (sub_nonneg.mpr hhr)
  have hRatio : volume.real V / volume.real U = (1 - h / r) ^ n := by
    simp only [U, V, measureReal_def, volume_euclideanCube, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg two_pos.le hr.le), ENNReal.toReal_ofReal hPosInner]
    rw [← div_pow, show 2 * (r - h) / (2 * r) = 1 - h / r by field_simp [hr.ne']]
  have hBernoulli : 1 - (n : ℝ) * (h / r) ≤ (1 - h / r) ^ n := by
    have hh' : h / r ≤ 1 := (div_le_one hr).mpr hhr
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(h / r) by linarith) n
    simpa only [mul_neg, ← sub_eq_add_neg] using h
  calc
    _ ≤ volume.real (U \ V) / volume.real U :=
      div_le_div_of_nonneg_right (measureReal_mono hBand
        (measure_ne_top_of_subset sdiff_subset hFin)) hUPos.le
    _ = 1 - (1 - h / r) ^ n := by rw [hUV, sub_div, div_self hUPos.ne', hRatio]
    _ ≤ _ := by
      rw [mul_div_assoc]
      change 1 - (1 - h / r) ^ n ≤ (n : ℝ) * (h / r)
      linarith only [hBernoulli]

/-- The total boundary band in a source plaque has vanishing relative coordinate
volume when the pullback width is small relative to the source radius. -/
theorem tendsto_relative_source_boundary_band
    (c : ℕ → EuclideanSpace ℝ ι) {r h : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hh : ∀ n, 0 ≤ h n) (hSmall : SmallO h r) :
    Tendsto (fun n =>
      volume.real (euclideanCube (c n) (r n) ∩ thickening (h n) (frontier (euclideanCube (c n) (r n)))) /
        volume.real (euclideanCube (c n) (r n))) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun n => (Fintype.card ι : ℝ) * (h n / r n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => h n / r n) atTop (𝓝 0) := hSmall
    simpa only [mul_zero] using ht.const_mul (Fintype.card ι : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
  have ht : Tendsto (fun n => h n / r n) atTop (𝓝 0) := hSmall
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
  simpa only [mul_div_assoc] using volumeReal_inner_boundary_cube_ratio_le (c n) (hr n) (hh n)
    (le_of_lt ((div_lt_one (hr n)).mp hn))

/-- After dividing by a lower bound proportional to the indicated power of
the intermediate box radius, an exponentially thin strip still has
vanishing relative mass if the contraction exponent dominates that power. -/
theorem tendsto_lemma52_boundary_loss (A : ℝ) {κ a : ℝ} {p : ℕ}
    (hGap : (p : ℝ) * a < κ) :
    Tendsto (fun n : ℕ => A * Real.exp (-(κ * n)) / Real.exp (-(a * n)) ^ p) atTop (𝓝 0) := by
  have hC : 0 < κ - (p : ℝ) * a := sub_pos.mpr hGap
  have hExp : Tendsto (fun n : ℕ => Real.exp (-((κ - (p : ℝ) * a) * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hC)
  have hEq (n : ℕ) : A * Real.exp (-(κ * n)) / Real.exp (-(a * n)) ^ p =
      A * Real.exp (-((κ - (p : ℝ) * a) * n)) := by
    rw [mul_div_assoc, ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 2
    ring
  simpa only [hEq, mul_zero] using hExp.const_mul A

end RenormalisationCLT.Pesin.Maldonado
