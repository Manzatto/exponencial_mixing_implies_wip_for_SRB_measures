import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRectangles
import Mathlib.Analysis.Convex.Measure

/-! Compact horizontal cubes exhausting the open chart cube. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {ι : Type*} [Fintype ι]

theorem convex_chartCube (c : EuclideanSpace ℝ ι) (r : ℝ) : Convex ℝ (chartCube c r) := by
  let a := r / Real.sqrt (Fintype.card ι + 1)
  have hRep : chartCube c r = ⋂ i : ι, (EuclideanSpace.projₗ i) ⁻¹' Ioo (c i - a) (c i + a) := by
    ext x
    simp only [chartCube, euclideanCube, Set.mem_ofPred_eq, mem_iInter, mem_preimage,
      mem_Ioo, EuclideanSpace.projₗ, PiLp.projₗ_apply, abs_lt, a]
    constructor <;> intro h i <;> obtain ⟨h₁, h₂⟩ := h i <;> constructor <;> linarith
  rw [hRep]
  exact convex_iInter fun i => (convex_Ioo _ _).is_linear_preimage (EuclideanSpace.projₗ i).isLinear

theorem closure_chartCube_subset_chartCube (c : EuclideanSpace ℝ ι) {s r : ℝ} (hsr : s < r) :
    closure (chartCube c s) ⊆ chartCube c r := by
  intro x hx i
  have hClosed : IsClosed {y : EuclideanSpace ℝ ι | |y i - c i| ≤ s / Real.sqrt (Fintype.card ι + 1)} :=
    isClosed_le ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).sub continuous_const).abs continuous_const
  have hBound := closure_minimal (fun y (hy : y ∈ chartCube c s) => (hy i).le) hClosed hx
  exact lt_of_le_of_lt hBound (div_lt_div_of_pos_right hsr (Real.sqrt_pos.2 (by positivity)))

private def windowRadius (r : ℝ) (n : ℕ) : ℝ := r - r / ((n : ℝ) + 2)

private theorem windowRadius_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < windowRadius r n :=
  sub_pos.mpr (div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n]))

/-- A closed cube strictly inside the chart cube, with radii approaching
the full chart radius. -/
def chartCubeWindow (c : EuclideanSpace ℝ ι) (r : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ ι) :=
  closure (chartCube c (windowRadius r n))

theorem chartCubeWindow_subset (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    chartCubeWindow c r n ⊆ chartCube c r :=
  closure_chartCube_subset_chartCube c (sub_lt_self r (div_pos hr (by positivity)))

theorem isCompact_chartCubeWindow (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IsCompact (chartCubeWindow c r n) :=
  (isCompact_closedBall c r).of_isClosed_subset isClosed_closure
    ((chartCubeWindow_subset c hr n).trans ((chartCube_subset_ball c hr).trans ball_subset_closedBall))

theorem mem_chartCubeWindow_self (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    c ∈ chartCubeWindow c r n := subset_closure (mem_chartCube_self c (windowRadius_pos hr n))

theorem volume_chartCubeWindow_pos (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < volume (chartCubeWindow c r n) :=
  (isOpen_chartCube c _).measure_pos volume ⟨c, mem_chartCube_self c (windowRadius_pos hr n)⟩ |>.trans_le
    (measure_mono subset_closure)

theorem volume_frontier_chartCubeWindow (c : EuclideanSpace ℝ ι) (r : ℝ) (n : ℕ) :
    volume (frontier (chartCubeWindow c r n)) = 0 :=
  ((convex_chartCube c _).closure).addHaar_frontier volume

theorem iUnion_chartCubeWindow (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    ⋃ n, chartCubeWindow c r n = chartCube c r := by
  apply subset_antisymm (iUnion_subset fun n => chartCubeWindow_subset c hr n)
  intro x hx
  have hR : Tendsto (windowRadius r) atTop (𝓝 r) := by
    have hDiv : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    change Tendsto (fun n : ℕ => r - r / ((n : ℝ) + 2)) atTop (𝓝 r)
    simpa only [sub_zero] using tendsto_const_nhds.sub hDiv
  have hScale : Tendsto (fun n => windowRadius r n / Real.sqrt (Fintype.card ι + 1)) atTop
      (𝓝 (r / Real.sqrt (Fintype.card ι + 1))) :=
    hR.div_const _
  obtain ⟨n, hn⟩ := (eventually_all.mpr (fun i => hScale.eventually_const_lt (hx i))).exists
  exact mem_iUnion.mpr ⟨n, subset_closure hn⟩

end RenormalisationCLT.Pesin.Maldonado
