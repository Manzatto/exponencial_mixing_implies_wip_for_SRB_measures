import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Coordinate rectangles in the Euclidean spaces of the Lyapunov charts. -/

namespace RenormalisationCLT.Pesin.Maldonado

open Set Metric

variable {ι : Type*} [Fintype ι] {du ds : ℕ}

/-- A cube cut out by coordinate inequalities, with Euclidean distance in the ambient space. -/
def euclideanCube (c : EuclideanSpace ℝ ι) (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, |x i - c i| < r}

/-- An anisotropic rectangle cut out by coordinate inequalities in each factor. -/
def euclideanRectangle (c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds))
    (ξ r : ℝ) : Set (EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)) :=
  euclideanCube c.1 ξ ×ˢ euclideanCube c.2 r

theorem isOpen_euclideanCube (c : EuclideanSpace ℝ ι) (r : ℝ) :
    IsOpen (euclideanCube c r) := by
  have h : euclideanCube c r = ⋂ i, {x : EuclideanSpace ℝ ι | |x i - c i| < r} := by
    ext x
    simp [euclideanCube]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).sub continuous_const).abs) continuous_const

theorem isOpen_euclideanRectangle
    (c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)) (ξ r : ℝ) :
    IsOpen (euclideanRectangle c ξ r) :=
  (isOpen_euclideanCube _ _).prod (isOpen_euclideanCube _ _)

omit [Fintype ι] in
theorem mem_euclideanCube_self (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    c ∈ euclideanCube c r := by
  intro i
  simpa only [sub_self, abs_zero] using hr

theorem mem_euclideanRectangle_self
    (c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds))
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 < r) :
    c ∈ euclideanRectangle c ξ r :=
  ⟨mem_euclideanCube_self _ hξ, mem_euclideanCube_self _ hr⟩

theorem ball_subset_euclideanCube (c : EuclideanSpace ℝ ι) (r : ℝ) :
    ball c r ⊆ euclideanCube c r := by
  intro x hx i
  have hi := PiLp.norm_apply_le (x - c) i
  rw [Real.norm_eq_abs, PiLp.sub_apply] at hi
  exact hi.trans_lt (by simpa only [mem_ball, dist_eq_norm] using hx)

theorem norm_sub_lt_of_mem_euclideanCube {c x : EuclideanSpace ℝ ι} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ euclideanCube c r) :
    ‖x - c‖ < Real.sqrt (Fintype.card ι + 1) * r := by
  have hSq : ‖x - c‖ ^ 2 ≤ Fintype.card ι * r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.card_univ (α := ι), ← nsmul_eq_mul,
      ← Finset.sum_const (s := Finset.univ)]
    apply Finset.sum_le_sum
    intro i _
    have hi := hx i
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    nlinarith [abs_nonneg (x i - c i)]
  have hC : 0 ≤ (Fintype.card ι : ℝ) + 1 := by positivity
  have hR : (Real.sqrt (Fintype.card ι + 1) * r) ^ 2 = (Fintype.card ι + 1) * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
  have hG : 0 ≤ Real.sqrt (Fintype.card ι + 1) * r := by positivity
  nlinarith [norm_nonneg (x - c), sq_pos_of_pos hr]

/-- Rescale a coordinate cube so that its Euclidean circumradius is at most
the supplied radius. The dimensional factor is independent of the scale. -/
noncomputable def chartCube (c : EuclideanSpace ℝ ι) (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  euclideanCube c (r / Real.sqrt (Fintype.card ι + 1))

theorem chartCube_mono (c : EuclideanSpace ℝ ι) {s r : ℝ} (hsr : s ≤ r) :
    chartCube c s ⊆ chartCube c r := by
  intro x hx i
  exact (hx i).trans_le (div_le_div_of_nonneg_right hsr (Real.sqrt_nonneg _))

theorem chartCube_subset_ball (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    chartCube c r ⊆ ball c r := by
  intro x hx
  have hD : 0 < Real.sqrt (Fintype.card ι + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have h := norm_sub_lt_of_mem_euclideanCube (div_pos hr hD) hx
  rw [mem_ball, dist_eq_norm]
  exact h.trans_le (by rw [mul_div_cancel₀ _ hD.ne'])

theorem isOpen_chartCube (c : EuclideanSpace ℝ ι) (r : ℝ) : IsOpen (chartCube c r) :=
  isOpen_euclideanCube _ _

theorem mem_chartCube_self (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) : c ∈ chartCube c r :=
  mem_euclideanCube_self c (div_pos hr (Real.sqrt_pos.2 (by positivity)))

/-- Euclidean control for the rectangular support of a cutoff. -/
theorem norm_sub_lt_of_mem_euclideanRectangle
    {c x : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)} {ξ r : ℝ}
    (hr : 0 < r) (hrξ : r ≤ ξ) (hx : x ∈ euclideanRectangle c ξ r) :
    ‖x - c‖ < Real.sqrt ((max du ds : ℕ) + 1) * ξ := by
  have hu := norm_sub_lt_of_mem_euclideanCube (hr.trans_le hrξ) hx.1
  have hs := norm_sub_lt_of_mem_euclideanCube hr hx.2
  simp only [Fintype.card_fin] at hu hs
  have huC : Real.sqrt ((du : ℝ) + 1) ≤ Real.sqrt ((max du ds : ℕ) + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ (le_max_left du ds))
  have hsC : Real.sqrt ((ds : ℝ) + 1) ≤ Real.sqrt ((max du ds : ℕ) + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ (le_max_right du ds))
  rw [Prod.norm_def, max_lt_iff]
  exact ⟨hu.trans_le (mul_le_mul_of_nonneg_right huC (hr.trans_le hrξ).le),
    hs.trans_le <| (mul_le_mul_of_nonneg_right hsC hr.le).trans
      (mul_le_mul_of_nonneg_left hrξ (Real.sqrt_nonneg _))⟩

theorem norm_lt_of_mem_euclideanRectangle
    {c x : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)} {ξ r : ℝ}
    (hr : 0 < r) (hrξ : r ≤ ξ) (hx : x ∈ euclideanRectangle c ξ r) :
    ‖x‖ < ‖c‖ + Real.sqrt ((max du ds : ℕ) + 1) * ξ := by
  calc
    ‖x‖ ≤ ‖c‖ + ‖x - c‖ := by simpa only [add_sub_cancel] using norm_add_le c (x - c)
    _ < _ := add_lt_add_right (norm_sub_lt_of_mem_euclideanRectangle hr hrξ hx) _

/-- Coordinate control of the error relative to a translation implies the
corresponding inclusion between rectangles of different widths. -/
theorem mapsTo_euclideanRectangle_of_sub_error
    {b c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)}
    {φ : (EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)) →
      (EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds))}
    {ξ r l : ℝ}
    (h : ∀ x ∈ euclideanRectangle b ξ r, ‖(φ x - c) - (x - b)‖ ≤ l) :
    MapsTo φ (euclideanRectangle b ξ r) (euclideanRectangle c (ξ + l) (r + l)) := by
  intro x hx
  have hu : ‖((φ x - c) - (x - b)).1‖ ≤ l := (norm_fst_le _).trans (h x hx)
  have hs : ‖((φ x - c) - (x - b)).2‖ ≤ l := (norm_snd_le _).trans (h x hx)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hi := (PiLp.norm_apply_le _ i).trans hu
    rw [Real.norm_eq_abs] at hi
    change |(φ x).1 i - c.1 i - (x.1 i - b.1 i)| ≤ l at hi
    change |(φ x).1 i - c.1 i| < ξ + l
    have hx' := hx.1 i
    calc
      _ ≤ |(φ x).1 i - c.1 i - (x.1 i - b.1 i)| + |x.1 i - b.1 i| := by
        simpa only [sub_add_cancel] using abs_add_le
          ((φ x).1 i - c.1 i - (x.1 i - b.1 i)) (x.1 i - b.1 i)
      _ < _ := by linarith
  · have hi := (PiLp.norm_apply_le _ i).trans hs
    rw [Real.norm_eq_abs] at hi
    change |(φ x).2 i - c.2 i - (x.2 i - b.2 i)| ≤ l at hi
    change |(φ x).2 i - c.2 i| < r + l
    have hx' := hx.2 i
    calc
      _ ≤ |(φ x).2 i - c.2 i - (x.2 i - b.2 i)| + |x.2 i - b.2 i| := by
        simpa only [sub_add_cancel] using abs_add_le
          ((φ x).2 i - c.2 i - (x.2 i - b.2 i)) (x.2 i - b.2 i)
      _ < _ := by linarith

open MeasureTheory
open scoped ENNReal

theorem volume_euclideanCube (c : EuclideanSpace ℝ ι) (r : ℝ) :
    volume (euclideanCube c r) = ENNReal.ofReal (2 * r) ^ Fintype.card ι := by
  let Q := pi univ fun i => Ioo (c i - r) (c i + r)
  have hSet : euclideanCube c r = (@WithLp.ofLp 2 (ι → ℝ)) ⁻¹' Q := by
    ext x
    change (∀ i, |x i - c i| < r) ↔ x.ofLp ∈ Q
    simp only [Q, mem_pi, mem_univ, forall_true_left, mem_Ioo, abs_lt]
    constructor <;> intro hx i <;> constructor <;> linarith only [(hx i).1, (hx i).2]
  have hQ : MeasurableSet Q := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioo
  rw [hSet, (PiLp.volume_preserving_ofLp ι).measure_preimage hQ.nullMeasurableSet,
    Real.volume_pi_Ioo]
  simp only [show ∀ t : ℝ, t + r - (t - r) = 2 * r by intro t; ring,
    Finset.prod_const, Finset.card_univ]

theorem volume_euclideanRectangle
    (c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)) (ξ r : ℝ) :
    volume (euclideanRectangle c ξ r) = ENNReal.ofReal (2 * ξ) ^ du * ENNReal.ofReal (2 * r) ^ ds := by
  change ((volume : Measure (EuclideanSpace ℝ (Fin du))).prod
    (volume : Measure (EuclideanSpace ℝ (Fin ds)))) (euclideanCube c.1 ξ ×ˢ euclideanCube c.2 r) = _
  rw [Measure.prod_prod, volume_euclideanCube, volume_euclideanCube,
    Fintype.card_fin, Fintype.card_fin]

theorem volume_real_euclideanRectangle
    (c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds))
    {ξ r : ℝ} (hξ : 0 ≤ ξ) (hr : 0 ≤ r) :
    volume.real (euclideanRectangle c ξ r) = (2 * ξ) ^ du * (2 * r) ^ ds := by
  simp only [measureReal_def, volume_euclideanRectangle c ξ r, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg two_pos.le hξ),
    ENNReal.toReal_ofReal (mul_nonneg two_pos.le hr)]

end RenormalisationCLT.Pesin.Maldonado
