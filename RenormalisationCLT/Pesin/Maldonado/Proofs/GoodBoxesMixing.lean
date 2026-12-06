import RenormalisationCLT.Pesin.Maldonado.GoodBoxesData
import RenormalisationCLT.Manifold.ChartOpenness

/-!
# Mixing for good boxes

Lipschitz cutoffs control the inner and outer errors by the mass of the boundary layer.
On Riemannian manifolds the charts have quantitative openness, which makes the cutoffs
Lipschitz across the chart boundary.
-/

open Set Filter Topology MeasureTheory Metric Manifold Bundle
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

namespace GoodBoxesMixing

/-! ### Crossing a frontier along a segment -/

theorem exists_frontier_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) {p q : E} (hp : p ∈ A) (hq : q ∉ A) :
    ∃ w ∈ frontier A, dist p w ≤ dist p q ∧ dist w q ≤ dist p q := by
  have hconn : IsPreconnected (segment ℝ p q) := (convex_segment p q).isPreconnected
  by_contra hcon
  have hno : ∀ w ∈ segment ℝ p q, w ∉ frontier A := by
    intro w hw hwf
    have h := dist_add_dist_of_mem_segment hw
    exact hcon ⟨w, hwf, by linarith [dist_nonneg (x := w) (y := q)],
      by linarith [dist_nonneg (x := p) (y := w)]⟩
  have hcover : segment ℝ p q ⊆ interior A ∪ interior Aᶜ := by
    intro w hw
    by_cases hwi : w ∈ interior A
    · exact Or.inl hwi
    · right
      rw [interior_compl]
      intro hwc
      exact hno w hw (by rw [frontier]; exact ⟨hwc, hwi⟩)
  have hpi : p ∈ interior A := by
    rcases hcover (left_mem_segment ℝ p q) with h | h
    · exact h
    · exact absurd hp (interior_subset h)
  have hqi : q ∈ interior Aᶜ := by
    rcases hcover (right_mem_segment ℝ p q) with h | h
    · exact absurd (interior_subset h) hq
    · exact h
  obtain ⟨w, -, hw1, hw2⟩ := hconn _ _ isOpen_interior isOpen_interior hcover
    ⟨p, left_mem_segment ℝ p q, hpi⟩ ⟨q, right_mem_segment ℝ p q, hqi⟩
  exact (interior_subset hw2) (interior_subset hw1)

theorem abs_infDist_sub_le {X : Type*} [PseudoMetricSpace X] (s : Set X) (p q : X) :
    |infDist p s - infDist q s| ≤ dist p q := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [infDist_le_infDist_add_dist (x := p) (y := q) (s := s)]
  · linarith [infDist_le_infDist_add_dist (x := q) (y := p) (s := s), dist_comm p q]

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}
variable {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}

/-- **Quantitative openness of the Lyapunov charts** (missing field of `LyapunovCharts`):
`B_M(h_x(p), 𝔯(x) ρ) ⊆ h_x(B(p, ρ))` whenever `B(p, ρ) ⊆ 𝒩_{𝔯(x)}(0)`. -/
def ChartOpen (C : LyapunovCharts T μ lam δ du ds) : Prop :=
  ∀ x ∈ C.reg, ∀ (p : Coord du ds) (ρ : ℝ), 0 < ρ → ball p ρ ⊆ ball 0 (C.rad x) →
    ball (C.chart x p) (C.rad x * ρ) ⊆ C.chart x '' ball p ρ

open Classical in
/-- `φ ∘ h_x⁻¹` on `h_x(V)`, extended by `0`. -/
def chartExt (C : LyapunovCharts T μ lam δ du ds) (x : M) (V : Set (Coord du ds))
    (φ : Coord du ds → ℝ) : M → ℝ :=
  fun y => if y ∈ C.chart x '' V then φ ((C.chart x).symm y) else 0

section chartExt

variable (C : LyapunovCharts T μ lam δ du ds) {x : M} {V : Set (Coord du ds)}
  {φ : Coord du ds → ℝ}

theorem chartExt_apply (hx : x ∈ C.reg) (hV : V ⊆ ball 0 (C.rad x)) {p : Coord du ds}
    (hp : p ∈ V) : chartExt C x V φ (C.chart x p) = φ p := by
  have hs : p ∈ (C.chart x).source := C.ball_subset_source x hx (hV hp)
  simp [chartExt, mem_image_of_mem _ hp, (C.chart x).left_inv hs]

theorem chartExt_of_notMem {y : M} (hy : y ∉ C.chart x '' V) : chartExt C x V φ y = 0 := by
  simp [chartExt, hy]

theorem chartExt_lip (hopen : ChartOpen C) (hx : x ∈ C.reg) (hV : V ⊆ ball 0 (C.rad x))
    {L : ℝ} (hL : 0 < L) (hφ : ∀ p q, |φ p - φ q| ≤ L * dist p q)
    (hφV : ∀ p q, q ∉ V → φ p ≤ L * dist p q) (hφ0 : ∀ p, 0 ≤ φ p) (y y' : M) :
    |chartExt C x V φ y - chartExt C x V φ y'| ≤ L / C.rad x * dist y y' := by
  have hr : 0 < C.rad x := C.rad_pos x hx
  have key : ∀ p ∈ V, ∀ y', y' ∉ C.chart x '' V →
      φ p ≤ L / C.rad x * dist (C.chart x p) y' := by
    intro p hp y' hy'
    by_contra hlt
    push Not at hlt
    set ρ := φ p / L with hρdef
    have hLρ : L * ρ = φ p := by rw [hρdef]; field_simp
    have hρ : 0 < ρ := by
      have : 0 ≤ L / C.rad x * dist (C.chart x p) y' := by positivity
      exact div_pos (lt_of_le_of_lt this hlt) hL
    have hball : ball p ρ ⊆ V := by
      intro q hq
      by_contra hqV
      have h1 := hφV p q hqV
      rw [mem_ball, dist_comm] at hq
      have : L * dist p q < L * ρ := mul_lt_mul_of_pos_left hq hL
      linarith
    have hsub := hopen x hx p ρ hρ (hball.trans hV)
    apply hy'
    have hy'b : y' ∈ ball (C.chart x p) (C.rad x * ρ) := by
      rw [mem_ball, dist_comm]
      have h2 : L / C.rad x * dist (C.chart x p) y' < L * ρ := by rw [hLρ]; exact hlt
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at h2
      nlinarith
    obtain ⟨q, hq, hqy⟩ := hsub hy'b
    exact ⟨q, hball hq, hqy⟩
  by_cases hy : y ∈ C.chart x '' V <;> by_cases hy' : y' ∈ C.chart x '' V
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨p', hp', rfl⟩ := hy'
    rw [chartExt_apply C hx hV hp, chartExt_apply C hx hV hp']
    calc |φ p - φ p'| ≤ L * dist p p' := hφ p p'
      _ ≤ L * ((C.rad x)⁻¹ * dist (C.chart x p) (C.chart x p')) := by
          gcongr; exact C.dist_le_chart x hx p (hV hp) p' (hV hp')
      _ = _ := by ring
  · obtain ⟨p, hp, rfl⟩ := hy
    rw [chartExt_apply C hx hV hp, chartExt_of_notMem C hy', sub_zero, abs_of_nonneg (hφ0 p)]
    exact key p hp y' hy'
  · obtain ⟨p', hp', rfl⟩ := hy'
    rw [chartExt_apply C hx hV hp', chartExt_of_notMem C hy, zero_sub, abs_neg,
      abs_of_nonneg (hφ0 _), dist_comm]
    exact key p' hp' y hy
  · rw [chartExt_of_notMem C hy, chartExt_of_notMem C hy']
    simp only [sub_zero, abs_zero]
    have := C.rad_pos x hx
    positivity

end chartExt

/-! ### The two cut-offs of a box -/

/-- Inner cut-off `min(l⁻¹ d(p, Âᶜ), 1)`. -/
def cutIn (A : Set (Coord du ds)) (l : ℝ) (p : Coord du ds) : ℝ := min (l⁻¹ * infDist p Aᶜ) 1

/-- Outer cut-off `max(1 - l⁻¹ d(p, Â), 0)`. -/
def cutOut (A : Set (Coord du ds)) (l : ℝ) (p : Coord du ds) : ℝ := max (1 - l⁻¹ * infDist p A) 0

/-- The `l`-neighbourhood of `Â`. -/
def nbhd (A : Set (Coord du ds)) (l : ℝ) : Set (Coord du ds) := {p | infDist p A < l}

theorem isOpen_nbhd (A : Set (Coord du ds)) (l : ℝ) : IsOpen (nbhd A l) :=
  isOpen_lt (continuous_infDist_pt _) continuous_const

theorem isOpen_boxSet (c : Coord du ds) (ξ r : ℝ) : IsOpen (boxSet c ξ r) :=
  (isOpen_chartCube _ _).prod (isOpen_chartCube _ _)

theorem dist_lt_of_mem_boxSet {c p : Coord du ds} {ξ r : ℝ}
    (hξ : 0 < ξ) (hrξ : r ≤ ξ) (hp : p ∈ boxSet c ξ r) : dist p c < ξ := by
  change max (dist p.1 c.1) (dist p.2 c.2) < ξ
  exact max_lt_iff.mpr ⟨chartCube_subset_ball _ hξ hp.1,
    chartCube_subset_ball _ hξ (chartCube_mono _ hrξ hp.2)⟩

theorem norm_lt_of_mem_boxSet {c p : Coord du ds} {ξ r : ℝ}
    (hξ : 0 < ξ) (hrξ : r ≤ ξ) (hp : p ∈ boxSet c ξ r) : ‖p‖ < ‖c‖ + ξ := by
  calc
    ‖p‖ ≤ ‖c‖ + ‖p - c‖ := by simpa only [add_sub_cancel] using norm_add_le c (p - c)
    _ < ‖c‖ + ξ := by
      rw [← dist_eq_norm]
      exact add_lt_add_right (dist_lt_of_mem_boxSet hξ hrξ hp) _

section cutoffs

variable (C : LyapunovCharts T μ lam δ du ds)

/-- **Lipschitz cut-offs of a box** `h_z(Â)`, `Â` open: an inner one `ψm ≤ 1_{h_z Â}`,
equal to `1` off the boundary layer, and an outer one `ψp ≥ 1_{h_z Â}`, supported in
`h_z(Â ∪ ∂_l Â)`, both `(l 𝔯(z))⁻¹`-Lipschitz. -/
theorem exists_cutoffs (hopen : ChartOpen C) {z : M} (hz : z ∈ C.reg)
    (A : Set (Coord du ds)) (hAo : IsOpen A) (hAne : A.Nonempty)
    (hA : A ⊆ ball 0 (C.rad z)) {l : ℝ} (hl : 0 < l) (hN : nbhd A l ⊆ ball 0 (C.rad z)) :
    ∃ ψm ψp : M → ℝ,
      (∀ y y', |ψm y - ψm y'| ≤ l⁻¹ / C.rad z * dist y y') ∧
      (∀ y y', |ψp y - ψp y'| ≤ l⁻¹ / C.rad z * dist y y') ∧
      (∀ y, 0 ≤ ψm y ∧ ψm y ≤ 1) ∧ (∀ y, 0 ≤ ψp y ∧ ψp y ≤ 1) ∧
      (∀ y, ψm y ≤ (C.chart z '' A).indicator 1 y) ∧
      (∀ y, (C.chart z '' A).indicator 1 y -
        (C.chart z '' boundaryLayer A l).indicator 1 y ≤ ψm y) ∧
      (∀ y, (C.chart z '' A).indicator 1 y ≤ ψp y) ∧
      (∀ y, ψp y ≤ (C.chart z '' A).indicator 1 y +
        (C.chart z '' boundaryLayer A l).indicator 1 y) := by
  have hli : 0 < l⁻¹ := inv_pos.mpr hl
  have hAN : A ⊆ nbhd A l := fun p hp => by
    show infDist p A < l; rw [infDist_zero_of_mem hp]; exact hl
  -- inner cut-off
  have hm0 : ∀ p, 0 ≤ cutIn A l p := fun p =>
    le_min (mul_nonneg hli.le infDist_nonneg) zero_le_one
  have hm1 : ∀ p, cutIn A l p ≤ 1 := fun p => min_le_right _ _
  have hmL : ∀ p q, |cutIn A l p - cutIn A l q| ≤ l⁻¹ * dist p q := by
    intro p q
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    refine max_le ?_ (by positivity)
    rw [← mul_sub, abs_mul, abs_of_pos hli]
    exact mul_le_mul_of_nonneg_left (abs_infDist_sub_le _ p q) hli.le
  have hmV : ∀ p q, q ∉ A → cutIn A l p ≤ l⁻¹ * dist p q := fun p q hq =>
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hq) hli.le)
  -- outer cut-off
  have hp0 : ∀ p, 0 ≤ cutOut A l p := fun p => le_max_right _ _
  have hp1 : ∀ p, cutOut A l p ≤ 1 := fun p =>
    max_le (by have := mul_nonneg hli.le (infDist_nonneg (x := p) (s := A)); linarith)
      zero_le_one
  have hpL : ∀ p q, |cutOut A l p - cutOut A l q| ≤ l⁻¹ * dist p q := by
    intro p q
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - l⁻¹ * infDist p A - (1 - l⁻¹ * infDist q A) =
      -(l⁻¹ * (infDist p A - infDist q A)) by ring, abs_neg, abs_mul, abs_of_pos hli]
    exact mul_le_mul_of_nonneg_left (abs_infDist_sub_le _ p q) hli.le
  have hpV : ∀ p q, q ∉ nbhd A l → cutOut A l p ≤ l⁻¹ * dist p q := by
    intro p q hq
    simp only [nbhd, mem_ofPred_eq, not_lt] at hq
    refine max_le ?_ (by positivity)
    have h1 := infDist_le_infDist_add_dist (x := q) (y := p) (s := A)
    rw [dist_comm] at h1
    have h2 : l⁻¹ * l ≤ l⁻¹ * (infDist p A + dist p q) :=
      mul_le_mul_of_nonneg_left (by linarith) hli.le
    rw [inv_mul_cancel₀ hl.ne'] at h2
    linarith
  refine ⟨chartExt C z A (cutIn A l), chartExt C z (nbhd A l) (cutOut A l),
    chartExt_lip C hopen hz hA hli hmL hmV hm0,
    chartExt_lip C hopen hz hN hli hpL hpV hp0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ C.chart z '' A
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [chartExt_apply C hz hA hp]; exact ⟨hm0 p, hm1 p⟩
    · rw [chartExt_of_notMem C hy]; exact ⟨le_rfl, zero_le_one⟩
  · intro y
    by_cases hy : y ∈ C.chart z '' nbhd A l
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [chartExt_apply C hz hN hp]; exact ⟨hp0 p, hp1 p⟩
    · rw [chartExt_of_notMem C hy]; exact ⟨le_rfl, zero_le_one⟩
  · intro y
    by_cases hy : y ∈ C.chart z '' A
    · rw [indicator_of_mem hy]
      obtain ⟨p, hp, rfl⟩ := hy
      rw [chartExt_apply C hz hA hp]; exact hm1 p
    · rw [chartExt_of_notMem C hy, indicator_of_notMem hy]
  · intro y
    by_cases hy : y ∈ C.chart z '' A
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [indicator_of_mem (mem_image_of_mem _ hp), chartExt_apply C hz hA hp]
      by_cases hpB : p ∈ boundaryLayer A l
      · rw [indicator_of_mem (mem_image_of_mem _ hpB)]
        simpa using hm0 p
      · -- `p` is at distance `≥ l` from the frontier, hence from `Aᶜ`
        have hfr : l ≤ infDist p (frontier A) := by
          simpa [boundaryLayer] using hpB
        have hfrne : (frontier A).Nonempty := by
          by_contra hne
          rw [not_nonempty_iff_eq_empty] at hne
          rw [hne, infDist_empty] at hfr
          linarith
        have hAc : (Aᶜ).Nonempty := by
          obtain ⟨w, hw⟩ := hfrne
          refine ⟨w, fun hwA => ?_⟩
          have := hAo.inter_frontier_eq
          exact (Set.eq_empty_iff_forall_notMem.mp this) w ⟨hwA, hw⟩
        have hd : l ≤ infDist p Aᶜ := by
          rw [le_infDist hAc]
          intro q hq
          obtain ⟨w, hw, hpw, -⟩ := exists_frontier_mem_segment A hp hq
          exact hfr.trans ((infDist_le_dist_of_mem hw).trans hpw)
        have : cutIn A l p = 1 := by
          refine min_eq_right ?_
          have := mul_le_mul_of_nonneg_left hd hli.le
          rwa [inv_mul_cancel₀ hl.ne'] at this
        rw [this]
        have h0 : 0 ≤ (C.chart z '' boundaryLayer A l).indicator (1 : M → ℝ) (C.chart z p) :=
          indicator_nonneg (fun _ _ => zero_le_one) _
        simp only [Pi.one_apply]
        linarith
    · rw [indicator_of_notMem hy]
      have h0 : 0 ≤ (C.chart z '' boundaryLayer A l).indicator (1 : M → ℝ) y :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases hy' : y ∈ C.chart z '' A
      · exact absurd hy' hy
      · rw [chartExt_of_notMem C hy]; linarith
  · intro y
    by_cases hy : y ∈ C.chart z '' A
    · rw [indicator_of_mem hy]
      obtain ⟨p, hp, rfl⟩ := hy
      rw [chartExt_apply C hz hN (hAN hp)]
      show (1 : ℝ) ≤ max (1 - l⁻¹ * infDist p A) 0
      rw [infDist_zero_of_mem hp, mul_zero, sub_zero]
      exact le_max_left _ _
    · rw [indicator_of_notMem hy]
      by_cases hy' : y ∈ C.chart z '' nbhd A l
      · obtain ⟨p, hp, rfl⟩ := hy'
        rw [chartExt_apply C hz hN hp]; exact hp0 p
      · rw [chartExt_of_notMem C hy']
  · intro y
    have h0 : 0 ≤ (C.chart z '' boundaryLayer A l).indicator (1 : M → ℝ) y :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have h0' : 0 ≤ (C.chart z '' A).indicator (1 : M → ℝ) y :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hy : y ∈ C.chart z '' nbhd A l
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [chartExt_apply C hz hN hp]
      by_cases hpA : p ∈ A
      · rw [indicator_of_mem (mem_image_of_mem _ hpA)]
        have := hp1 p
        simp only [Pi.one_apply]; linarith
      · -- `p ∉ A`, `d(p, A) < l`: `p` lies in the boundary layer
        have hpB : p ∈ boundaryLayer A l := by
          obtain ⟨q, hq, hpq⟩ := (infDist_lt_iff hAne).mp hp
          obtain ⟨w, hw, -, hwp⟩ := exists_frontier_mem_segment A hq hpA
          show infDist p (frontier A) < l
          calc infDist p (frontier A) ≤ dist p w := infDist_le_dist_of_mem hw
            _ = dist w p := dist_comm _ _
            _ ≤ dist q p := hwp
            _ = dist p q := dist_comm _ _
            _ < l := hpq
        rw [indicator_of_mem (mem_image_of_mem _ hpB)]
        have := hp1 p
        simp only [Pi.one_apply]; linarith
    · rw [chartExt_of_notMem C hy]; linarith

end cutoffs

/-! ### Integral bounds -/

section integrals

variable [BorelSpace M] [IsFiniteMeasure μ]

theorem measurable_of_lip {ψ : M → ℝ} {K : ℝ} (h : ∀ y y', |ψ y - ψ y'| ≤ K * dist y y') :
    Measurable ψ := by
  have : LipschitzWith K.toNNReal ψ := by
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    rw [Real.dist_eq]
    exact (h y y').trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) dist_nonneg)
  exact this.continuous.measurable

omit [MetricSpace M] [BorelSpace M] in
theorem integrable_of_bdd {ψ : M → ℝ} (hm : Measurable ψ) (hb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) :
    Integrable ψ μ :=
  (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]; exact (hb y).2)

theorem integral_lower {ψ : M → ℝ} (hm : Measurable ψ) (hb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    {B S : Set M} (hB : MeasurableSet B)
    (h : ∀ y, B.indicator 1 y - S.indicator 1 y ≤ ψ y) :
    μ.real B - μ.real S ≤ ∫ y, ψ y ∂μ := by
  set S' := toMeasurable μ S
  have hS' : MeasurableSet S' := measurableSet_toMeasurable μ S
  have hSS : S ⊆ S' := subset_toMeasurable μ S
  have hreal : μ.real S' = μ.real S := by
    simp only [measureReal_def, S', measure_toMeasurable]
  have hiB : Integrable (B.indicator (1 : M → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  have hiS : Integrable (S'.indicator (1 : M → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hS'
  rw [← hreal, ← integral_indicator_one hB, ← integral_indicator_one hS', ← integral_sub hiB hiS]
  refine integral_mono (hiB.sub hiS) (integrable_of_bdd hm hb) fun y => ?_
  have := h y
  have h2 : S.indicator (1 : M → ℝ) y ≤ S'.indicator 1 y :=
    indicator_le_indicator_of_subset hSS (fun _ => zero_le_one) y
  linarith

theorem integral_upper {ψ : M → ℝ} (hm : Measurable ψ) (hb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    {B S : Set M} (hB : MeasurableSet B)
    (h : ∀ y, ψ y ≤ B.indicator 1 y + S.indicator 1 y) :
    ∫ y, ψ y ∂μ ≤ μ.real B + μ.real S := by
  set S' := toMeasurable μ S
  have hS' : MeasurableSet S' := measurableSet_toMeasurable μ S
  have hSS : S ⊆ S' := subset_toMeasurable μ S
  have hreal : μ.real S' = μ.real S := by
    simp only [measureReal_def, S', measure_toMeasurable]
  have hiB : Integrable (B.indicator (1 : M → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  have hiS : Integrable (S'.indicator (1 : M → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hS'
  rw [← hreal, ← integral_indicator_one hB, ← integral_indicator_one hS', ← integral_add hiB hiS]
  refine integral_mono (integrable_of_bdd hm hb) (hiB.add hiS) fun y => ?_
  have := h y
  have h2 : S.indicator (1 : M → ℝ) y ≤ S'.indicator 1 y :=
    indicator_le_indicator_of_subset hSS (fun _ => zero_le_one) y
  linarith

/-- The integral of a lower or upper cutoff bounds the mass of a simultaneous visit. -/
private theorem integral_mul_bounds [IsProbabilityMeasure μ]
    {B B' : Set M} (hB : MeasurableSet B) (hB' : MeasurableSet B')
    {S : M → M} (hS : Measurable S)
    {f g : M → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    ((∀ y, f y ≤ B.indicator 1 y) → (∀ y, g y ≤ B'.indicator 1 y) →
        (∫ x, f x * g (S x) ∂μ) ≤ μ.real (B ∩ S ⁻¹' B')) ∧
    ((∀ y, B.indicator 1 y ≤ f y) → (∀ y, B'.indicator 1 y ≤ g y) →
        μ.real (B ∩ S ⁻¹' B') ≤ ∫ x, f x * g (S x) ∂μ) := by
  have hm : MeasurableSet (B ∩ S ⁻¹' B') := hB.inter (hB'.preimage hS)
  have hi : Integrable ((B ∩ S ⁻¹' B').indicator (1 : M → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hm
  have hfg : Integrable (fun x => f x * g (S x)) μ :=
    integrable_of_bdd (hf.mul (hg.comp hS)) fun x =>
      ⟨mul_nonneg (hf01 x).1 (hg01 (S x)).1,
        by simpa only [one_mul] using
          mul_le_mul (hf01 x).2 (hg01 (S x)).2 (hg01 (S x)).1 zero_le_one⟩
  have hprod (x : M) :
      (B ∩ S ⁻¹' B').indicator (1 : M → ℝ) x = B.indicator 1 x * B'.indicator 1 (S x) := by
    by_cases h : x ∈ B <;> by_cases h' : S x ∈ B' <;> simp [h, h', mem_preimage]
  rw [← integral_indicator_one hm]
  constructor
  · intro h h'
    refine integral_mono hfg hi fun x => ?_
    rw [hprod]
    exact mul_le_mul (h x) (h' (S x)) (hg01 (S x)).1 (indicator_nonneg (fun _ _ => zero_le_one) _)
  · intro h h'
    refine integral_mono hi hfg fun x => ?_
    rw [hprod]
    exact mul_le_mul (h x) (h' (S x)) (indicator_nonneg (fun _ _ => zero_le_one) _) (hf01 x).1

omit [MetricSpace M] [BorelSpace M] in
/-- Small multiplicative errors in both marginals and a bounded mixing error imply the
desired multiplicative comparison of the actual masses. -/
private theorem approxMul_of_real_errors
    {B B' A : Set M} {ε η mLowA mUpA mLowB mUpB : ℝ}
    (hε : 0 < ε) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 10) (hηε : 10 * η ≤ ε)
    (hlowA : (1 - η) * μ.real B ≤ mLowA) (hupA : mUpA ≤ (1 + η) * μ.real B)
    (hlowB : (1 - η) * μ.real B' ≤ mLowB) (hupB : mUpB ≤ (1 + η) * μ.real B')
    (hmUpB : 0 ≤ mUpB) (hmLowA : 0 ≤ mLowA)
    (hlow : mLowA * mLowB - η * (μ.real B * μ.real B') ≤ μ.real A)
    (hup : μ.real A ≤ mUpA * mUpB + η * (μ.real B * μ.real B')) :
    ApproxMul (1 + ε) (μ A) (μ B * μ B') := by
  have hB : 0 ≤ μ.real B := ENNReal.toReal_nonneg
  have hB' : 0 ≤ μ.real B' := ENNReal.toReal_nonneg
  have hpos : 0 ≤ μ.real B * μ.real B' := mul_nonneg hB hB'
  have hlow' : (1 - 3 * η) * (μ.real B * μ.real B') ≤ μ.real A := by
    have hm := mul_le_mul hlowA hlowB (mul_nonneg (by linarith) hB') hmLowA
    have hsq := mul_nonneg (sq_nonneg η) hpos
    linear_combination (norm := linarith) hlow + hm + hsq
  have hup' : μ.real A ≤ (1 + ε) * (μ.real B * μ.real B') := by
    have hm := mul_le_mul hupA hupB hmUpB (mul_nonneg (by linarith) hB)
    have hηsq : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη (show 0 ≤ 1 - η by linarith)]
    have hc := mul_le_mul_of_nonneg_right (show 3 * η + η ^ 2 ≤ ε by linarith) hpos
    linear_combination (norm := linarith) hup + hm + hc
  have hlow'' : μ.real B * μ.real B' ≤ (1 + ε) * μ.real A := by
    have he : 1 ≤ (1 + ε) * (1 - 3 * η) := by
      have he' := mul_le_mul_of_nonneg_right hηε (show 0 ≤ 1 - 3 * η by linarith)
      nlinarith [mul_nonneg hη (show 0 ≤ 1 / 10 - η by linarith)]
    calc
      μ.real B * μ.real B' ≤ ((1 + ε) * (1 - 3 * η)) * (μ.real B * μ.real B') := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right he hpos
      _ ≤ (1 + ε) * μ.real A := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hlow' (by linarith)
  have hcoef : 0 ≤ 1 + ε := by linarith
  have hreal (S : Set M) : ENNReal.ofReal (μ.real S) = μ S :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  constructor
  · have h := ENNReal.ofReal_le_ofReal hup'
    rwa [ENNReal.ofReal_mul hcoef, ENNReal.ofReal_mul hB, hreal, hreal, hreal] at h
  · have h := ENNReal.ofReal_le_ofReal hlow''
    rwa [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hcoef, hreal, hreal, hreal] at h

end integrals


/-- The observable cutoffs for a given box, with the normalized integral error. -/
private structure BoxCutoffs (μ : Measure M) (B : Set M) (η A : ℝ) where
  lower : M → ℝ
  upper : M → ℝ
  lower_measurable : Measurable lower
  upper_measurable : Measurable upper
  lower_bdd : ∀ y, 0 ≤ lower y ∧ lower y ≤ 1
  upper_bdd : ∀ y, 0 ≤ upper y ∧ upper y ≤ 1
  lower_le : ∀ y, lower y ≤ B.indicator 1 y
  le_upper : ∀ y, B.indicator 1 y ≤ upper y
  lower_norm : HolderNormLE 1 lower A
  upper_norm : HolderNormLE 1 upper A
  lower_integral : (1 - η) * μ.real B ≤ ∫ y, lower y ∂μ
  upper_integral : (∫ y, upper y ∂μ) ≤ (1 + η) * μ.real B

private theorem boxCutoffs [BorelSpace M] [IsProbabilityMeasure μ]
    (C : LyapunovCharts T μ lam δ du ds) (hopen : ChartOpen C)
    {τ η D γ l r ξ : ℝ} {B : BoxFamily M du ds}
    (hB : IsGoodBoxFamily C τ η D γ l r ξ B) (i : Fin B.N)
    (hτ : 0 < τ) (hη : 0 ≤ η) (hl : 0 < l) (hr : l < r) (hξ : r < ξ) (hξ1 : ξ < 1)
    (hscale : (2 * τ⁻¹ ^ 2 + 2) * ξ < τ) :
    Nonempty (BoxCutoffs μ (B.box C ξ r i) η ((1 + τ⁻¹) / l)) := by
  have hl1 : l ≤ 1 := (hr.trans (hξ.trans hξ1)).le
  have hξ0 : 0 < ξ := hl.trans (hr.trans hξ)
  have hr0 : 0 < r := hl.trans hr
  have hCtr := hB.center_mem i
  have hrad : 0 < C.rad (B.z i) := hτ.trans_le hCtr.2
  let A := B.hat ξ r i
  have hAopen : IsOpen A := isOpen_boxSet _ _ _
  have hAne : A.Nonempty := ⟨B.c i, mem_chartCube_self _ hξ0, mem_chartCube_self _ hr0⟩
  have hN : nbhd A l ⊆ ball 0 (C.rad (B.z i)) := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := (infDist_lt_iff hAne).mp hp
    have hqsize := norm_lt_of_mem_boxSet hξ0 hξ.le (show q ∈ boxSet (B.c i) ξ r from hq)
    have hpq' : ‖p - q‖ < l := by simpa only [dist_eq_norm] using hpq
    have hpq'' : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by
      simpa only [sub_add_cancel] using norm_add_le (p - q) q
    have hpτ : ‖p‖ < τ := by
      have hc := hB.norm_c_lt i
      linarith
    exact mem_ball_zero_iff.mpr (hpτ.trans_le hCtr.2)
  obtain ⟨f, g, hfL, hgL, hf01, hg01, hfle, hflow, hgle, hgup⟩ :=
    exists_cutoffs C hopen hCtr.1 A hAopen hAne (hB.hat_subset i) hl hN
  have hL0 : 0 ≤ l⁻¹ / C.rad (B.z i) := by positivity
  have hL : 1 + l⁻¹ / C.rad (B.z i) ≤ (1 + τ⁻¹) / l := by
    have hi := inv_anti₀ hτ hCtr.2
    rw [div_eq_mul_inv, div_eq_mul_inv (1 + τ⁻¹)]
    calc 1 + l⁻¹ * (C.rad (B.z i))⁻¹ ≤ l⁻¹ * l + l⁻¹ * τ⁻¹ := by
          rw [inv_mul_cancel₀ hl.ne']
          gcongr
      _ ≤ (1 + τ⁻¹) * l⁻¹ := by
        rw [← mul_add, mul_comm l⁻¹]
        gcongr
  have hnorm {u : M → ℝ} (hU : ∀ y, 0 ≤ u y ∧ u y ≤ 1)
      (hUl : ∀ y y', |u y - u y'| ≤ l⁻¹ / C.rad (B.z i) * dist y y') :
      HolderNormLE 1 u ((1 + τ⁻¹) / l) :=
    ⟨1, _, zero_le_one, hL0, hL, fun y => by simpa only [abs_of_nonneg (hU y).1] using (hU y).2,
      fun y y' => by simpa only [Real.rpow_one] using hUl y y'⟩
  have hmeasf := measurable_of_lip hfL
  have hmeasg := measurable_of_lip hgL
  have hbound := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) (hB.boundary i)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη] at hbound
  change μ.real (C.chart (B.z i) '' boundaryLayer A l) ≤ η * μ.real (B.box C ξ r i) at hbound
  refine ⟨⟨f, g, hmeasf, hmeasg, hf01, hg01, hfle, hgle, hnorm hf01 hfL, hnorm hg01 hgL,
    ?_, ?_⟩⟩
  · have hlower := integral_lower (μ := μ) hmeasf hf01 (hB.measurableSet_box i) hflow
    nlinarith only [hlower, hbound]
  · have hupper := integral_upper (μ := μ) hmeasg hg01 (hB.measurableSet_box i) hgup
    nlinarith only [hupper, hbound]

private theorem eventually_box_scales {γ : ℝ} {l r ξ : ℕ → ℝ} (h : BoxScales γ l r ξ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n in atTop, 0 < l n ∧ l n < r n ∧ r n < ξ n ∧ ξ n < 1 ∧
      (2 * τ⁻¹ ^ 2 + 2) * ξ n < τ := by
  obtain ⟨hpos, hξ, _, hlr, hrξ⟩ := h
  have hlr' := hlr.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hrξ' := hrξ.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hsmall := (hξ.const_mul (2 * τ⁻¹ ^ 2 + 2)).eventually_lt_const
    (show (2 * τ⁻¹ ^ 2 + 2) * 0 < τ by simpa using hτ)
  filter_upwards [hlr', hrξ', hξ.eventually_lt_const (show (0 : ℝ) < 1 by norm_num), hsmall]
    with n h₁ h₂ h₃ h₄
  exact ⟨(hpos n).1, by simpa using (div_lt_iff₀ (hpos n).2.1).mp h₁,
    by simpa using (div_lt_iff₀ (hpos n).2.2).mp h₂, h₃, h₄⟩

private theorem real_mass_lower [IsProbabilityMeasure μ]
    (C : LyapunovCharts T μ lam δ du ds) {τ η D γ l r ξ : ℝ}
    (hD : 0 ≤ D) (hξ : 0 ≤ ξ) {B : BoxFamily M du ds}
    (hB : IsGoodBoxFamily C τ η D γ l r ξ B) (i : Fin B.N) :
    D * ξ ^ (2 * (du + ds)) ≤ μ.real (B.box C ξ r i) := by
  have h := ENNReal.toReal_mono (measure_ne_top μ _) (hB.mass i)
  rwa [ENNReal.toReal_ofReal (mul_nonneg hD (pow_nonneg hξ _))] at h

/-- Mixing for exponentially small good boxes. The chart openness hypothesis makes
the Lipschitz cutoffs global. The factor from mixing is absorbed by the lower bounds
on the masses of both boxes. -/
theorem goodBoxes_mixing_with_chartOpen_at_precision [BorelSpace M]
    (T : M ≃ₜ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (β₀ C₀ : ℝ) (hEM : EMBound 1 T μ C₀ β₀)
    (lam δ : ℝ) (du ds : ℕ) (C : LyapunovCharts T μ lam δ du ds) (hopen : ChartOpen C)
    (γ ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1 / 10) (hηε : 10 * η ≤ ε)
    (l r ξ lb rb ξb : ℕ → ℝ) (hs : BoxScales γ l r ξ) (hsb : BoxScales γ lb rb ξb)
    (hmix : SmallO (fun n => Real.exp (-(β₀ * n)))
      (fun n => ξ n ^ (2 * (du + ds)) * ξb n ^ (2 * (du + ds)) * l n * lb n)) :
    ∀ τ > 0, ∀ D > 0, ∃ n₀ : ℕ, ∀ n > n₀, ∀ B Bb : BoxFamily M du ds,
      IsGoodBoxFamily C τ η D γ (l n) (r n) (ξ n) B →
      IsGoodBoxFamily C τ η D γ (lb n) (rb n) (ξb n) Bb →
      ∀ j i, ApproxMul (1 + ε) (μ (B.box C (ξ n) (r n) j ∩
          (⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i))
        (μ (B.box C (ξ n) (r n) j) * μ (Bb.box C (ξb n) (rb n) i)) := by
  intro τ hτ D hD
  let K := 1 + |C₀| * (1 + τ⁻¹) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hratio : 0 < η * D ^ 2 / K := by positivity
  have hev : ∀ᶠ n in atTop,
      (0 < l n ∧ l n < r n ∧ r n < ξ n ∧ ξ n < 1 ∧ (2 * τ⁻¹ ^ 2 + 2) * ξ n < τ) ∧
      (0 < lb n ∧ lb n < rb n ∧ rb n < ξb n ∧ ξb n < 1 ∧ (2 * τ⁻¹ ^ 2 + 2) * ξb n < τ) ∧
      Real.exp (-(β₀ * n)) /
        (ξ n ^ (2 * (du + ds)) * ξb n ^ (2 * (du + ds)) * l n * lb n) < η * D ^ 2 / K := by
    filter_upwards [eventually_box_scales hs hτ, eventually_box_scales hsb hτ,
      hmix.eventually_lt_const hratio] with n h h' h''
    exact ⟨h, h', h''⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨n₀, ?_⟩
  intro n hn B Bb hB hBb j i
  obtain ⟨⟨hl, hlr, hrξ, hξ1, hscale⟩, ⟨hlb, hlbr, hrbξ, hξb1, hscaleb⟩, hrat⟩ := hn₀ n hn.le
  let U := B.box C (ξ n) (r n) j
  let V := Bb.box C (ξb n) (rb n) i
  let A := (1 + τ⁻¹) / l n
  let A' := (1 + τ⁻¹) / lb n
  obtain ⟨F⟩ : Nonempty (BoxCutoffs μ U η A) :=
    boxCutoffs C hopen hB j hτ hη.le hl hlr hrξ hξ1 hscale
  obtain ⟨G⟩ : Nonempty (BoxCutoffs μ V η A') :=
    boxCutoffs C hopen hBb i hτ hη.le hlb hlbr hrbξ hξb1 hscaleb
  let b := ξ n ^ (2 * (du + ds)) * ξb n ^ (2 * (du + ds)) * l n * lb n
  have hξ : 0 < ξ n := hl.trans (hlr.trans hrξ)
  have hξb : 0 < ξb n := hlb.trans (hlbr.trans hrbξ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hprod : K * Real.exp (-(β₀ * n)) ≤
      η * ((D * ξ n ^ (2 * (du + ds))) * (D * ξb n ^ (2 * (du + ds)))) * (l n * lb n) := by
    calc
      K * Real.exp (-(β₀ * n)) ≤ K * ((η * D ^ 2 / K) * b) :=
        mul_le_mul_of_nonneg_left ((div_lt_iff₀ hb).mp hrat).le hK.le
      _ = _ := by dsimp [b]; field_simp [hK.ne']
  have hError : C₀ * Real.exp (-(β₀ * n)) * A * A' ≤ η * (μ.real U * μ.real V) := by
    calc
      C₀ * Real.exp (-(β₀ * n)) * A * A'
          ≤ |C₀| * Real.exp (-(β₀ * n)) * A * A' := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
          (by dsimp [A]; positivity)) (by dsimp [A']; positivity)
      _ = (|C₀| * (1 + τ⁻¹) ^ 2 * Real.exp (-(β₀ * n))) / (l n * lb n) := by
        dsimp [A, A']; ring
      _ ≤ (K * Real.exp (-(β₀ * n))) / (l n * lb n) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)
          (mul_nonneg hl.le hlb.le)
      _ ≤ η * ((D * ξ n ^ (2 * (du + ds))) * (D * ξb n ^ (2 * (du + ds)))) :=
        (div_le_iff₀ (mul_pos hl hlb)).2 hprod
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (real_mass_lower C hD.le hξ.le hB j) (real_mass_lower C hD.le hξb.le hBb i)
          (by positivity) ENNReal.toReal_nonneg) hη.le
  have hT : Measurable ((⇑T)^[n]) := T.continuous.measurable.iterate n
  have hU := hB.measurableSet_box j
  have hV := hBb.measurableSet_box i
  have hLowMass := (integral_mul_bounds (μ := μ) hU hV hT F.lower_measurable G.lower_measurable
    F.lower_bdd G.lower_bdd).1 F.lower_le G.lower_le
  have hUpMass := (integral_mul_bounds (μ := μ) hU hV hT F.upper_measurable G.upper_measurable
    F.upper_bdd G.upper_bdd).2 F.le_upper G.le_upper
  have hn1 : 1 ≤ n := by omega
  have hLow := hEM F.lower G.lower A A' F.lower_norm G.lower_norm n hn1
  have hUp := hEM F.upper G.upper A A' F.upper_norm G.upper_norm n hn1
  rw [neg_mul] at hLow hUp
  have hLowMix := abs_le.mp (hLow.trans hError)
  have hUpMix := abs_le.mp (hUp.trans hError)
  refine approxMul_of_real_errors (μ := μ) hε hη.le hη1 hηε F.lower_integral F.upper_integral
    G.lower_integral G.upper_integral (integral_nonneg fun y => (G.upper_bdd y).1)
    (integral_nonneg fun y => (F.lower_bdd y).1) ?_ ?_
  · linarith only [hLowMass, hLowMix.1]
  · linarith only [hUpMass, hUpMix.2]

/-- Mixing for two families of sufficiently accurate good boxes. -/
theorem goodBoxes_mixing_with_chartOpen [BorelSpace M]
    (T : M ≃ₜ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (β₀ C₀ : ℝ) (hEM : EMBound 1 T μ C₀ β₀)
    (lam δ : ℝ) (du ds : ℕ) (C : LyapunovCharts T μ lam δ du ds) (hopen : ChartOpen C)
    (γ ε : ℝ) (hε : 0 < ε)
    (l r ξ lb rb ξb : ℕ → ℝ) (hs : BoxScales γ l r ξ) (hsb : BoxScales γ lb rb ξb)
    (hmix : SmallO (fun n => Real.exp (-(β₀ * n)))
      (fun n => ξ n ^ (2 * (du + ds)) * ξb n ^ (2 * (du + ds)) * l n * lb n)) :
    ∃ η > 0, ∀ τ > 0, ∀ D > 0, ∃ n₀ : ℕ, ∀ n > n₀, ∀ B Bb : BoxFamily M du ds,
      IsGoodBoxFamily C τ η D γ (l n) (r n) (ξ n) B →
      IsGoodBoxFamily C τ η D γ (lb n) (rb n) (ξb n) Bb →
      ∀ j i, ApproxMul (1 + ε) (μ (B.box C (ξ n) (r n) j ∩
          (⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i))
        (μ (B.box C (ξ n) (r n) j) * μ (Bb.box C (ξb n) (rb n) i)) := by
  let η := min 1 ε / 10
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 / 10 := by dsimp [η]; linarith [min_le_left (1 : ℝ) ε]
  have hηε : 10 * η ≤ ε := by dsimp [η]; linarith [min_le_right (1 : ℝ) ε]
  exact ⟨η, hη, goodBoxes_mixing_with_chartOpen_at_precision T μ β₀ C₀ hEM lam δ du ds C hopen
    γ ε η hε hη hη1 hηε l r ξ lb rb ξb hs hsb hmix⟩

end GoodBoxesMixing

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I in
/-- The lower metric bound of a Riemannian Lyapunov chart controls the radius of its image. -/
theorem chartOpen_of_riemannian {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
    (C : LyapunovCharts T μ lam δ du ds) : GoodBoxesMixing.ChartOpen C := by
  intro x hx p ρ hρ hp
  have hrad := C.rad_pos x hx
  refine Manifold.ball_subset_image_of_le_dist (I := I) (C.chart x) hrad
    (hp.trans (C.ball_subset_source x hx)) ?_
  intro q hq
  have hd := C.dist_le_chart x hx q (hp hq) p (hp (mem_ball_self hρ))
  have hm := mul_le_mul_of_nonneg_left hd hrad.le
  rwa [← mul_assoc, mul_inv_cancel₀ hrad.ne', one_mul] at hm

include I in
/-- Maldonado's mixing estimate for two families of good boxes on a Riemannian manifold. -/
theorem goodBoxes_mixing [BorelSpace M]
    (T : M ≃ₜ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (β₀ C₀ : ℝ) (hEM : EMBound 1 T μ C₀ β₀)
    (lam δ : ℝ) (du ds : ℕ) (C : LyapunovCharts T μ lam δ du ds) (γ ε : ℝ) (hε : 0 < ε)
    (l r ξ lb rb ξb : ℕ → ℝ) (hs : BoxScales γ l r ξ) (hsb : BoxScales γ lb rb ξb)
    (hmix : SmallO (fun n => Real.exp (-(β₀ * n)))
      (fun n => ξ n ^ (2 * (du + ds)) * ξb n ^ (2 * (du + ds)) * l n * lb n)) :
    ∃ η > 0, ∀ τ > 0, ∀ D > 0, ∃ n₀ : ℕ, ∀ n > n₀, ∀ B Bb : BoxFamily M du ds,
      IsGoodBoxFamily C τ η D γ (l n) (r n) (ξ n) B →
      IsGoodBoxFamily C τ η D γ (lb n) (rb n) (ξb n) Bb →
      ∀ j i, ApproxMul (1 + ε) (μ (B.box C (ξ n) (r n) j ∩ (⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i))
        (μ (B.box C (ξ n) (r n) j) * μ (Bb.box C (ξb n) (rb n) i)) :=
  GoodBoxesMixing.goodBoxes_mixing_with_chartOpen T μ β₀ C₀ hEM lam δ du ds C
    (chartOpen_of_riemannian (I := I) C) γ ε hε l r ξ lb rb ξb hs hsb hmix

end Riemannian

end RenormalisationCLT.Pesin.Maldonado
