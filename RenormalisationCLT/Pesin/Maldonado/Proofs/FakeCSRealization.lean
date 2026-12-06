import RenormalisationCLT.Pesin.Maldonado.ChartLemmas
import Mathlib.Topology.MetricSpace.Contracting

/-! Realizing the points of a connected pullback component in a single chart model. -/

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

/-- The foliation by affine translates of the centre-stable coordinate space. -/
def verticalGraphFoliation (du ds : ℕ) : CSGraphFoliation du ds where
  Φ y _ := y.1
  mem_self := fun _ => rfl
  eq_of_mem := fun _ _ h => congrArg (fun t : Eu du => fun _ : Eu ds => t) h
  contDiff := fun _ => contDiff_const

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {T : M ≃ₜ M} {μ : Measure M}
  {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)

/-- An unstable chart point at the end of an orbit segment remains unstable
when transported back by that segment. -/
theorem bwd_mem_chartUnstable_of_iterate {x : M} (n : ℕ) {q : Coord du ds}
    (hq : q ∈ C.chartUnstable ((⇑T)^[n] x)) :
    C.bwd ((⇑T)^[n] x) n q ∈ C.chartUnstable x := by
  let y := (⇑T)^[n] x
  let z := C.bwd y n q
  have hy : (⇑T.symm)^[n] y = x :=
    (show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n x
  have hz : C.fwd x n z = q := by
    have h := C.fwd_bwd y n q
    rw [hy] at h
    exact h
  obtain ⟨K, hK⟩ := hq
  refine ⟨K * Real.exp (-((lam / 2) * n)), fun k => ?_⟩
  have hEq := C.bwd_add_fwd x n k z
  rw [hz] at hEq
  rw [← hEq]
  exact (hK (n + k)).trans_eq (by
    rw [Nat.cast_add, mul_add, neg_add, Real.exp_add]
    ring)

/-- A vertical leaf of slope at most one half meets an unstable graph of
slope at most one within three times the norm of its label point. -/
theorem exists_unstable_graph_mem_csLeaf (F : CSGraphFoliation du ds)
    (hSlope : ∀ p b, ‖fderiv ℝ (F.Φ p) b‖ ≤ 1 / 2)
    (η : Eu du → Eu ds) (hη₀ : η 0 = 0) (hη : LipschitzWith 1 η)
    (v : Coord du ds) :
    ∃ a : Eu du, (a, η a) ∈ F.leaf v ∧ ‖(a, η a)‖ ≤ 3 * ‖v‖ := by
  have hφ : LipschitzWith (1 / 2 : ℝ≥0) (F.Φ v) :=
    lipschitzWith_of_nnNorm_fderiv_le ((F.contDiff v).differentiable one_ne_zero) (fun b =>
      NNReal.coe_le_coe.mp (by exact_mod_cast hSlope v b))
  let step := F.Φ v ∘ η
  have hStep : LipschitzWith (1 / 2 : ℝ≥0) step := by
    simpa only [mul_one] using hφ.comp hη
  have hContract : ContractingWith (1 / 2 : ℝ≥0) step := ⟨by norm_num, hStep⟩
  let a := ContractingWith.fixedPoint step hContract
  have hFixed : F.Φ v (η a) = a := hContract.fixedPoint_isFixedPt
  have hηa := hη.dist_le_mul a 0
  rw [NNReal.coe_one, one_mul, hη₀, dist_zero_right, dist_zero_right] at hηa
  refine ⟨a, hFixed.symm, ?_⟩
  change max ‖a‖ ‖η a‖ ≤ _
  rw [max_eq_left hηa]
  have hDiff := hφ.dist_le_mul (η a) v.2
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    hFixed, ← F.mem_self v] at hDiff
  have hFst : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hSnd : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  have h₁ := norm_sub_le_norm_sub_add_norm_sub a v.1 0
  rw [sub_zero, sub_zero] at h₁
  have h₂ := norm_sub_le (η a) v.2
  linarith

/-- A small endpoint on a nearly vertical leaf determines an unstable
reference point for a9. The resulting estimate applies to any other point
of the initial model leaf whose centre-stable coordinate is small. -/
theorem chart_realization_and_dist_of_small_endpoints_with_domains (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ → ∀ τ > 0, ∀ r ξ : ℕ → ℝ,
      SmallO r (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) →
      SmallO ξ (fun n => Real.exp (-(δ * n))) →
      ∃ N : ℕ, ∀ n > N, ∀ w ∈ C.pesinSet τ, ∀ F : CSGraphFoliation du ds,
      (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ 1 / 2) →
      (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ <
        δ / (Real.exp (-lam + Real.sqrt δ) * (1 - Real.exp (-lam + Real.sqrt δ)))) →
      ∀ p q : Coord du ds, q ∈ C.fakeLeaf w n F p →
      ‖p.2‖ < r n → ‖q.2‖ < r n → ‖C.fwd w n p‖ < ξ n → ∀ k ≤ n,
        C.chart ((⇑T)^[k] w) (C.fwd w k p) = (⇑T)^[k] (C.chart w p) ∧
        C.chart ((⇑T)^[k] w) (C.fwd w k q) = (⇑T)^[k] (C.chart w q) ∧
        dist ((⇑T)^[k] (C.chart w p)) ((⇑T)^[k] (C.chart w q)) ≤
          τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist (C.chart w p) (C.chart w q) ∧
        C.fwd w k p ∈ Metric.ball 0 (C.rad ((⇑T)^[k] w)) ∧
        C.fwd w k q ∈ Metric.ball 0 (C.rad ((⇑T)^[k] w)) := by
  obtain ⟨δ₁, hδ₁, hU⟩ := unstable_manifold_theorem (M := M) lam hlam
  obtain ⟨δ₂, hδ₂, hF⟩ := subexp_fakeLeaf_with_domains_proof (M := M) lam hlam K₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ T μ du ds C hK τ hτ r ξ hr hξ
  have hξ' : SmallO (fun n => 3 * ξ n) (fun n => Real.exp (-(δ * n))) := by
    unfold SmallO at hξ ⊢
    simpa only [mul_div_assoc, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3)).mul hξ
  obtain ⟨_, _, _, hG⟩ := hU δ ⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C
  obtain ⟨N, hN⟩ := hF δ ⟨hδ.1,hδ.2.trans_le (min_le_right _ _)⟩ T μ du ds C hK τ hτ r
    (fun n => 3 * ξ n) hr hξ'
  refine ⟨N, fun n hn w hw F hHalf hSmall p q hqp hp hq hp' k hk => ?_⟩
  let y := (⇑T)^[n] w
  obtain ⟨η, hη, hη₀, _, hηLip, _, _⟩ := hG y (C.iterate_mem_reg hw.1 n)
  obtain ⟨a, ha, hNorm⟩ := exists_unstable_graph_mem_csLeaf F hHalf η hη₀ hηLip (C.fwd w n p)
  let u : Coord du ds := (a, η a)
  have hu : u ∈ C.chartUnstable y := by rw [hη]; rfl
  let z := C.bwd y n u
  have hz : z ∈ C.chartUnstable w := bwd_mem_chartUnstable_of_iterate C n hu
  have hy : (⇑T.symm)^[n] y = w :=
    (show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n w
  have hEq : C.fwd w n z = u := by
    have h := C.fwd_bwd y n u
    rw [hy] at h
    exact h
  have hΦ : F.Φ (C.fwd w n z) = F.Φ (C.fwd w n p) := by
    rw [hEq]
    exact F.eq_of_mem _ _ ha
  have hmemP : p ∈ C.fakeLeaf w n F z := by
    change (C.fwd w n p).1 = F.Φ (C.fwd w n z) (C.fwd w n p).2
    rw [hΦ]
    exact F.mem_self _
  have hmemQ : q ∈ C.fakeLeaf w n F z := by
    change (C.fwd w n q).1 = F.Φ (C.fwd w n z) (C.fwd w n q).2
    rwa [hΦ]
  have hzBound : ‖C.fwd w n z‖ < 3 * ξ n := by
    rw [hEq]
    exact hNorm.trans_lt (mul_lt_mul_of_pos_left hp' (by norm_num))
  exact hN n hn w hw F hSmall z hz hzBound p hmemP q hmemQ hp hq k hk

/-- Realization and distance estimate without the chart-domain witnesses. -/
theorem chart_realization_and_dist_of_small_endpoints (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ → ∀ τ > 0, ∀ r ξ : ℕ → ℝ,
      SmallO r (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) →
      SmallO ξ (fun n => Real.exp (-(δ * n))) →
      ∃ N : ℕ, ∀ n > N, ∀ w ∈ C.pesinSet τ, ∀ F : CSGraphFoliation du ds,
      (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ 1 / 2) →
      (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ <
        δ / (Real.exp (-lam + Real.sqrt δ) * (1 - Real.exp (-lam + Real.sqrt δ)))) →
      ∀ p q : Coord du ds, q ∈ C.fakeLeaf w n F p →
      ‖p.2‖ < r n → ‖q.2‖ < r n → ‖C.fwd w n p‖ < ξ n → ∀ k ≤ n,
        C.chart ((⇑T)^[k] w) (C.fwd w k p) = (⇑T)^[k] (C.chart w p) ∧
        C.chart ((⇑T)^[k] w) (C.fwd w k q) = (⇑T)^[k] (C.chart w q) ∧
        dist ((⇑T)^[k] (C.chart w p)) ((⇑T)^[k] (C.chart w q)) ≤
          τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist (C.chart w p) (C.chart w q) := by
  obtain ⟨δ₀, hδ₀, h⟩ := chart_realization_and_dist_of_small_endpoints_with_domains (M := M) lam hlam K₀
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ T μ du ds C hK τ hτ r ξ hr hξ
  obtain ⟨N, hN⟩ := h δ hδ T μ du ds C hK τ hτ r ξ hr hξ
  refine ⟨N, ?_⟩
  intro n hn w hw F hHalf hSmall p q hLeaf hp hq hp' k hk
  have h := hN n hn w hw F hHalf hSmall p q hLeaf hp hq hp' k hk
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The vertical terminal foliation makes the small-endpoint criterion apply
to any point, without choosing a second point on its leaf. -/
theorem chart_fwd_eq_iterate_of_small_endpoints (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ → ∀ τ > 0, ∀ r ξ : ℕ → ℝ,
      SmallO r (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) →
      SmallO ξ (fun n => Real.exp (-(δ * n))) →
      ∃ N : ℕ, ∀ n > N, ∀ w ∈ C.pesinSet τ, ∀ p : Coord du ds,
      ‖p.2‖ < r n → ‖C.fwd w n p‖ < ξ n → ∀ k ≤ n,
        C.chart ((⇑T)^[k] w) (C.fwd w k p) = (⇑T)^[k] (C.chart w p) := by
  obtain ⟨δ₁, hδ₁, hF⟩ := chart_realization_and_dist_of_small_endpoints (M := M) lam hlam K₀
  refine ⟨min δ₁ (lam ^ 2), by positivity, ?_⟩
  intro δ hδ T μ du ds C hK τ hτ r ξ hr hξ
  have hRate : Real.exp (-lam + Real.sqrt δ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [(Real.sqrt_lt' hlam).2 (hδ.2.trans_le (min_le_right _ _))]
  obtain ⟨N, hN⟩ := hF δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C hK τ hτ r ξ hr hξ
  refine ⟨N, fun n hn w hw p hp hp' k hk => ?_⟩
  let F := verticalGraphFoliation du ds
  have hZero (y : Coord du ds) (b : Eu ds) : ‖fderiv ℝ (F.Φ y) b‖ = 0 := by
    change ‖fderiv ℝ (fun _ : Eu ds => y.1) b‖ = 0
    rw [fderiv_const_apply, norm_zero]
  have hHalf (y : Coord du ds) (b : Eu ds) : ‖fderiv ℝ (F.Φ y) b‖ ≤ 1 / 2 := by
    rw [hZero]
    norm_num
  have hSmall (y : Coord du ds) (b : Eu ds) : ‖fderiv ℝ (F.Φ y) b‖ <
      δ / (Real.exp (-lam + Real.sqrt δ) * (1 - Real.exp (-lam + Real.sqrt δ))) := by
    rw [hZero]
    exact div_pos hδ.1 (mul_pos (Real.exp_pos _) (sub_pos.mpr hRate))
  exact (hN n hn w hw F hHalf hSmall p p (F.mem_self _) hp hp hp' k hk).1

/-- Lift the endpoint criterion from individual model points to an entire
connected component. Equality on the closed model bound prevents the
component from crossing the frontier of the region where the model applies. -/
theorem chart_endpoint_eq_of_connectedComponent {w : M} (hw : w ∈ C.reg)
    {U : Set M} (hwU : w ∈ U) (n : ℕ) {r R : ℝ} (hR : 0 < R)
    (hSource : U ⊆ (C.chart w).target)
    (hStart : ∀ y ∈ U, ‖((C.chart w).symm y).2‖ < r)
    (hEnd : ∀ y ∈ U, ‖(C.chart ((⇑T)^[n] w)).symm ((⇑T)^[n] y)‖ < R)
    (hRoom : closedBall 0 R ⊆ (C.chart ((⇑T)^[n] w)).source)
    (hModel : ∀ p : Coord du ds, ‖p.2‖ < r → ‖C.fwd w n p‖ ≤ R →
      C.chart ((⇑T)^[n] w) (C.fwd w n p) = (⇑T)^[n] (C.chart w p)) :
    ∀ y ∈ connectedComponentIn U w,
      C.fwd w n ((C.chart w).symm y) = (C.chart ((⇑T)^[n] w)).symm ((⇑T)^[n] y) := by
  let c := C.chart w
  let c' := C.chart ((⇑T)^[n] w)
  let S := c.symm '' connectedComponentIn U w
  let V := {p : Coord du ds | ‖C.fwd w n p‖ < R}
  have hCaux (k : ℕ) : Continuous (C.fwd w k) := by
    induction k with
    | zero => exact continuous_id
    | succ k ih => exact (C.contDiff_fext _).continuous.comp ih
  have hC := hCaux n
  have hV : IsOpen V := isOpen_lt hC.norm continuous_const
  have hPre : IsPreconnected S :=
    isPreconnected_connectedComponentIn.image _ (c.continuousOn_symm.mono
      ((connectedComponentIn_subset _ _).trans hSource))
  have h₀ : (0 : Coord du ds) ∈ c.source :=
    C.ball_subset_source _ hw (mem_ball_self (C.rad_pos _ hw))
  have hbase : c.symm w = 0 := by
    rw [← C.chart_zero _ hw]
    exact c.left_inv h₀
  have hzero (k : ℕ) : C.fwd w k 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change C.fext ((⇑T)^[k] w) (C.fwd w k 0) = 0
      rw [ih, C.fext_zero]
  have hMeet : (S ∩ V).Nonempty := by
    refine ⟨c.symm w, mem_image_of_mem _ (mem_connectedComponentIn hwU), ?_⟩
    change ‖C.fwd w n (c.symm w)‖ < R
    rw [hbase, hzero n, norm_zero]
    exact hR
  have hClosed : closure V ⊆ {p | ‖C.fwd w n p‖ ≤ R} :=
    (isClosed_le hC.norm continuous_const).closure_subset_iff.mpr (fun p hp => show ‖C.fwd w n p‖ ≤ R from le_of_lt hp)
  have hCompare (y : M) (hy : y ∈ U) (hm : ‖C.fwd w n (c.symm y)‖ ≤ R) :
      C.fwd w n (c.symm y) = c'.symm ((⇑T)^[n] y) := by
    have h := hModel (c.symm y) (hStart y hy) hm
    rw [show C.chart w (c.symm y) = y from c.right_inv (hSource hy)] at h
    have hsrc : C.fwd w n (c.symm y) ∈ c'.source := hRoom (mem_closedBall_zero_iff.mpr hm)
    rw [← h]
    exact (c'.left_inv hsrc).symm
  have hWithin : S ⊆ V := IsPreconnected.subset_of_closure_inter_subset hPre hV hMeet (by
    rintro _ ⟨hp, ⟨y, hy, rfl⟩⟩
    have hyU := connectedComponentIn_subset U w hy
    have h := hCompare y hyU (hClosed hp)
    change ‖C.fwd w n (c.symm y)‖ < R
    rw [h]
    exact hEnd y hyU)
  intro y hy
  have hstrict : ‖C.fwd w n (c.symm y)‖ < R := hWithin (mem_image_of_mem _ hy)
  exact hCompare y (connectedComponentIn_subset U w hy) hstrict.le

end RenormalisationCLT.Pesin.Maldonado
