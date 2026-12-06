import RenormalisationCLT.Pesin.Defs.Regularity

/-! Borel tangent coordinates with uniform norm bounds, for the derivative cocycle. -/

open Bundle Filter MeasureTheory Set
open scoped Bundle Topology ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Fiberwise linear coordinates on the tangent bundle, Borel in both directions. -/
structure BorelTangentCoordinates where
  equiv : (x : M) → TangentSpace I x ≃L[ℝ] E
  measurable_forward : @Measurable (TangentBundle I M) (M × E) (borel _) (borel _)
    (fun p => (p.proj, equiv p.proj p.2))
  measurable_inverse : @Measurable (M × E) (TangentBundle I M) (borel _) (borel _)
    (fun p => ⟨p.1, (equiv p.1).symm p.2⟩)
  bound : ℝ
  bound_pos : 0 < bound
  norm_equiv_le : ∀ x, ‖(equiv x : TangentSpace I x →L[ℝ] E)‖ ≤ bound
  norm_symm_le : ∀ x, ‖((equiv x).symm : E →L[ℝ] TangentSpace I x)‖ ≤ bound


set_option maxHeartbeats 1000000 in
/-- A measurable choice of a tangent trivialization from a countable family
gives Borel coordinates when the choices have a common norm bound. -/
def BorelTangentCoordinates.ofChartSelection [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (c : ι → M) (pick : M → ι) (hp : Measurable pick)
    (hBase : ∀ x, x ∈ (trivializationAt E (TangentSpace I) (c (pick x))).baseSet)
    (C : ℝ) (hC : 0 < C)
    (hBound : ∀ x, ‖(trivializationAt E (TangentSpace I) (c (pick x))).continuousLinearMapAt ℝ x‖ ≤ C ∧
      ‖(trivializationAt E (TangentSpace I) (c (pick x))).symmL ℝ x‖ ≤ C) :
    BorelTangentCoordinates I (M := M) := by
  classical
  let τ (i : ι) := trivializationAt E (TangentSpace I) (c i)
  let e (x : M) := (τ (pick x)).continuousLinearEquivAt ℝ x (hBase x)
  refine ⟨e, ?_, ?_, C, hC, ?_, ?_⟩
  · borelize (TangentBundle I M) (M × E)
    let g (i : ι) : TangentBundle I M → M × E :=
      (τ i).source.piecewise (τ i) (fun _ => (Classical.choice ‹Nonempty M›, 0))
    have hg (i : ι) : Measurable (g i) :=
      (τ i).continuousOn.measurable_piecewise continuous_const.continuousOn
        (τ i).open_source.measurableSet
    have hindex : Measurable (fun p : TangentBundle I M => pick p.proj) :=
      hp.comp (FiberBundle.continuous_proj E (TangentSpace I)).measurable
    have hgp : Measurable (fun p : TangentBundle I M => g (pick p.proj) p) := by
      intro S hS
      have hset : (fun p : TangentBundle I M => g (pick p.proj) p) ⁻¹' S =
          ⋃ i : ι, {p | pick p.proj = i} ∩ (g i) ⁻¹' S := by
        ext p
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h => ⟨pick p.proj, rfl, h⟩, fun ⟨i, hi, h⟩ => hi.symm ▸ h⟩
      rw [hset]
      exact MeasurableSet.iUnion fun i =>
        (hindex (measurableSet_singleton i)).inter (hg i hS)
    convert hgp using 1
    funext p
    have hs : p ∈ (τ (pick p.proj)).source := (τ (pick p.proj)).mem_source.mpr (hBase p.proj)
    rw [show g (pick p.proj) p = τ (pick p.proj) p from piecewise_eq_of_mem _ _ _ hs]
    exact ((τ (pick p.proj)).apply_eq_prod_continuousLinearEquivAt ℝ p.proj (hBase p.proj) p.2).symm
  · borelize (TangentBundle I M) (M × E)
    let g (i : ι) : M × E → TangentBundle I M :=
      (τ i).target.piecewise (τ i).toOpenPartialHomeomorph.symm
        (fun _ => ⟨Classical.choice ‹Nonempty M›, 0⟩)
    have hg (i : ι) : Measurable (g i) :=
      (τ i).toOpenPartialHomeomorph.continuousOn_symm.measurable_piecewise
        continuous_const.continuousOn (τ i).open_target.measurableSet
    have hindex : Measurable (fun p : M × E => pick p.1) := hp.comp continuous_fst.measurable
    have hgp : Measurable (fun p : M × E => g (pick p.1) p) := by
      intro S hS
      have hset : (fun p : M × E => g (pick p.1) p) ⁻¹' S =
          ⋃ i : ι, {p | pick p.1 = i} ∩ (g i) ⁻¹' S := by
        ext p
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h => ⟨pick p.1, rfl, h⟩, fun ⟨i, hi, h⟩ => hi.symm ▸ h⟩
      rw [hset]
      exact MeasurableSet.iUnion fun i =>
        (hindex (measurableSet_singleton i)).inter (hg i hS)
    convert hgp using 1
    funext p
    have hs : p ∈ (τ (pick p.1)).target := by
      rw [(τ (pick p.1)).target_eq]
      exact ⟨hBase p.1, mem_univ _⟩
    rw [show g (pick p.1) p = (τ (pick p.1)).toOpenPartialHomeomorph.symm p from
      piecewise_eq_of_mem _ _ _ hs]
    exact ((τ (pick p.1)).symm_apply_eq_mk_continuousLinearEquivAt_symm
      (R := ℝ) p.1 (hBase p.1) p.2).symm
  · intro x
    change ‖((τ (pick x)).continuousLinearEquivAt ℝ x _ : TangentSpace I x →L[ℝ] E)‖ ≤ _
    rw [Trivialization.coe_continuousLinearEquivAt_eq']
    exact (hBound x).1
  · intro x
    change ‖(((τ (pick x)).continuousLinearEquivAt ℝ x _).symm : E →L[ℝ] TangentSpace I x)‖ ≤ _
    rw [Trivialization.symm_continuousLinearEquivAt_eq']
    exact (hBound x).2

/-- A compact Riemannian manifold admits Borel tangent coordinates with both operator norms
bounded uniformly. Choose the first usable chart in an enumeration of a finite subcover. -/
theorem exists_borelTangentCoordinates [CompactSpace M] [Nonempty M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    Nonempty (BorelTangentCoordinates I (M := M)) := by
  classical
  let V := fun x : M => TangentSpace I x
  let τ := fun x : M => trivializationAt E V x
  have hlocal (x : M) :
      ∃ C > (0 : ℝ), ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ (τ x).baseSet ∧
        ∀ y ∈ U, ‖(τ x).continuousLinearMapAt ℝ y‖ ≤ C ∧ ‖(τ x).symmL ℝ y‖ ≤ C := by
    obtain ⟨C, hC, hCbound⟩ := eventually_norm_trivializationAt_lt E V x
    obtain ⟨D, hD, hDbound⟩ := eventually_norm_symmL_trivializationAt_lt E V x
    have hbase : ∀ᶠ y in 𝓝 x, y ∈ (τ x).baseSet :=
      (τ x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
    obtain ⟨U, hU, hUopen, hx⟩ := eventually_nhds_iff.mp (hbase.and (hCbound.and hDbound))
    refine ⟨max C D, hC.trans_le (le_max_left ..), U, hUopen, hx,
      (fun y hy => (hU y hy).1), fun y hy => ?_⟩
    exact ⟨(hU y hy).2.1.le.trans (le_max_left ..), (hU y hy).2.2.le.trans (le_max_right ..)⟩
  choose C hC U hU hx hbase hbound using hlocal
  obtain ⟨cover, hcover⟩ := finite_cover_nhds (fun x => (hU x).mem_nhds (hx x))
  have covers (x : M) : ∃ i : cover, x ∈ U i := by
    have hx' : x ∈ ⋃ y ∈ cover, U y := by rw [hcover]; exact mem_univ _
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx'
    exact ⟨⟨y, hy⟩, hxy⟩
  have : Nonempty (↥cover) := ⟨(covers (Classical.choice ‹Nonempty M›)).choose⟩
  obtain ⟨j, hj⟩ := exists_surjective_nat (↥cover)
  let center := fun n => (j n : M)
  have avail (x : M) : ∃ n, x ∈ U (center n) := by
    obtain ⟨i, hi⟩ := covers x
    obtain ⟨n, hn⟩ := hj i
    exact ⟨n, by simpa [center, hn]⟩
  let idx (x : M) := Nat.find (avail x)
  have hidx (x : M) : x ∈ U (center (idx x)) := Nat.find_spec (avail x)
  let bound := 1 + ∑ i ∈ cover, C i
  have hbound' (n : ℕ) : C (center n) ≤ bound :=
    (Finset.single_le_sum (f := C) (fun i _ => (hC i).le) (j n).property).trans (by
      dsimp [bound]; linarith)
  borelize M
  have hp : Measurable idx := measurable_find avail (fun n => (hU (center n)).measurableSet)
  have hb : 0 < bound := by
    have := Finset.sum_nonneg (s := cover) (f := C) (fun i _ => (hC i).le)
    dsimp [bound]
    linarith
  exact ⟨BorelTangentCoordinates.ofChartSelection I center idx hp (fun x => hbase _ (hidx x))
    bound hb (fun x => ⟨((hbound _ _ (hidx x)).1).trans (hbound' _),
      ((hbound _ _ (hidx x)).2).trans (hbound' _)⟩)⟩

namespace BorelTangentCoordinates

variable {I}

/-- The derivative in the chosen coordinates on the fibers over `x` and `f x`. -/
def derivative (e : BorelTangentCoordinates I (M := M)) (f : M → M) (x : M) : E →L[ℝ] E :=
  (e.equiv (f x) : TangentSpace I (f x) →L[ℝ] E).comp
    ((mfderiv I I f x).comp ((e.equiv x).symm : E →L[ℝ] TangentSpace I x))

theorem derivative_apply_coordinates (e : BorelTangentCoordinates I (M := M)) (f : M → M)
    (x : M) (v : TangentSpace I x) :
    e.derivative f x (e.equiv x v) = e.equiv (f x) (mfderiv I I f x v) := by
  simp [derivative]

theorem measurable_derivative_apply (e : BorelTangentCoordinates I (M := M)) {f : M → M}
    (hf : ContMDiff I I 1 f) (v : E) :
    @Measurable M E (borel _) (borel _) (fun x => e.derivative f x v) := by
  borelize M E (M × E) (TangentBundle I M)
  have hinput : Measurable (fun x : M => (x, v)) :=
    (continuous_id.prodMk continuous_const).measurable
  exact continuous_snd.measurable.comp (e.measurable_forward.comp
    ((hf.continuous_tangentMap le_rfl).measurable.comp (e.measurable_inverse.comp hinput)))

theorem norm_derivative_le (e : BorelTangentCoordinates I (M := M)) (f : M → M) (x : M) :
    ‖e.derivative f x‖ ≤ e.bound * ‖mfderiv I I f x‖ * e.bound := by
  unfold derivative
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (e.norm_equiv_le _) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    e.bound_pos.le
  exact mul_le_mul_of_nonneg_left (e.norm_symm_le _) (norm_nonneg _)

theorem derivative_comp (e : BorelTangentCoordinates I (M := M)) {f g : M → M}
    (x : M) (hf : MDifferentiableAt I I f x) (hg : MDifferentiableAt I I g (f x)) :
    e.derivative (g ∘ f) x = (e.derivative g (f x)).comp (e.derivative f x) := by
  ext v
  simp only [derivative, mfderiv_comp x hg hf, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- Uniformly bounded coordinate changes preserve normalized logarithmic growth rates. -/
theorem tendsto_log_norm_iff_of_bounded_equiv {V : ℕ → Type*} {W : Type*}
    [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : ∀ n, V n ≃L[ℝ] W) {C : ℝ} (hC : 0 < C)
    (hforward : ∀ n, ‖(e n : V n →L[ℝ] W)‖ ≤ C)
    (hinverse : ∀ n, ‖((e n).symm : W →L[ℝ] V n)‖ ≤ C)
    (v : ∀ n, V n) (hv : ∀ n, v n ≠ 0) (χ : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖e n (v n)‖) atTop (𝓝 χ) ↔
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖v n‖) atTop (𝓝 χ) := by
  have hdist (n : ℕ) : |Real.log ‖e n (v n)‖ - Real.log ‖v n‖| ≤ Real.log C := by
    have hn : 0 < ‖v n‖ := norm_pos_iff.mpr (hv n)
    have hn' : 0 < ‖e n (v n)‖ :=
      norm_pos_iff.mpr (fun he => hv n ((e n).injective (by simpa using he)))
    have hup : ‖e n (v n)‖ ≤ C * ‖v n‖ :=
      ((e n : V n →L[ℝ] W).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hforward n) hn.le)
    have hdown : ‖v n‖ ≤ C * ‖e n (v n)‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
        (((e n).symm : W →L[ℝ] V n).le_opNorm (e n (v n))).trans
          (mul_le_mul_of_nonneg_right (hinverse n) hn'.le)
    have hlogUp := Real.log_le_log hn' hup
    have hlogDown := Real.log_le_log hn hdown
    rw [Real.log_mul hC.ne' hn.ne'] at hlogUp
    rw [Real.log_mul hC.ne' hn'.ne'] at hlogDown
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let a := fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖e n (v n)‖
  let b := fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖v n‖
  have hzero : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log C) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log C)
  have hdiff : Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hzero
    dsimp only [a, b]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    exact mul_le_mul_of_nonneg_left (hdist n) (inv_nonneg.mpr (Nat.cast_nonneg n))
  change Tendsto a atTop (𝓝 χ) ↔ Tendsto b atTop (𝓝 χ)
  constructor
  · intro h
    have ht := h.sub hdiff
    rw [sub_zero] at ht
    exact ht.congr (fun n => by ring)
  · intro h
    have ht := h.add hdiff
    rw [add_zero] at ht
    exact ht.congr (fun n => by ring)

end BorelTangentCoordinates

end RenormalisationCLT.Pesin
