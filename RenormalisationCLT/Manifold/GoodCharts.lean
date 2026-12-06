import RenormalisationCLT.Manifold.RiemannianDistance

/-!
# Almost isometric charts

On a manifold with a continuous Riemannian metric, every point `c` has an extended chart
`φ = extChartAt I c` and a linear isomorphism `A : E ≃L[ℝ] E` such that, on a ball of the chart,
`A ∘ φ` distorts the Riemannian norms of tangent vectors by a factor at most `lam = 21/20`, in both
directions (`exists_goodChart`).  Consequences:

* `riemannianEDist_extChartAt_symm_le`: two points of the ball are at Riemannian distance at most
  `lam * ‖A (q' - q)‖`;
* `chartExt`: a smooth function on `E` supported (after composing with `A`) in a compact subset of
  the ball extends by zero to a smooth function on `M`, whose differential is bounded by `lam`
  times the bound on the Euclidean differential (`norm_mfderiv_chartExt_le`).
-/

open Set Filter Bundle Manifold Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace RenormalisationCLT.Manifold

/-- The distortion factor of the almost isometric charts. -/
def lam : ℝ := 21 / 20

lemma lam_pos : 0 < lam := by norm_num [lam]

lemma one_lt_lam : 1 < lam := by norm_num [lam]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The good-chart property of `(A, s)` at `c`. -/
structure IsGoodChart (c : M) (A : E ≃L[ℝ] E) (s : ℝ) : Prop where
  pos : 0 < s
  ball_subset : ball (extChartAt I c c) s ⊆ (extChartAt I c).target
  fwd : ∀ y ∈ (extChartAt I c).source, extChartAt I c y ∈ ball (extChartAt I c c) s →
    ∀ u : TangentSpace I y, ‖A (mfderiv I 𝓘(ℝ, E) (extChartAt I c) y u)‖ ≤ lam * ‖u‖
  bwd : ∀ q ∈ ball (extChartAt I c c) s, ∀ w : E,
    ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I c).symm (range I) q w‖ ≤ lam * ‖A w‖

set_option backward.isDefEq.respectTransparency false in
theorem exists_goodChart (c : M) :
    ∃ A : E ≃L[ℝ] E, ∃ s : ℝ, IsGoodChart (I := I) c A s := by
  let e := trivializationAt E (TangentSpace I) c
  have hc : c ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' c
  let T := TangentSpace I c
  let S : T ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ T).repr.trans (stdOrthonormalBasis ℝ E).repr.symm
  let A : E ≃L[ℝ] E := (e.continuousLinearEquivAt ℝ c hc).symm.trans S.toContinuousLinearEquiv
  have hA : ∀ w : E, ‖A w‖ = ‖e.symmL ℝ c w‖ := by
    intro w
    change ‖S ((e.continuousLinearEquivAt ℝ c hc).symm w)‖ = _
    rw [LinearIsometryEquiv.norm_map]
    rw [← Trivialization.symm_continuousLinearEquivAt_eq e hc]
  have P1 := eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) c one_lt_lam
  have P2 := eventually_norm_symmL_trivializationAt_comp_self_lt E (TangentSpace I) c one_lt_lam
  have P3 : ∀ᶠ y in 𝓝 c, y ∈ (chartAt H c).source := chart_source_mem_nhds H c
  have hN := P1.and (P2.and P3)
  have hnhds : 𝓝 c = 𝓝 ((extChartAt I c).symm (extChartAt I c c)) := by
    rw [extChartAt_to_inv]
  rw [hnhds] at hN
  have hN' := (continuousAt_extChartAt_symm c).tendsto.eventually hN
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1 (hN'.and (extChartAt_target_mem_nhds c))
  refine ⟨A, s, ⟨hs, fun q hq => (hball hq).2, ?_, ?_⟩⟩
  · intro y hy hyb u
    obtain ⟨hy1, -, hy3⟩ := (hball hyb).1
    rw [(extChartAt I c).left_inv hy] at hy1 hy3
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy3, hA]
    have := (e.symmL ℝ c ∘L e.continuousLinearMapAt ℝ y).le_opNorm u
    exact this.trans (mul_le_mul_of_nonneg_right hy1.le (norm_nonneg _))
  · intro q hq w
    have hq' := (hball hq).1
    have hqt := (hball hq).2
    set y := (extChartAt I c).symm q
    have hyq : extChartAt I c y = q := (extChartAt I c).right_inv hqt
    have := TangentBundle.symmL_trivializationAt (I := I) hq'.2.2
    rw [hyq] at this
    rw [← this, hA]
    have hw : w = e.continuousLinearMapAt ℝ c (e.symmL ℝ c w) :=
      (e.continuousLinearMapAt_symmL hc w).symm
    conv_lhs => rw [hw]
    have := (e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ c).le_opNorm (e.symmL ℝ c w)
    exact this.trans (mul_le_mul_of_nonneg_right hq'.2.1.le (norm_nonneg _))

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E]
  [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
/-- Two points of a good chart ball are at Riemannian distance at most `lam * ‖A (q' - q)‖`. -/
theorem riemannianEDist_extChartAt_symm_le {c : M} {A : E ≃L[ℝ] E} {s : ℝ}
    (hg : IsGoodChart (I := I) c A s) {q q' : E} (hq : q ∈ ball (extChartAt I c c) s)
    (hq' : q' ∈ ball (extChartAt I c c) s) :
    riemannianEDist I ((extChartAt I c).symm q) ((extChartAt I c).symm q') ≤
      ENNReal.ofReal (lam * ‖A (q' - q)‖) := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) q q'
  set γ := (extChartAt I c).symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' ball (extChartAt I c c) s := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η]
    exact (convex_ball _ _).segment_subset hq hq'
  have hηt : Icc 0 1 ⊆ ⇑η ⁻¹' (extChartAt I c).target :=
    hη.trans (preimage_mono hg.ball_subset)
  have η_smooth : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have : riemannianEDist I ((extChartAt I c).symm q) ((extChartAt I c).symm q') ≤
      pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm c).comp η_smooth hηt
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  apply this.trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1‖ₑ
      ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (lam * ‖A (q' - q)‖) := by
        apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
        have hcomp : mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t =
            (mfderivWithin 𝓘(ℝ, E) I (extChartAt I c).symm (range I) (η t)) ∘L
              (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) η (Icc 0 1) t) := by
          apply mfderivWithin_comp
          · exact mdifferentiableWithinAt_extChartAt_symm (hηt ht)
          · exact η_smooth.mdifferentiableOn one_ne_zero t ht
          · exact hηt.trans (preimage_mono (extChartAt_target_subset_range c))
          · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
            exact uniqueDiffOn_Icc zero_lt_one t ht
        have hd : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) η (Icc 0 1) t 1 = q' - q := by
          rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv
            (uniqueDiffOn_Icc zero_lt_one _ ht) (ContinuousAffineMap.differentiableAt _)]
          exact (show fderiv ℝ η t 1 = q' - q by simp [η])
        have happ : mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1 =
            mfderivWithin 𝓘(ℝ, E) I (extChartAt I c).symm (range I) (η t) (q' - q) := by
          rw [hcomp]
          exact congrArg (mfderivWithin 𝓘(ℝ, E) I (extChartAt I c).symm (range I) (η t)) hd
        rw [happ, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hg.bwd _ (hη ht) _)
    _ = ENNReal.ofReal (lam * ‖A (q' - q)‖) := by
        rw [setLIntegral_const, Real.volume_Icc]
        simp

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The point `A (φ q)` lies in the image ball. -/
lemma mem_ball_of_mem_ball_symm {c : M} {A : E ≃L[ℝ] E} {s : ℝ} (hs : 0 < s) {p : E}
    (hp : ‖p - A (extChartAt I c c)‖ < s / (‖(A.symm : E →L[ℝ] E)‖ + 1)) :
    A.symm p ∈ ball (extChartAt I c c) s := by
  rw [mem_ball, dist_eq_norm]
  have h1 : A.symm p - extChartAt I c c = A.symm (p - A (extChartAt I c c)) := by
    simp
  rw [h1]
  have hn : 0 ≤ ‖(A.symm : E →L[ℝ] E)‖ := norm_nonneg _
  calc ‖A.symm (p - A (extChartAt I c c))‖
      ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖p - A (extChartAt I c c)‖ :=
        (A.symm : E →L[ℝ] E).le_opNorm _
    _ ≤ (‖(A.symm : E →L[ℝ] E)‖ + 1) * ‖p - A (extChartAt I c c)‖ := by
        gcongr; linarith
    _ < (‖(A.symm : E →L[ℝ] E)‖ + 1) * (s / (‖(A.symm : E →L[ℝ] E)‖ + 1)) := by
        gcongr
    _ = s := by field_simp

/-! ### Extension by zero of chart functions -/

open scoped Classical in
/-- The function `y ↦ h (A (φ y))` on the chart source, extended by `0`. -/
def chartExt (I : ModelWithCorners ℝ E H) (c : M) (A : E ≃L[ℝ] E) (h : E → ℝ) : M → ℝ :=
  fun y => if y ∈ (extChartAt I c).source then h (A (extChartAt I c y)) else 0

section Ext

variable [T2Space M] {c : M} {A : E ≃L[ℝ] E} {s : ℝ} {h : E → ℝ} {Kset : Set E}

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Dichotomy: either `y` is in the good part of the chart, or the extension vanishes near `y`. -/
lemma chartExt_local (hball : ball (extChartAt I c c) s ⊆ (extChartAt I c).target)
    (hK : IsCompact Kset) (hKs : Kset ⊆ ball (extChartAt I c c) s)
    (hzero : ∀ q ∉ Kset, h (A q) = 0) (y : M) :
    (y ∈ (extChartAt I c).source ∧ extChartAt I c y ∈ ball (extChartAt I c c) s ∧
      chartExt I c A h =ᶠ[𝓝 y] fun y' => h (A (extChartAt I c y'))) ∨
    chartExt I c A h =ᶠ[𝓝 y] fun _ => 0 := by
  let Z := (extChartAt I c).symm '' Kset
  have hZc : IsCompact Z :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono (hKs.trans hball))
  have hZ : IsClosed Z := hZc.isClosed
  by_cases hyZ : y ∈ Z
  · left
    obtain ⟨q, hq, rfl⟩ := hyZ
    have hqt : q ∈ (extChartAt I c).target := hball (hKs hq)
    have hsrc : (extChartAt I c).symm q ∈ (extChartAt I c).source :=
      (extChartAt I c).map_target hqt
    refine ⟨hsrc, by rw [(extChartAt I c).right_inv hqt]; exact hKs hq, ?_⟩
    filter_upwards [extChartAt_source_mem_nhds' hsrc] with y' hy'
    simp only [chartExt, hy', ↓reduceIte]
  · right
    filter_upwards [hZ.isOpen_compl.mem_nhds hyZ] with y' hy'
    simp only [chartExt]
    split_ifs with hs'
    · apply hzero
      intro hK'
      exact hy' ⟨_, hK', (extChartAt I c).left_inv hs'⟩
    · rfl

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem chartExt_contMDiff [IsManifold I ∞ M] (hball : ball (extChartAt I c c) s ⊆ (extChartAt I c).target)
    (hh : ContDiff ℝ ∞ h) (hK : IsCompact Kset) (hKs : Kset ⊆ ball (extChartAt I c c) s)
    (hzero : ∀ q ∉ Kset, h (A q) = 0) :
    ContMDiff I 𝓘(ℝ) ∞ (chartExt I c A h) := by
  intro y
  rcases chartExt_local hball hK hKs hzero y with ⟨hy, _, hev⟩ | hev
  · apply ContMDiffAt.congr_of_eventuallyEq _ hev
    have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun p => h (A p)) :=
      (hh.comp (A : E →L[ℝ] E).contDiff).contMDiff
    exact h1.contMDiffAt.comp y (contMDiffAt_extChartAt' (by simpa using hy))
  · exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- The differential of the extension is bounded by `lam` times the bound for `h`. -/
theorem norm_mfderiv_chartExt_le (hg : IsGoodChart (I := I) c A s)
    (hh : ContDiff ℝ ∞ h) (hK : IsCompact Kset) (hKs : Kset ⊆ ball (extChartAt I c c) s)
    (hzero : ∀ q ∉ Kset, h (A q) = 0) {K : ℝ} (hK0 : 0 ≤ K)
    (hder : ∀ p, ‖fderiv ℝ h p‖ ≤ K) (y : M) :
    ‖mfderiv I 𝓘(ℝ) (chartExt I c A h) y‖ ≤ lam * K := by
  rcases chartExt_local hg.ball_subset hK hKs hzero y with ⟨hy, hyb, hev⟩ | hev
  · rw [hev.mfderiv_eq]
    have hdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun p => h (A p)) (extChartAt I c y) :=
      (hh.comp (A : E →L[ℝ] E).contDiff).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ)) y hdiff
      (mdifferentiableAt_extChartAt (by simpa using hy))
    have hfd : fderiv ℝ (fun p => h (A p)) (extChartAt I c y) =
        (fderiv ℝ h (A (extChartAt I c y))).comp (A : E →L[ℝ] E) :=
      (((hh.differentiable (by simp)) (A (extChartAt I c y))).hasFDerivAt.comp
        (extChartAt I c y) (A : E →L[ℝ] E).hasFDerivAt).fderiv
    change ‖mfderiv I 𝓘(ℝ) ((fun p => h (A p)) ∘ extChartAt I c) y‖ ≤ _
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := lam_pos; positivity) fun u => ?_
    have key : mfderiv I 𝓘(ℝ) ((fun p => h (A p)) ∘ extChartAt I c) y u =
        fderiv ℝ h (A (extChartAt I c y)) (A (mfderiv I 𝓘(ℝ, E) (extChartAt I c) y u)) := by
      rw [hcomp, mfderiv_eq_fderiv, hfd]
      rfl
    rw [key]
    refine (norm_tangentSpace_vectorSpace (F := ℝ)).trans_le ?_
    change ‖(fderiv ℝ h (A (extChartAt I c y)) (A (mfderiv I 𝓘(ℝ, E) (extChartAt I c) y u)) : ℝ)‖
      ≤ _
    calc ‖(fderiv ℝ h (A (extChartAt I c y))) (A (mfderiv I 𝓘(ℝ, E) (extChartAt I c) y u))‖
        ≤ ‖fderiv ℝ h (A (extChartAt I c y))‖ *
            ‖A (mfderiv I 𝓘(ℝ, E) (extChartAt I c) y u)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (lam * ‖u‖) := by
          gcongr
          · exact hder _
          · exact hg.fwd y hy hyb u
      _ = lam * K * ‖u‖ := by ring
  · rw [hev.mfderiv_eq, mfderiv_const]
    have := lam_pos
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    simp only [ContinuousLinearMap.comp_zero, zero_apply, norm_zero]
    positivity

end Ext

end RenormalisationCLT.Manifold
