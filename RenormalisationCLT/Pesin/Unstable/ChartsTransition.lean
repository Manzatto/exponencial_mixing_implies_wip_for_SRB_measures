import RenormalisationCLT.Pesin.Unstable.ChartsHolder
import RenormalisationCLT.Pesin.Defs.Regularity

/-!
# A `C^{1+β}` map read in arbitrary extended charts

`IsC1PlusHolder I I β T` only says that the derivative of `T`, read in the *preferred* charts at
`y` and `T y`, is `β`-Hölder near `extChartAt I y y`.  Here we show that the same holds in *any*
pair of extended charts `(c, c')`, at every point of the domain of the representative

  `chartRep I T c c' = extChartAt I c' ∘ T ∘ (extChartAt I c).symm`

(chart transitions are `C^∞`, hence have locally Lipschitz derivatives; Hölder maps compose with
Lipschitz maps, and products of Hölder operator fields are Hölder).

Main results (boundaryless model):
* `isOpen_chartDom`, `contDiffOn_chartRep` : the representative is `C¹` on an open domain;
* `chartRep_eventuallyEq` : near `extChartAt I c y`, `chartRep c c' = τ₂ ∘ w_y ∘ τ₁` with
  `w_y = writtenInExtChartAt I I y T` and chart transitions `τ₁, τ₂`;
* `fderiv_chartRep_eq` : the chain rule at `extChartAt I c y`;
* `locHolderAt_fderiv_chartRep` : **the derivative of the representative is locally
  `β`-Hölder at every point of its domain**.
-/

open Set Filter Topology Metric Manifold
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `T` read in the extended charts at `c` (source) and `c'` (target). -/
def chartRep (T : M → M) (c c' : M) : E → E := extChartAt I c' ∘ T ∘ (extChartAt I c).symm

/-- The natural domain of `chartRep I T c c'`. -/
def chartDom (T : M → M) (c c' : M) : Set E :=
  (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (T ⁻¹' (extChartAt I c').source)

/-- The chart transition `extChartAt I c' ∘ (extChartAt I c).symm`. -/
def trans (c c' : M) : E → E := extChartAt I c' ∘ (extChartAt I c).symm

variable {I}

theorem chartRep_apply (T : M → M) (c c' : M) (a : E) :
    chartRep I T c c' a = extChartAt I c' (T ((extChartAt I c).symm a)) := rfl

variable [I.Boundaryless]

theorem isOpen_chartDom {T : M → M} (hT : Continuous T) (c c' : M) :
    IsOpen (chartDom I T c c') :=
  (hT.comp_continuousOn (continuousOn_extChartAt_symm c)).isOpen_inter_preimage
    (isOpen_extChartAt_target c) (isOpen_extChartAt_source c')

theorem isOpen_trans_source (c c' : M) :
    IsOpen ((extChartAt I c).symm ≫ extChartAt I c').source := by
  rw [PartialEquiv.trans_source]
  exact (continuousOn_extChartAt_symm c).isOpen_inter_preimage
    (isOpen_extChartAt_target c) (isOpen_extChartAt_source c')

theorem contDiffOn_chartRep [IsManifold I 1 M] {T : M → M} (hT : ContMDiff I I 1 T)
    (c c' : M) : ContDiffOn ℝ 1 (chartRep I T c c') (chartDom I T c c') :=
  (contMDiff_iff.1 hT).2 c c'

theorem contDiffAt_trans {n : WithTop ℕ∞} [IsManifold I n M] {c c' : M} {a : E}
    (ha : a ∈ ((extChartAt I c).symm ≫ extChartAt I c').source) :
    ContDiffAt ℝ n (trans I c c') a := by
  have h := contDiffWithinAt_ext_coord_change (n := n) (I := I) c' c ha
  rwa [I.range_eq_univ, contDiffWithinAt_univ] at h

theorem fderivWithin_range_eq {f : E → E} : fderivWithin ℝ f (range I) = fderiv ℝ f := by
  rw [I.range_eq_univ, fderivWithin_univ]

section Decomposition

variable {T : M → M} {c c' y : M}

theorem mem_trans_source (hy : y ∈ (extChartAt I c).source) :
    extChartAt I c y ∈ ((extChartAt I c).symm ≫ extChartAt I y).source := by
  rw [PartialEquiv.trans_source]
  refine ⟨(extChartAt I c).map_source hy, ?_⟩
  rw [mem_preimage, (extChartAt I c).left_inv hy]
  exact mem_extChartAt_source y

theorem mem_trans_source' {c' z : M} (hz : z ∈ (extChartAt I c').source) :
    extChartAt I z z ∈ ((extChartAt I z).symm ≫ extChartAt I c').source := by
  rw [PartialEquiv.trans_source]
  refine ⟨(extChartAt I z).map_source (mem_extChartAt_source z), ?_⟩
  rw [mem_preimage, extChartAt_to_inv]
  exact hz

/-- Near `extChartAt I c y`, the representative factors through the preferred charts at `y`
and `T y`. -/
theorem chartRep_eventuallyEq (hT : Continuous T) (hy : y ∈ (extChartAt I c).source)
    (_hTy : T y ∈ (extChartAt I c').source) :
    chartRep I T c c' =ᶠ[𝓝 (extChartAt I c y)]
      trans I (T y) c' ∘ writtenInExtChartAt I I y T ∘ trans I c y := by
  have ha : extChartAt I c y ∈ (extChartAt I c).target := (extChartAt I c).map_source hy
  have hcont : ContinuousAt (extChartAt I c).symm (extChartAt I c y) :=
    continuousAt_extChartAt_symm'' ha
  have h1 : ∀ᶠ a in 𝓝 (extChartAt I c y), (extChartAt I c).symm a ∈ (extChartAt I y).source := by
    refine hcont.preimage_mem_nhds ?_
    rw [(extChartAt I c).left_inv hy]
    exact extChartAt_source_mem_nhds y
  have h2 : ∀ᶠ a in 𝓝 (extChartAt I c y),
      T ((extChartAt I c).symm a) ∈ (extChartAt I (T y)).source := by
    refine (hT.continuousAt.comp hcont).preimage_mem_nhds ?_
    simp only [Function.comp_apply, (extChartAt I c).left_inv hy]
    exact extChartAt_source_mem_nhds (T y)
  filter_upwards [h1, h2] with a h1 h2
  simp only [chartRep, trans, writtenInExtChartAt, Function.comp_apply]
  rw [(extChartAt I y).left_inv h1, (extChartAt I (T y)).left_inv h2]

end Decomposition

section Holder

variable [IsManifold I ∞ M] {T : M → M} {β : ℝ}

theorem contDiffAt_writtenInExtChartAt (hT : ContMDiff I I 1 T) (y : M) :
    ContDiffAt ℝ 1 (writtenInExtChartAt I I y T) (extChartAt I y y) := by
  have hdom : extChartAt I y y ∈ chartDom I T y (T y) := by
    refine ⟨(extChartAt I y).map_source (mem_extChartAt_source y), ?_⟩
    simp only [mem_preimage, extChartAt_to_inv]
    exact mem_extChartAt_source (T y)
  have := (contDiffOn_chartRep hT y (T y)).contDiffAt
    ((isOpen_chartDom hT.continuous y (T y)).mem_nhds hdom)
  exact this

/-- **The derivative of `T` read in any pair of extended charts is locally `β`-Hölder.** -/
theorem locHolderAt_fderiv_chartRep (hT : Pesin.IsC1PlusHolder I I β T) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {c c' : M} {a : E} (ha : a ∈ chartDom I T c c') :
    LocHolderAt (fderiv ℝ (chartRep I T c c')) β a := by
  have hTc : Continuous T := hT.contMDiff.continuous
  set y := (extChartAt I c).symm a with hydef
  have hy : y ∈ (extChartAt I c).source := (extChartAt I c).map_target ha.1
  have hay : extChartAt I c y = a := (extChartAt I c).right_inv ha.1
  have hTy : T y ∈ (extChartAt I c').source := ha.2
  set w := writtenInExtChartAt I I y T
  set τ₁ := trans I c y
  set τ₂ := trans I (T y) c'
  -- the three factors are differentiable near the relevant points
  have hS₁ : ((extChartAt I c).symm ≫ extChartAt I y).source ∈ 𝓝 a := by
    rw [← hay]; exact (isOpen_trans_source c y).mem_nhds (mem_trans_source hy)
  have hτ₁a : τ₁ a = extChartAt I y y := by
    simp only [τ₁, trans, Function.comp_apply, ← hydef]
  have hDw : chartDom I T y (T y) ∈ 𝓝 (τ₁ a) := by
    rw [hτ₁a]
    refine (isOpen_chartDom hTc y (T y)).mem_nhds ⟨(extChartAt I y).map_source
      (mem_extChartAt_source y), ?_⟩
    simp only [mem_preimage, extChartAt_to_inv]
    exact mem_extChartAt_source (T y)
  have hwτ : w (τ₁ a) = extChartAt I (T y) (T y) := by
    rw [hτ₁a]; simp only [w, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hS₂ : ((extChartAt I (T y)).symm ≫ extChartAt I c').source ∈ 𝓝 (w (τ₁ a)) := by
    rw [hwτ]; exact (isOpen_trans_source (T y) c').mem_nhds (mem_trans_source' hTy)
  have hτ₁ : ∀ b ∈ ((extChartAt I c).symm ≫ extChartAt I y).source,
      ContDiffAt ℝ 2 τ₁ b := fun b hb => contDiffAt_trans hb
  have hτ₂ : ∀ b ∈ ((extChartAt I (T y)).symm ≫ extChartAt I c').source,
      ContDiffAt ℝ 2 τ₂ b := fun b hb => contDiffAt_trans hb
  have hw : ∀ b ∈ chartDom I T y (T y), ContDiffAt ℝ 1 w b := fun b hb =>
    (contDiffOn_chartRep hT.contMDiff y (T y)).contDiffAt
      ((isOpen_chartDom hTc y (T y)).mem_nhds hb)
  have hτ₁a' : ContDiffAt ℝ 2 τ₁ a := hτ₁ a (mem_of_mem_nhds hS₁)
  have hwa : ContDiffAt ℝ 1 w (τ₁ a) := hw _ (mem_of_mem_nhds hDw)
  have hτ₂a : ContDiffAt ℝ 2 τ₂ (w (τ₁ a)) := hτ₂ _ (mem_of_mem_nhds hS₂)
  -- the neighbourhood where the chain rule applies
  have hN : ∀ᶠ b in 𝓝 a, b ∈ ((extChartAt I c).symm ≫ extChartAt I y).source ∧
      τ₁ b ∈ chartDom I T y (T y) ∧
      w (τ₁ b) ∈ ((extChartAt I (T y)).symm ≫ extChartAt I c').source := by
    have hc1 : ContinuousAt τ₁ a := hτ₁a'.continuousAt
    have hc2 : ContinuousAt (w ∘ τ₁) a := hwa.continuousAt.comp hc1
    exact inter_mem hS₁ (inter_mem (hc1.preimage_mem_nhds hDw) (hc2.preimage_mem_nhds hS₂))
  have hchain : fderiv ℝ (τ₂ ∘ w ∘ τ₁) =ᶠ[𝓝 a]
      fun b => (fderiv ℝ τ₂ (w (τ₁ b))).comp ((fderiv ℝ w (τ₁ b)).comp (fderiv ℝ τ₁ b)) := by
    filter_upwards [hN] with b hb
    have d1 : DifferentiableAt ℝ τ₁ b := (hτ₁ b hb.1).differentiableAt (by norm_num)
    have d2 : DifferentiableAt ℝ w (τ₁ b) := (hw _ hb.2.1).differentiableAt (by norm_num)
    have d3 : DifferentiableAt ℝ τ₂ (w (τ₁ b)) := (hτ₂ _ hb.2.2).differentiableAt (by norm_num)
    exact (d3.hasFDerivAt.comp b (d2.hasFDerivAt.comp b d1.hasFDerivAt)).fderiv
  have hrep : fderiv ℝ (chartRep I T c c') =ᶠ[𝓝 a] fderiv ℝ (τ₂ ∘ w ∘ τ₁) := by
    have := (chartRep_eventuallyEq (c' := c') hTc hy hTy)
    rw [hay] at this
    exact this.fderiv
  refine LocHolderAt.congr ?_ (hrep.trans hchain).symm
  -- Hölder bounds for each factor
  have hwτ₁ : ContDiffAt ℝ 1 (w ∘ τ₁) a := hwa.comp a (hτ₁a'.of_le (by norm_num))
  obtain ⟨K₁, V₁, hV₁, hL₁⟩ := hwτ₁.exists_lipschitzOnWith
  obtain ⟨K₂, V₂, hV₂, hL₂⟩ := (hτ₁a'.of_le (by norm_num) : ContDiffAt ℝ 1 τ₁ a).exists_lipschitzOnWith
  have g₁ : LocHolderAt (fun b => fderiv ℝ τ₂ (w (τ₁ b))) β a := by
    have h0 : LocHolderAt (fderiv ℝ τ₂) β (w (τ₁ a)) :=
      LocHolderAt.of_contDiffAt (hτ₂a.fderiv_right (by norm_num)) hβ1
    exact h0.comp_lipschitz (h := w ∘ τ₁) hβ.le hwτ₁.continuousAt hV₁ hL₁
  have g₂ : LocHolderAt (fun b => fderiv ℝ w (τ₁ b)) β a := by
    obtain ⟨C, U, hU, hH⟩ := hT.2 y
    rw [I.range_eq_univ, nhdsWithin_univ] at hU
    simp only [I.range_eq_univ, fderivWithin_univ] at hH
    have h0 : LocHolderAt (fderiv ℝ w) β (τ₁ a) := by
      rw [hτ₁a]
      refine ⟨max C 0, le_max_right _ _, U, hU, fun x hx z hz => ?_⟩
      exact (hH x hx z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
    exact h0.comp_lipschitz (h := τ₁) hβ.le hτ₁a'.continuousAt hV₂ hL₂
  have g₃ : LocHolderAt (fderiv ℝ τ₁) β a :=
    LocHolderAt.of_contDiffAt (hτ₁a'.fderiv_right (by norm_num)) hβ1
  exact g₁.clm_comp hβ.le (g₂.clm_comp hβ.le g₃)

/-- The chain rule at a point: the derivative of a representative in two charts is
obtained by composing the derivative in the preferred charts with the two transitions. -/
theorem fderiv_chartRep_eq (hT : ContMDiff I I 1 T) {c c' y : M}
    (hy : y ∈ (extChartAt I c).source) (hTy : T y ∈ (extChartAt I c').source) :
    fderiv ℝ (chartRep I T c c') (extChartAt I c y) =
      (fderiv ℝ (trans I (T y) c') (extChartAt I (T y) (T y))).comp
        ((fderiv ℝ (writtenInExtChartAt I I y T) (extChartAt I y y)).comp
          (fderiv ℝ (trans I c y) (extChartAt I c y))) := by
  have hTc : Continuous T := hT.continuous
  rw [(chartRep_eventuallyEq (c' := c') hTc hy hTy).fderiv_eq]
  have hτ₁ : ContDiffAt ℝ 2 (trans I c y) (extChartAt I c y) := contDiffAt_trans (mem_trans_source hy)
  have hτ₁y : trans I c y (extChartAt I c y) = extChartAt I y y := by
    simp only [trans, Function.comp_apply, (extChartAt I c).left_inv hy]
  have hw : ContDiffAt ℝ 1 (writtenInExtChartAt I I y T) (extChartAt I y y) :=
    contDiffAt_writtenInExtChartAt hT y
  have hwy : writtenInExtChartAt I I y T (extChartAt I y y) = extChartAt I (T y) (T y) := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hτ₂ : ContDiffAt ℝ 2 (trans I (T y) c') (extChartAt I (T y) (T y)) :=
    contDiffAt_trans (mem_trans_source' hTy)
  have d1 := (hτ₁.differentiableAt (by norm_num)).hasFDerivAt
  have d2 := (hw.differentiableAt (by norm_num)).hasFDerivAt
  rw [← hτ₁y] at d2
  have d3 := (hτ₂.differentiableAt (by norm_num)).hasFDerivAt
  rw [← hwy, ← hτ₁y] at d3
  rw [(d3.comp (extChartAt I c y) (d2.comp (extChartAt I c y) d1)).fderiv, hτ₁y, hwy]

end Holder

end RenormalisationCLT.PesinUnstable.Charts
