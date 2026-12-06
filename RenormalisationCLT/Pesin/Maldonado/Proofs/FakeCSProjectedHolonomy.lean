import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSHolonomy
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSProjectedJacobian
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSJacobian
import RenormalisationCLT.Pesin.Maldonado.Proofs.HolonomyJacBoundOn
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaques
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology ContDiff

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a component where both graphs meet the same terminal labels once,
the matching map is the local inverse of the second projection composed
with the first projection. Its derivatives are available at every point of
the open domain. -/
theorem exists_holonomy_of_projected_labels {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {p₁ p₂ : E → E} {D₁ D₂ : E → E ≃L[ℝ] E}
    (hP₁ : ∀ x ∈ U, HasStrictFDerivAt p₁ (D₁ x : E →L[ℝ] E) x)
    (hP₂ : ∀ y ∈ V, HasStrictFDerivAt p₂ (D₂ y : E →L[ℝ] E) y)
    (hp₁ : InjOn p₁ U) (hp₂ : InjOn p₂ V)
    (hRange : p₁ '' U = p₂ '' V) :
    ∃ h : E → E, BijOn h U V ∧ EqOn (p₂ ∘ h) p₁ U ∧
      ∀ x ∈ U, HasFDerivAt h ((D₂ (h x)).symm.toContinuousLinearMap ∘L
        (D₁ x).toContinuousLinearMap) x := by
  classical
  have hExists (x : E) (hx : x ∈ U) : ∃ y ∈ V, p₂ y = p₁ x := by
    rw [← Set.mem_image, ← hRange]
    exact mem_image_of_mem _ hx
  let h := fun x => if hx : x ∈ U then (hExists x hx).choose else 0
  have hMatch (x : E) (hx : x ∈ U) : h x ∈ V ∧ p₂ (h x) = p₁ x := by
    rw [show h x = (hExists x hx).choose from dite_eq_left hx]
    exact (hExists x hx).choose_spec
  refine ⟨h, ⟨fun x hx => (hMatch x hx).1, ?_, ?_⟩, fun x hx => (hMatch x hx).2, ?_⟩
  · intro x hx x' hx' he
    apply hp₁ hx hx'
    rw [← (hMatch x hx).2, ← (hMatch x' hx').2, he]
  · intro y hy
    have hy' := mem_image_of_mem p₂ hy
    rw [← hRange] at hy'
    obtain ⟨x, hx, hxy⟩ := hy'
    exact ⟨x, hx, hp₂ (hMatch x hx).1 hy ((hMatch x hx).2.trans hxy)⟩
  · intro x hx
    let y := h x
    obtain ⟨hy, hxy⟩ := hMatch x hx
    have h₂ := hP₂ y hy
    let g := h₂.localInverse p₂ (D₂ y) y
    have h₁ := hP₁ x hx
    have h₁lim : Tendsto p₁ (𝓝 x) (𝓝 (p₂ y)) := by
      rw [hxy]
      exact h₁.continuousAt
    have hRight : ∀ᶠ a in 𝓝 x, p₂ (g (p₁ a)) = p₁ a :=
      h₁lim.eventually h₂.eventually_right_inverse
    have hInto : ∀ᶠ a in 𝓝 x, g (p₁ a) ∈ V :=
      (h₂.localInverse_tendsto.comp h₁lim).eventually (hV.mem_nhds hy)
    have hEq : (g ∘ p₁) =ᶠ[𝓝 x] h := by
      filter_upwards [hU.mem_nhds hx, hRight, hInto] with a ha hr hv
      exact hp₂ hv (hMatch a ha).1 (hr.trans (hMatch a ha).2.symm)
    have hinv := h₂.to_localInverse.hasFDerivAt
    have hinv' : HasFDerivAt g ((D₂ y).symm : E →L[ℝ] E) (p₁ x) := by
      rw [← hxy]
      exact hinv
    exact (hinv'.comp x h₁.hasFDerivAt).congr_of_eventuallyEq hEq.symm

/-- The integrable (F2) estimate on one component, built directly from the
projected maps and the comparison of their log Jacobians. -/
theorem exists_approxMul_holonomy_of_same_projected_range [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {p₁ p₂ : E → E} {D₁ D₂ : E → E ≃L[ℝ] E}
    (hP₁ : ∀ x ∈ U, HasStrictFDerivAt p₁ (D₁ x : E →L[ℝ] E) x)
    (hP₂ : ∀ y ∈ V, HasStrictFDerivAt p₂ (D₂ y : E →L[ℝ] E) y)
    (hp₁ : InjOn p₁ U) (hp₂ : InjOn p₂ V)
    (hRange : p₁ '' U = p₂ '' V) {a : ℝ} (ha : 0 < a)
    (hDist : ∀ x ∈ U, ∀ y ∈ V, p₁ x = p₂ y →
      |Real.log (|LinearMap.det (D₁ x : E →ₗ[ℝ] E)|) -
        Real.log (|LinearMap.det (D₂ y : E →ₗ[ℝ] E)|)| ≤ Real.log a) :
    ∃ h : E → E, BijOn h U V ∧ EqOn (p₂ ∘ h) p₁ U ∧
      ContinuousOn h U ∧
      ∀ S ⊆ U, MeasurableSet S → ApproxMul a (μ S) (μ (h '' S)) := by
  obtain ⟨h, hBij, hEq, hDer⟩ := exists_holonomy_of_projected_labels hU hV hP₁ hP₂ hp₁ hp₂ hRange
  refine ⟨h, hBij, hEq, fun x hx => (hDer x hx).continuousAt.continuousWithinAt, ?_⟩
  intro S hS hSm
  have hDet (L : E ≃L[ℝ] E) : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 :=
    L.toLinearEquiv.isUnit_det'.ne_zero
  apply approxMul_holonomy_of_projected_log_det_bounds μ hSm
    (fun x hx => (hP₁ x (hS hx)).hasFDerivAt)
    (fun x hx => (hP₂ (h x) (hBij.mapsTo (hS hx))).hasFDerivAt)
    (fun x hx => hDer x (hS hx)) (hBij.injOn.mono hS)
  · intro x hx
    filter_upwards [hU.mem_nhds (hS hx)] with y hy
    exact hEq hy
  · exact fun x _ => hDet (D₁ x)
  · exact fun x _ => hDet (D₂ (h x))
  · exact ha
  · exact fun x hx => hDist x (hS hx) (h x) (hBij.mapsTo (hS hx)) (hEq (hS hx)).symm

/-- The component comparisons combine to give one bound on the global
holonomy image. Source and target domains are disjoint open pieces of the
two graphs, indexed by the pullback components. -/
theorem approxMul_projected_holonomy_of_countable_components
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] {ι : Type*} [Countable ι]
    (μ : Measure E) [IsAddHaarMeasure μ]
    (U V : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hUdisj : Pairwise (Function.onFun Disjoint U)) (hVdisj : Pairwise (Function.onFun Disjoint V))
    (p₁ p₂ : ι → E → E) (D₁ D₂ : ι → E → E ≃L[ℝ] E)
    (hP₁ : ∀ i x, x ∈ U i → HasStrictFDerivAt (p₁ i) (D₁ i x : E →L[ℝ] E) x)
    (hP₂ : ∀ i y, y ∈ V i → HasStrictFDerivAt (p₂ i) (D₂ i y : E →L[ℝ] E) y)
    (hp₁ : ∀ i, InjOn (p₁ i) (U i)) (hp₂ : ∀ i, InjOn (p₂ i) (V i))
    (hRange : ∀ i, p₁ i '' U i = p₂ i '' V i) {a : ℝ} (ha : 0 < a)
    (hDist : ∀ i x, x ∈ U i → ∀ y ∈ V i, p₁ i x = p₂ i y →
      |Real.log (|LinearMap.det (D₁ i x : E →ₗ[ℝ] E)|) -
        Real.log (|LinearMap.det (D₂ i y : E →ₗ[ℝ] E)|)| ≤ Real.log a) :
    ∀ S ⊆ ⋃ i, U i, MeasurableSet S →
      ApproxMul a (μ S) (μ {y | ∃ x ∈ S, ∃ i, x ∈ U i ∧ y ∈ V i ∧ p₁ i x = p₂ i y}) := by
  classical
  intro S hSU hS
  choose h hBij hEq hCont hCompare using fun i =>
    exists_approxMul_holonomy_of_same_projected_range μ (hU i) (hV i)
      (hP₁ i) (hP₂ i) (hp₁ i) (hp₂ i) (hRange i) ha (hDist i)
  let F (i : ι) := S ∩ U i
  let G (i : ι) := h i '' F i
  have hF (i : ι) : MeasurableSet (F i) := hS.inter (hU i).measurableSet
  have hV' (i : ι) : G i ⊆ V i := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hBij i).mapsTo hx.2
  have hG (i : ι) : MeasurableSet (G i) := by
    let := (hU i).measurableSet.standardBorel
    let g : U i → E := fun x => h i x
    have hM : Measurable g := (continuousOn_iff_continuous_domRestrict.mp (hCont i)).measurable
    have hI : Function.Injective g := fun x y he =>
      Subtype.ext ((hBij i).injOn x.2 y.2 he)
    have he : G i = g '' (Subtype.val ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy.2⟩, hy.1, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, ⟨hy, y.2⟩, rfl⟩
    rw [he]
    exact (hM.measurableEmbedding hI).measurableSet_image.mpr (measurable_subtype_coe hS)
  have hSource : S = ⋃ i, F i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hSU hx)
      exact mem_iUnion.mpr ⟨i, hx, hi⟩
    · rintro hx
      obtain ⟨_, h⟩ := mem_iUnion.mp hx
      exact h.1
  have hTarget : {y | ∃ x ∈ S, ∃ i, x ∈ U i ∧ y ∈ V i ∧ p₁ i x = p₂ i y} = ⋃ i, G i := by
    ext y
    constructor
    · rintro ⟨x, hx, i, hxi, hyi, he⟩
      exact mem_iUnion.mpr ⟨i, x, ⟨hx, hxi⟩,
        (hp₂ i) ((hBij i).mapsTo hxi) hyi ((hEq i hxi).trans he)⟩
    · intro hy
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, hx.1, i, hx.2, (hBij i).mapsTo hx.2, (hEq i hx.2).symm⟩
  have hFdisj : Pairwise (Function.onFun Disjoint F) :=
    fun _ _ hij => Disjoint.mono inter_subset_right inter_subset_right (hUdisj hij)
  have hGdisj : Pairwise (Function.onFun Disjoint G) :=
    fun i j hij => Disjoint.mono (hV' i) (hV' j) (hVdisj hij)
  rw [hTarget, hSource, measure_iUnion hFdisj hF, measure_iUnion hGdisj hG]
  constructor
  · rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i => (hCompare i (F i) inter_subset_right (hF i)).1
  · rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i => (hCompare i (F i) inter_subset_right (hF i)).2

section ReferenceChart

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- The unstable coordinate of a horizontal graph point after passing
through the reference charts of one pullback component. -/
def projectedOrbitLabel (x : M) (n : ℕ)
    (A B : Coord du ds →L[ℝ] Coord du ds) (a b : Coord du ds) (η : Eu du → Eu ds)
    (u : Eu du) : Eu du :=
  (B (C.fwd x n (A (u, η u) + a)) + b).1

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 900000 in
/-- The terminal coordinate map has an invertible derivative. Its log
Jacobian differs from the projected derivative in the reference charts
only by the two affine transition errors. -/
theorem exists_strictFDerivAt_projectedOrbitLabel
    {x : M} (hx : x ∈ C.reg) (n : ℕ)
    {A B : Coord du ds →L[ℝ] Coord du ds} (a b : Coord du ds) {ea eb : ℝ}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ ea)
    (hB : ‖B - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ eb)
    (hea : ea ≤ 1 / 4) (heb : eb ≤ 1 / 2)
    {η : Eu du → Eu ds} (hη : ContDiff ℝ 1 η) (u : Eu du)
    (hSlope : ‖fderiv ℝ η u‖ ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hGap : Real.exp δ + δ ≤ Real.exp (lam - δ) - δ) :
    let z := A (u, η u) + a
    ∃ (D : Eu du ≃L[ℝ] Eu du) (L₀ : Eu du →L[ℝ] Eu ds), ‖L₀‖ ≤ 1 ∧
      HasStrictFDerivAt (projectedOrbitLabel C x n A B a b η) (D : Eu du →L[ℝ] Eu du) u ∧
      |Real.log (|LinearMap.det (D : Eu du →ₗ[ℝ] Eu du)|) -
          Real.log (projJac (fderiv ℝ (C.fwd x n) z) L₀)| ≤ 2 * du * (ea + eb) := by
  let z := A (u, η u) + a
  let L := fderiv ℝ η u
  let F := fderiv ℝ (C.fwd x n) z
  let π := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)
  let P := π ∘L B ∘L F ∘L A ∘L graphCLM L
  have hF (n : ℕ) : ContDiff ℝ 1 (C.fwd x n) := by
    induction n with
    | zero => exact contDiff_id
    | succ n ih => exact (C.contDiff_fext _).comp ih
  have hGraph := (hasFDerivAt_id u).prodMk (hη.differentiable (by norm_num) u).hasFDerivAt
  have hu₀ : HasFDerivAt (fun v : Eu du => A (v, η v) + a) (A ∘L graphCLM L) u :=
    (A.hasFDerivAt.comp u hGraph).add_const a
  have hu₁ := ((hF n).differentiable (by norm_num) z).hasFDerivAt.comp u hu₀
  have hu₂ := (B.hasFDerivAt.comp u hu₁).add_const b
  have hDer : HasFDerivAt (projectedOrbitLabel C x n A B a b η) P u :=
    π.hasFDerivAt.comp u hu₂
  obtain ⟨L₀, hL₀, _, hPos, hClose⟩ :=
    projJac_composed_affine_bound C hx z n hA hB hea heb L hSlope hδ hGap
  have hPdet : |LinearMap.det (P : Eu du →ₗ[ℝ] Eu du)| = projJac (B ∘L F ∘L A) L := rfl
  have hUnit : IsUnit (LinearMap.det (P : Eu du →ₗ[ℝ] Eu du)) :=
    isUnit_iff_ne_zero.mpr (abs_pos.mp (hPdet ▸ hPos))
  let D := (LinearMap.equivOfIsUnitDet hUnit).toContinuousLinearEquiv
  have hD : (D : Eu du →L[ℝ] Eu du) = P := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.equivOfIsUnitDet_apply hUnit v
  have hSmooth : ContDiff ℝ 1 (projectedOrbitLabel C x n A B a b η) := by
    have h₀ : ContDiff ℝ 1 (fun v : Eu du => A (v, η v) + a) :=
      (A.contDiff.comp (contDiff_id.prodMk hη)).add contDiff_const
    have h₁ := (B.contDiff.comp ((hF n).comp h₀)).add (contDiff_const (c := b))
    exact π.contDiff.comp h₁
  refine ⟨D, L₀, hL₀, ?_, ?_⟩
  · rw [hD, ← hDer.fderiv]
    exact hSmooth.contDiffAt.hasStrictFDerivAt_fderiv (by norm_num)
  · change |Real.log (|LinearMap.det ((D : Eu du →L[ℝ] Eu du) : Eu du →ₗ[ℝ] Eu du)|) -
        Real.log (projJac F L₀)| ≤ _
    rwa [hD, hPdet]

/-- The projected-coordinate distortion along a fake centre-stable leaf.
The hypotheses distinguish the affine chart errors from the common
subexponential bound on separation along the model orbit. -/
theorem exists_projectedOrbit_deriv_distortion (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      ∀ x ∈ C.reg, ∀ n, ∀ {A B : Coord du ds →L[ℝ] Coord du ds} {ea eb : ℝ},
      ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ ea →
      ‖B - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ eb →
      ea ≤ 1 / 4 → eb ≤ 1 / 2 → ∀ a b : Coord du ds,
      ∀ η₁ η₂ : Eu du → Eu ds, ContDiff ℝ 1 η₁ → ContDiff ℝ 1 η₂ →
      ∀ U V : Set (Eu du),
      (∀ u ∈ U, ‖fderiv ℝ η₁ u‖ ≤ 1 / 2) → (∀ v ∈ V, ‖fderiv ℝ η₂ v‖ ≤ 1 / 2) →
      ∀ {K r c : ℝ}, 0 ≤ K → 0 ≤ r → 0 < c →
      (∀ u ∈ U, ∀ v ∈ V, projectedOrbitLabel C x n A B a b η₁ u =
        projectedOrbitLabel C x n A B a b η₂ v → ∀ j < n,
        ‖C.fwd x j (A (u, η₁ u) + a) - C.fwd x j (A (v, η₂ v) + a)‖ ≤ K * r * Real.exp (c * j)) →
      let p := Real.exp (lam - δ) - δ
      let q := (Real.exp δ + 2 * δ) / p
      ∃ D₁ D₂ : Eu du → Eu du ≃L[ℝ] Eu du,
        (∀ u ∈ U, HasStrictFDerivAt (projectedOrbitLabel C x n A B a b η₁)
          (D₁ u : Eu du →L[ℝ] Eu du) u) ∧
        (∀ v ∈ V, HasStrictFDerivAt (projectedOrbitLabel C x n A B a b η₂)
          (D₂ v : Eu du →L[ℝ] Eu du) v) ∧
        ∀ u ∈ U, ∀ v ∈ V, projectedOrbitLabel C x n A B a b η₁ u =
          projectedOrbitLabel C x n A B a b η₂ v →
          |Real.log (|LinearMap.det (D₁ u : Eu du →ₗ[ℝ] Eu du)|) -
            Real.log (|LinearMap.det (D₂ v : Eu du →ₗ[ℝ] Eu du)|)| ≤
            4 * du * (ea + eb) + du / p * δ * ((1 + (2 * δ / p) / (1 - q)) *
              ((K * (r * Real.exp (c * n))) ^ C.α₂ / (Real.exp (c * C.α₂) - 1)) + 2 / (1 - q)) := by
  obtain ⟨δ₁, hδ₁, hRef⟩ := usefulJac_le_of_subexp_separation (M := M) lam hlam
  have hc' : ContinuousAt (fun t : ℝ => Real.exp (lam - t) - t - (Real.exp t + 2 * t)) 0 := by fun_prop
  have hGapZero : 0 < Real.exp (lam - 0) - 0 - (Real.exp (0 : ℝ) + 2 * 0) := by
    simpa only [sub_zero, add_zero, mul_zero, Real.exp_zero, sub_pos] using
      (Real.one_lt_exp_iff.mpr hlam)
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Real.exp (lam - t) - t - (Real.exp t + 2 * t) :=
    hc'.eventually_const_lt hGapZero
  obtain ⟨δ₃, hδ₃, hdom⟩ := Metric.mem_nhds_iff.mp hNear
  let δ₀ := min δ₁ δ₃
  refine ⟨δ₀, lt_min hδ₁ hδ₃, ?_⟩
  intro δ hδ C x hx n A B ea eb hA hB hea heb a b η₁ η₂ hη₁ hη₂ U V hSlope₁ hSlope₂ K r c hK hr hc hSep
  dsimp only
  let p := Real.exp (lam - δ) - δ
  let q := (Real.exp δ + 2 * δ) / p
  have hδ' : δ ∈ Metric.ball (0 : ℝ) δ₃ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact hδ.2.trans_le (min_le_right _ _)
  have hdom' := hdom hδ'
  change 0 < p - (Real.exp δ + 2 * δ) at hdom'
  have hGap : Real.exp δ + δ ≤ p := by linarith [hδ.1]
  have hp : 0 < p := by linarith [Real.exp_pos δ, hδ.1]
  have hq : q < 1 := (div_lt_one hp).mpr (by linarith)
  choose d₁ l₁ hl₁ hd₁ he₁ using fun u : U =>
    exists_strictFDerivAt_projectedOrbitLabel C hx n a b hA hB hea heb hη₁ u (hSlope₁ _ u.2) hδ.1.le hGap
  choose d₂ l₂ hl₂ hd₂ he₂ using fun v : V =>
    exists_strictFDerivAt_projectedOrbitLabel C hx n a b hA hB hea heb hη₂ v (hSlope₂ _ v.2) hδ.1.le hGap
  classical
  let D₁ (u : Eu du) := if hu : u ∈ U then d₁ ⟨u, hu⟩ else ContinuousLinearEquiv.refl ℝ (Eu du)
  let D₂ (v : Eu du) := if hv : v ∈ V then d₂ ⟨v, hv⟩ else ContinuousLinearEquiv.refl ℝ (Eu du)
  refine ⟨D₁, D₂, fun u hu => by simpa only [D₁, dite_eq_left hu] using hd₁ ⟨u, hu⟩,
    fun v hv => by simpa only [D₂, dite_eq_left hv] using hd₂ ⟨v, hv⟩, ?_⟩
  intro u hu v hv huv
  let u' : U := ⟨u, hu⟩
  let v' : V := ⟨v, hv⟩
  let z₁ := A (u, η₁ u) + a
  let z₂ := A (v, η₂ v) + a
  let L₁ := l₁ u'
  let L₂ := l₂ v'
  let t₁ := Real.log (projJac (fderiv ℝ (C.fwd x n) z₁) L₁)
  let t₂ := Real.log (projJac (fderiv ℝ (C.fwd x n) z₂) L₂)
  let a₁ := Real.log (|LinearMap.det (D₁ u : Eu du →ₗ[ℝ] Eu du)|)
  let a₂ := Real.log (|LinearMap.det (D₂ v : Eu du →ₗ[ℝ] Eu du)|)
  change |a₁ - a₂| ≤ _
  have hh₁ : |a₁ - t₁| ≤ 2 * du * (ea + eb) := by
    simpa only [D₁, dite_eq_left hu, a₁, t₁, z₁, L₁, u'] using he₁ u'
  have hh₂ : |a₂ - t₂| ≤ 2 * du * (ea + eb) := by
    simpa only [D₂, dite_eq_left hv, a₂, t₂, z₂, L₂, v'] using he₂ v'
  have hR := hRef δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C x hx
    z₁ z₂ n L₁ L₂ (hl₁ u') (hl₂ v') hK hr hc (hSep u hu v hv huv)
  have hSlope : ‖L₁ - L₂‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hl₁ u', hl₂ v'])
  have hBound := div_le_div_of_nonneg_right hSlope (sub_pos.mpr hq).le
  have hCoef : 0 ≤ (du : ℝ) / p * δ :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) hδ.1.le
  have hMid : |t₁ - t₂| ≤ du / p * δ * ((1 + (2 * δ / p) / (1 - q)) *
      ((K * (r * Real.exp (c * n))) ^ C.α₂ / (Real.exp (c * C.α₂) - 1)) + 2 / (1 - q)) :=
    hR.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hBound) hCoef)
  calc
    _ ≤ |a₁ - t₁| + (|t₁ - t₂| + |a₂ - t₂|) := by
      have hsum := abs_sub_le a₁ t₁ a₂
      have hsub := abs_sub_le t₁ t₂ a₂
      rw [abs_sub_comm t₂ a₂] at hsub
      linarith only [hsum, hsub]
    _ ≤ _ := by linarith only [hh₁, hh₂, hMid]

end ReferenceChart

/-- The contribution of the two initial slopes in the A10 estimate is
uniformly linear in the precision of the Lyapunov charts. -/
theorem exists_projectedSlope_budget (lam : ℝ) (hlam : 0 < lam) :
    ∃ C₀ > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ d : ℕ,
      let p := Real.exp (lam - δ) - δ
      let q := (Real.exp δ + 2 * δ) / p
      0 < p ∧ q < 1 ∧ (d : ℝ) / p * δ * (2 / (1 - q)) ≤ C₀ * d * δ := by
  let A (t : ℝ) := Real.exp (lam - t) - t
  let Q (t : ℝ) := (Real.exp t + 2 * t) / A t
  have hA : ContinuousAt A 0 := by dsimp [A]; fun_prop
  have hA0 : A 0 = Real.exp lam := by simp [A]
  have hApos : 0 < A 0 := by rw [hA0]; exact Real.exp_pos lam
  have hQ : ContinuousAt Q 0 :=
    ((Real.continuous_exp.continuousAt).add (continuous_id.const_mul 2).continuousAt).div hA hApos.ne'
  have hQ0 : Q 0 < 1 := by
    simp only [Q, hA0, Real.exp_zero, mul_zero, add_zero, div_lt_one (Real.exp_pos _)]
    exact Real.one_lt_exp_iff.mpr hlam
  let q₀ := (1 + Q 0) / 2
  have hq₀ : q₀ < 1 := by dsimp [q₀]; linarith
  have hN₁ : ∀ᶠ t in 𝓝 (0 : ℝ), A 0 / 2 < A t := hA.eventually_const_lt (half_lt_self hApos)
  have hN₂ : ∀ᶠ t in 𝓝 (0 : ℝ), Q t < q₀ :=
    hQ.eventually_lt_const (by dsimp [q₀]; linarith)
  obtain ⟨δ₀, hδ₀, hN⟩ := Metric.mem_nhds_iff.mp (hN₁.and hN₂)
  let C₀ := (2 / (A 0 / 2)) / (1 - q₀)
  have hp₀ := half_pos hApos
  have hm₀ := sub_pos.mpr hq₀
  refine ⟨C₀, by dsimp [C₀]; positivity, δ₀, hδ₀, ?_⟩
  intro δ hδ d
  have hδ' : δ ∈ Metric.ball (0 : ℝ) δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact hδ.2
  obtain ⟨hp, hq⟩ := hN hδ'
  change 0 < A δ ∧ Q δ < 1 ∧ (d : ℝ) / A δ * δ * (2 / (1 - Q δ)) ≤ C₀ * d * δ
  have hAp := hp₀.trans hp
  have hQp := hq.trans hq₀
  refine ⟨hAp, hQp, ?_⟩
  have h₁ : (d : ℝ) / A δ ≤ (d : ℝ) / (A 0 / 2) :=
    div_le_div_of_nonneg_left (by positivity) hp₀ hp.le
  have h₂ : 2 / (1 - Q δ) ≤ 2 / (1 - q₀) :=
    div_le_div_of_nonneg_left (by norm_num) hm₀ (by linarith)
  calc
    _ ≤ (d : ℝ) / (A 0 / 2) * δ * (2 / (1 - q₀)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₁ hδ.1.le) h₂
        (div_nonneg (by norm_num) (sub_pos.mpr hQp).le)
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hp₀.le) hδ.1.le)
    _ = _ := by dsimp only [C₀]; ring

/-- Once the fixed slope term is below the requested accuracy, the
remaining projected distortion disappears at the small-box scales. -/
theorem eventually_projectedOrbit_distortion_le {d : ℕ} {p q δ α K c η : ℝ}
    {r ea eb : ℕ → ℝ} (hα : 0 < α)
    (hA : Tendsto ea atTop (𝓝 0)) (hB : Tendsto eb atTop (𝓝 0))
    (hr : Tendsto (fun n => r n * Real.exp (c * n)) atTop (𝓝 0))
    (hFixed : (d : ℝ) / p * δ * (2 / (1 - q)) < Real.log (1 + η)) :
    ∀ᶠ n in atTop, 4 * (d : ℝ) * (ea n + eb n) + d / p * δ *
      ((1 + (2 * δ / p) / (1 - q)) *
        ((K * (r n * Real.exp (c * n))) ^ α / (Real.exp (c * α) - 1)) + 2 / (1 - q)) ≤
      Real.log (1 + η) := by
  have hg : Tendsto (fun n => (K * (r n * Real.exp (c * n))) ^ α) atTop (𝓝 0) := by
    have h' := hr.const_mul K
    rw [mul_zero] at h'
    have h := ((Real.continuous_rpow_const hα.le).tendsto (0 : ℝ)).comp h'
    simpa only [mul_zero, Function.comp_def, Real.zero_rpow hα.ne'] using h
  have hh : Tendsto
      (fun n => ((1 + (2 * δ / p) / (1 - q)) *
        ((K * (r n * Real.exp (c * n))) ^ α / (Real.exp (c * α) - 1)) + 2 / (1 - q)))
      atTop (𝓝 (2 / (1 - q))) := by
    have h := ((hg.div_const (Real.exp (c * α) - 1)).const_mul
      (1 + (2 * δ / p) / (1 - q))).add_const (2 / (1 - q))
    simpa only [zero_div, mul_zero, zero_add] using h
  have hLeft := ((hA.add hB).const_mul (4 * (d : ℝ))).add (hh.const_mul (d / p * δ))
  rw [add_zero, mul_zero, zero_add] at hLeft
  exact (hLeft.eventually_lt_const hFixed).mono fun _ hn => hn.le

/-- Each vertical leaf with a margin in the unstable direction crosses
every admissible horizontal graph once, even if the horizontal graph
touches the edge of the stable base at some point of the closed base. -/
theorem existsUnique_hGraph_inter_vGraph_of_vertical_margin {du ds : ℕ}
    {c : Coord du ds} {ξ r : ℝ} (hξ : 0 < ξ) {g : Eu du → Eu ds} {v : Eu ds → Eu du}
    (hg : ContDiff ℝ 1 g)
    (hSlope : ∀ a ∈ chartCube c.1 ξ, ‖fderiv ℝ g a‖ ≤ 1 / 2)
    (hv : LipschitzWith 1 v)
    (hG : MapsTo g (chartCube c.1 ξ) (chartCube c.2 r))
    (hV : MapsTo v (closure (chartCube c.2 r)) (chartCube c.1 ξ)) :
    ∃! a, a ∈ chartCube c.1 ξ ∧ (a, g a) ∈ vGraph c r v := by
  let U := chartCube c.1 ξ
  let F := v ∘ g
  let k : ℝ≥0 := 1 / 2
  have hConv : Convex ℝ U := convex_euclideanCube _ _
  have hLip : LipschitzOnWith k g (closure U) := by
    refine (hConv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun a _ => (hg.differentiable (by norm_num) a)) ?_).closure hg.continuous.continuousOn
    intro a ha
    exact_mod_cast hSlope a ha
  have hG' : MapsTo g (closure U) (closure (chartCube c.2 r)) := by
    intro a ha
    have hImage := hg.continuous.continuousOn.image_closure (s := U) (mem_image_of_mem g ha)
    exact closure_mono hG.image_subset hImage
  have hF : MapsTo F (closure U) (closure U) := fun _ ha => subset_closure (hV (hG' ha))
  have hCon : ContractingWith k (hF.restrict F (closure U) (closure U)) := by
    refine ⟨by dsimp [k]; norm_num, fun a b => ?_⟩
    change edist (v (g a)) (v (g b)) ≤ (k : ℝ≥0∞) * edist (a : Eu du) (b : Eu du)
    exact (hv (g a) (g b)).trans (by simpa only [ENNReal.coe_one, one_mul] using hLip a.2 b.2)
  obtain ⟨a, ha, hFa, _, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closure.isComplete hF hCon
    (subset_closure (mem_chartCube_self c.1 hξ)) (edist_ne_top _ _)
  have haU : a ∈ U := hFa ▸ hV (hG' ha)
  refine ⟨a, ⟨haU, hG haU, hFa.symm⟩, ?_⟩
  intro b hb
  let a' : closure U := ⟨a, ha⟩
  let b' : closure U := ⟨b, subset_closure hb.1⟩
  have hFa' : Function.IsFixedPt (hF.restrict F (closure U) (closure U)) a' := Subtype.ext hFa
  have hFb' : Function.IsFixedPt (hF.restrict F (closure U) (closure U)) b' := Subtype.ext hb.2.2.symm
  exact congrArg Subtype.val
    ((hCon.eq_or_edist_eq_top_of_fixedPoints hFb' hFa').resolve_right (edist_ne_top _ _))

/-- Assemble the component estimates into F2. The only global conditions
are disjointness of the components and unique crossings of their complete
vertical leaves with the horizontal graphs. -/
theorem holonomyJacBoundOn_of_component_labels {du ds : ℕ} {ι : Type*} [Countable ι]
    {c : Coord du ds} {ξ r A η : ℝ} (hη : 0 < 1 + η)
    (W : ι → Set (Coord du ds)) (label : ι → Coord du ds → Eu du)
    (hOpen : ∀ i, IsOpen (W i)) (hDisj : Pairwise (Function.onFun Disjoint W))
    {𝓛 : Set (Set (Coord du ds))}
    (hLeaf : ∀ L ∈ 𝓛, ∃ i t, L = W i ∩ label i ⁻¹' {t})
    (hFiber : ∀ i p, p ∈ W i → W i ∩ label i ⁻¹' {label i p} ∈ 𝓛)
    (hCross : ∀ g : Eu du → Eu ds, ContDiff ℝ 1 g →
      (∀ a ∈ chartCube c.1 ξ, ‖fderiv ℝ g a‖ ≤ A) →
      (∀ a ∈ chartCube c.1 ξ, g a ∈ chartCube c.2 r) →
      ∀ L ∈ 𝓛, ∃! a, a ∈ chartCube c.1 ξ ∧ (a, g a) ∈ L)
    (hDerivs : ∀ g₁ g₂ : Eu du → Eu ds, ContDiff ℝ 1 g₁ → ContDiff ℝ 1 g₂ →
      (∀ a ∈ chartCube c.1 ξ, ‖fderiv ℝ g₁ a‖ ≤ A) →
      (∀ a ∈ chartCube c.1 ξ, ‖fderiv ℝ g₂ a‖ ≤ A) →
      ∀ i, ∃ D₁ D₂ : Eu du → Eu du ≃L[ℝ] Eu du,
        (∀ a ∈ chartCube c.1 ξ, (a, g₁ a) ∈ W i →
          HasStrictFDerivAt (fun b => label i (b, g₁ b)) (D₁ a : Eu du →L[ℝ] Eu du) a) ∧
        (∀ a ∈ chartCube c.1 ξ, (a, g₂ a) ∈ W i →
          HasStrictFDerivAt (fun b => label i (b, g₂ b)) (D₂ a : Eu du →L[ℝ] Eu du) a) ∧
        ∀ a ∈ chartCube c.1 ξ, (a, g₁ a) ∈ W i →
          ∀ b ∈ chartCube c.1 ξ, (b, g₂ b) ∈ W i →
          label i (a, g₁ a) = label i (b, g₂ b) →
          |Real.log (|LinearMap.det (D₁ a : Eu du →ₗ[ℝ] Eu du)|) -
            Real.log (|LinearMap.det (D₂ b : Eu du →ₗ[ℝ] Eu du)|)| ≤ Real.log (1 + η)) :
    HolonomyJacBoundOn 𝓛 A η c ξ r := by
  classical
  intro g₁ g₂ hg₁ hg₂ hSlope₁ hSlope₂ hIn S hS hBase hReach
  let U (i : ι) := chartCube c.1 ξ ∩ (fun a => (a, g₁ a)) ⁻¹' W i
  let V (i : ι) := chartCube c.1 ξ ∩ (fun a => (a, g₂ a)) ⁻¹' W i
  let p₁ (i : ι) (a : Eu du) := label i (a, g₁ a)
  let p₂ (i : ι) (a : Eu du) := label i (a, g₂ a)
  have hU (i : ι) : IsOpen (U i) := (isOpen_chartCube _ _).inter
    ((hOpen i).preimage (continuous_id.prodMk hg₁.continuous))
  have hV (i : ι) : IsOpen (V i) := (isOpen_chartCube _ _).inter
    ((hOpen i).preimage (continuous_id.prodMk hg₂.continuous))
  have hUD : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ ha hb => (Set.disjoint_left.mp (hDisj hij)) ha.2 hb.2
  have hVD : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ ha hb => (Set.disjoint_left.mp (hDisj hij)) ha.2 hb.2
  have hCross₁ := hCross g₁ hg₁ hSlope₁ (fun a ha => (hIn a ha).1)
  have hCross₂ := hCross g₂ hg₂ hSlope₂ (fun a ha => (hIn a ha).2)
  have hInj₁ (i : ι) : InjOn (p₁ i) (U i) := by
    intro a ha b hb he
    obtain ⟨_, _, hUniq⟩ := hCross₁ _ (hFiber i (a, g₁ a) ha.2)
    exact (hUniq a ⟨ha.1, ha.2, rfl⟩).trans (hUniq b ⟨hb.1, hb.2, he.symm⟩).symm
  have hInj₂ (i : ι) : InjOn (p₂ i) (V i) := by
    intro a ha b hb he
    obtain ⟨_, _, hUniq⟩ := hCross₂ _ (hFiber i (a, g₂ a) ha.2)
    exact (hUniq a ⟨ha.1, ha.2, rfl⟩).trans (hUniq b ⟨hb.1, hb.2, he.symm⟩).symm
  have hRange (i : ι) : p₁ i '' U i = p₂ i '' V i := by
    ext t
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, _⟩ := hCross₂ _ (hFiber i (a, g₁ a) ha.2)
      exact ⟨b, ⟨hb.1, hb.2.1⟩, hb.2.2⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, _⟩ := hCross₁ _ (hFiber i (b, g₂ b) hb.2)
      exact ⟨a, ⟨ha.1, ha.2.1⟩, ha.2.2⟩
  have hCover : S ⊆ ⋃ i, U i := by
    intro a ha
    obtain ⟨L, hL, hmem, _⟩ := hReach a ha
    obtain ⟨i, t, rfl⟩ := hLeaf L hL
    exact mem_iUnion.mpr ⟨i, hBase ha, hmem.1⟩
  choose D₁ D₂ hD₁ hD₂ hBounds using hDerivs g₁ g₂ hg₁ hg₂ hSlope₁ hSlope₂
  have hApprox := approxMul_projected_holonomy_of_countable_components volume U V hU hV hUD hVD
    p₁ p₂ D₁ D₂ (fun i a ha => hD₁ i a ha.1 ha.2) (fun i b hb => hD₂ i b hb.1 hb.2)
    hInj₁ hInj₂ hRange hη
    (fun i a ha b hb hab => hBounds i a ha.1 ha.2 b hb.1 hb.2 hab) S hCover hS
  convert hApprox using 2
  ext b
  constructor
  · rintro ⟨hb, a, ha, L, hL, haL, hbL⟩
    obtain ⟨i, t, rfl⟩ := hLeaf L hL
    exact ⟨a, ha, i, ⟨hBase ha, haL.1⟩, ⟨hb, hbL.1⟩, haL.2.trans hbL.2.symm⟩
  · rintro ⟨a, ha, i, haU, hbV, he⟩
    exact ⟨hbV.1, a, ha, _, hFiber i (a, g₁ a) haU.2, ⟨haU.2, rfl⟩, ⟨hbV.2, he.symm⟩⟩

end RenormalisationCLT.Pesin.Maldonado
