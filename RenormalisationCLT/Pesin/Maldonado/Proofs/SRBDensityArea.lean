import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactness.Lindelof

/-! Local comparisons of Hausdorff measures in the area formula for plaques. -/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

/-- Two parametrizations of the same parameter set have comparable Hausdorff
measures when one distance is bounded by a multiple of the other. -/
theorem hausdorffMeasure_image_le_of_dist_le {X Y Z : Type*} [Nonempty X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : X → Y} {g : X → Z} {s : Set X} {K : ℝ≥0} {d : ℝ} (hd : 0 ≤ d)
    (hg : InjOn g s) (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist (g x) (g y)) :
    μH[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μH[d] (g '' s) := by
  let F := f ∘ Function.invFunOn g s
  have hL : LipschitzOnWith K F (g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change dist (f (Function.invFunOn g s (g x))) (f (Function.invFunOn g s (g y))) ≤ _
    rw [hg.leftInvOn_invFunOn hx, hg.leftInvOn_invFunOn hy]
    exact h x hx y hy
  have hF : F '' (g '' s) = f '' s := by
    rw [Set.image_image]
    apply EqOn.image_eq
    intro x hx
    change f (Function.invFunOn g s (g x)) = f x
    rw [hg.leftInvOn_invFunOn hx]
  simpa only [hF] using hL.hausdorffMeasure_image_le hd

/-- A local two-sided comparison with constants arbitrarily close to one
identifies the measures on a set in a second countable space. -/
theorem restrict_eq_of_locally_mul_bounds {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} {U : Set X} (hU : MeasurableSet U)
    (h : ∀ k : ℝ, 1 < k → ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ s ⊆ U ∩ V, MeasurableSet s →
        μ s ≤ ENNReal.ofReal k * ν s ∧ ν s ≤ ENNReal.ofReal k * μ s) :
    μ.restrict U = ν.restrict U := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty U := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  let t := s ∩ U
  have ht : MeasurableSet t := hs.inter hU
  have htU : t ⊆ U := inter_subset_right
  have hGlobal (k : ℝ) (hk : 1 < k) :
      μ t ≤ ENNReal.ofReal k * ν t ∧ ν t ≤ ENNReal.ofReal k * μ t := by
    choose V hOpen hMem hBound using fun x : U => h k hk x x.property
    obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover V hOpen
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩)
    let W (n : ℕ) := t ∩ V (f n)
    let S := disjointed W
    have hS (n : ℕ) : MeasurableSet (S n) :=
      MeasurableSet.disjointed (fun n => ht.inter (hOpen (f n)).measurableSet) n
    have hST (n : ℕ) : S n ⊆ U ∩ V (f n) :=
      (disjointed_subset W n).trans (inter_subset_inter_left _ htU)
    have hUnion : (⋃ n, S n) = t := by
      rw [show (⋃ n, S n) = ⋃ n, W n from iUnion_disjointed (f := W), ← inter_iUnion]
      exact inter_eq_left.mpr (htU.trans hf)
    have hPair : Pairwise (Function.onFun Disjoint S) := disjoint_disjointed W
    have hμ : μ t = ∑' n, μ (S n) := by rw [← hUnion, measure_iUnion hPair hS]
    have hν : ν t = ∑' n, ν (S n) := by rw [← hUnion, measure_iUnion hPair hS]
    have hBoth (n : ℕ) := hBound (f n) (S n) (hST n) (hS n)
    constructor
    · rw [hμ, hν, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum (fun n => (hBoth n).1)
    · rw [hμ, hν, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum (fun n => (hBoth n).2)
  have hLim (v : ℝ≥0∞) :
      Tendsto (fun k : ℝ => ENNReal.ofReal k * v) (𝓝[>] (1 : ℝ)) (𝓝 v) := by
    have hOne : Tendsto ENNReal.ofReal (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, one_mul] using
      (ENNReal.continuousAt_mul_const (a := v) (b := 1) (Or.inr one_ne_zero)).tendsto.comp hOne
  have hPos : ∀ᶠ k : ℝ in 𝓝[>] (1 : ℝ), 1 < k := self_mem_nhdsWithin
  exact le_antisymm (ge_of_tendsto (hLim _) (hPos.mono (fun _ hk => (hGlobal _ hk).1)))
    (ge_of_tendsto (hLim _) (hPos.mono (fun _ hk => (hGlobal _ hk).2)))

section LocalArea

variable {E V Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [FiniteDimensional ℝ V] in
/-- The area formula follows from a local comparison with linear models.
The target metric may be Riemannian. The comparison is between distances of
pairs of parameter points, which lets Hausdorff measure detect the model. -/
theorem hausdorffMeasure_image_eq_lintegral_of_linear_models
    {U : Set E} (hU : MeasurableSet U) {f : E → Y}
    (hf : MeasurableEmbedding (fun p : U => f p)) {J : E → ℝ}
    (hJ : ContinuousOn J U) (hJpos : ∀ x ∈ U, 0 < J x)
    (hModel : ∀ k : ℝ, 1 < k → ∀ x ∈ U, ∃ (A : E →L[ℝ] V) (W : Set E),
      Function.Injective A ∧ IsOpen W ∧ x ∈ W ∧ A.toLinearMap.normDet = J x ∧
      ∀ p ∈ U ∩ W, ∀ q ∈ U ∩ W,
        dist (f p) (f q) ≤ k * dist (A p) (A q) ∧
        dist (A p) (A q) ≤ k * dist (f p) (f q)) :
    ∀ s ⊆ U, MeasurableSet s →
      μH[(Module.finrank ℝ E : ℝ)] (f '' s) =
        ∫⁻ p in s, ENNReal.ofReal (J p) ∂(μH[(Module.finrank ℝ E : ℝ)] : Measure E) := by
  have hfInj : InjOn f U := fun _ hx _ hy he => congrArg Subtype.val (hf.injective (a₁ := ⟨_, hx⟩) (a₂ := ⟨_, hy⟩) he)
  let d := Module.finrank ℝ E
  let μ := (μH[(d : ℝ)] : Measure E)
  let η := (μH[(d : ℝ)] : Measure Y)
  let ν := (η.comap (fun p : U => f p)).map ((↑) : U → E)
  let w (p : E) := ENNReal.ofReal (J p)
  let weighted := μ.withDensity w
  have hν (s : Set E) (hs : MeasurableSet s) (hsU : s ⊆ U) :
      ν s = η (f '' s) := by
    rw [Measure.map_apply measurable_subtype_coe hs,
      Measure.comap_apply _ hf.injective (fun t ht => hf.measurableSet_image.mpr ht) _
        (measurable_subtype_coe hs)]
    congr 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.val, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hsU hp⟩, hp, rfl⟩
  have hEq : ν.restrict U = weighted.restrict U := by
    apply restrict_eq_of_locally_mul_bounds hU
    intro K hK x hx
    have hCont : Continuous (fun k : ℝ => k ^ (d + 1)) := continuous_id.pow _
    have hNear : ∀ᶠ k : ℝ in 𝓝[>] 1, k ^ (d + 1) < K := by
      exact (hCont.continuousAt.eventually_lt continuousAt_const (by simpa using hK)).filter_mono
        nhdsWithin_le_nhds
    have hOne : ∀ᶠ k : ℝ in 𝓝[>] (1 : ℝ), 1 < k := self_mem_nhdsWithin
    obtain ⟨k, hk, hPow⟩ := (hOne.and hNear).exists
    have hk₀ : 0 < k := zero_lt_one.trans hk
    let c := ENNReal.ofReal k
    let c₀ := k.toNNReal
    have hc₀ : (c₀ : ℝ) = k := Real.coe_toNNReal _ hk₀.le
    have hc : (c₀ : ℝ≥0∞) = c := rfl
    have hPow' : c ^ (d + 1) ≤ ENNReal.ofReal K := by
      rw [show c = ENNReal.ofReal k from rfl, ← ENNReal.ofReal_pow hk₀.le]
      exact ENNReal.ofReal_le_ofReal hPow.le
    obtain ⟨A, W, hAI, hW, hxW, hAJ, hDist⟩ := hModel k hk x hx
    have hLo : J x / k < J x := (div_lt_iff₀ hk₀).mpr
      (by nlinarith only [mul_pos (sub_pos.mpr hk) (hJpos x hx)])
    have hHi : J x < k * J x := by
      nlinarith only [mul_pos (sub_pos.mpr hk) (hJpos x hx)]
    have hNearJ : {y | J x / k < J y ∧ J y < k * J x} ∈ 𝓝[U] x :=
      ((hJ x hx).tendsto.eventually (Ioo_mem_nhds hLo hHi))
    obtain ⟨W', ⟨hxW', hW'⟩, hJW'⟩ := (nhdsWithin_basis_open x U).mem_iff.mp hNearJ
    refine ⟨W ∩ W', hW.inter hW', ⟨hxW, hxW'⟩, ?_⟩
    intro s hsW hs
    have hsU : s ⊆ U := hsW.trans inter_subset_left
    have hsW₁ : s ⊆ U ∩ W := fun p hp => ⟨(hsW hp).1, (hsW hp).2.1⟩
    have hsW₂ : s ⊆ W' ∩ U := fun p hp => ⟨(hsW hp).2.2, (hsW hp).1⟩
    rw [hν s hs hsU, withDensity_apply w hs]
    have hUpper : η (f '' s) ≤ c ^ d * (w x * μ s) := by
      have h := hausdorffMeasure_image_le_of_dist_le (K := c₀)
        (show (0 : ℝ) ≤ d by positivity) hAI.injOn
        (fun p hp q hq => by rw [hc₀]; exact (hDist p (hsW₁ hp) q (hsW₁ hq)).1)
      rw [hc, ENNReal.rpow_natCast] at h
      change η (f '' s) ≤ c ^ d * (μH[(d : ℝ)] : Measure V) (A.toLinearMap '' s) at h
      rw [A.toLinearMap.hausdorffMeasure_image, hAJ] at h
      exact h
    have hLower : w x * μ s ≤ c ^ d * η (f '' s) := by
      have h := hausdorffMeasure_image_le_of_dist_le (K := c₀)
        (show (0 : ℝ) ≤ d by positivity) (hfInj.mono hsU)
        (fun p hp q hq => by rw [hc₀]; exact (hDist p (hsW₁ hp) q (hsW₁ hq)).2)
      rw [hc, ENNReal.rpow_natCast] at h
      change (μH[(d : ℝ)] : Measure V) (A.toLinearMap '' s) ≤ c ^ d * η (f '' s) at h
      rw [A.toLinearMap.hausdorffMeasure_image, hAJ] at h
      exact h
    have hUpperJ : (∫⁻ p in s, w p ∂μ) ≤ c * (w x * μ s) := by
      rw [← mul_assoc, ← setLIntegral_const]
      apply setLIntegral_mono' hs
      intro p hp
      have hP := (hJW' (hsW₂ hp)).2
      change ENNReal.ofReal (J p) ≤ ENNReal.ofReal k * ENNReal.ofReal (J x)
      rw [← ENNReal.ofReal_mul hk₀.le]
      exact ENNReal.ofReal_le_ofReal hP.le
    have hLowerJ : w x * μ s ≤ c * (∫⁻ p in s, w p ∂μ) := by
      rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' hs
      intro p hp
      have hP := (hJW' (hsW₂ hp)).1
      change ENNReal.ofReal (J x) ≤ ENNReal.ofReal k * ENNReal.ofReal (J p)
      rw [← ENNReal.ofReal_mul hk₀.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [(div_lt_iff₀ hk₀).mp hP])
    constructor
    · calc
        _ ≤ c ^ d * (w x * μ s) := hUpper
        _ ≤ c ^ d * (c * (∫⁻ p in s, w p ∂μ)) := mul_le_mul_right hLowerJ _
        _ = c ^ (d + 1) * (∫⁻ p in s, w p ∂μ) := by rw [pow_succ, mul_assoc]
        _ ≤ _ := mul_le_mul_left hPow' _
    · calc
        _ ≤ c * (w x * μ s) := hUpperJ
        _ ≤ c * (c ^ d * η (f '' s)) := mul_le_mul_right hLower _
        _ = c ^ (d + 1) * η (f '' s) := by rw [pow_succ', mul_assoc]
        _ ≤ _ := mul_le_mul_left hPow' _
  intro s hsU hs
  have he := congrArg (fun m : Measure E => m s) hEq
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, inter_eq_left.mpr hsU,
    hν s hs hsU, withDensity_apply w hs] at he
  exact he

end LocalArea

/-- An injective strict derivative models all distances between nearby pairs
up to a factor as close to one as requested. -/
theorem exists_local_distance_comparison_of_hasStrictFDerivAt
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {A : E →L[ℝ] V} (hf : HasStrictFDerivAt f A x)
    (hA : Function.Injective A) {k : ℝ} (hk : 1 < k) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∀ p ∈ W, ∀ q ∈ W,
      dist (f p) (f q) ≤ k * dist (A p) (A q) ∧
      dist (A p) (A q) ≤ k * dist (f p) (f q) := by
  obtain ⟨C, hC, hAnti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  have hC₀ : 0 < (C : ℝ) := by exact_mod_cast hC
  have hk₀ : 0 < k := zero_lt_one.trans hk
  let b := min (k - 1) (1 - k⁻¹)
  have hb : 0 < b := lt_min (sub_pos.mpr hk) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hk))
  let e := (b / C).toNNReal
  have he : (e : ℝ) = b / C := Real.coe_toNNReal _ (div_pos hb hC₀).le
  have he₀ : 0 < e := by exact_mod_cast (show 0 < (e : ℝ) by rw [he]; positivity)
  have heC : (e : ℝ) * C = b := by rw [he, div_mul_cancel₀ _ hC₀.ne']
  obtain ⟨S, hS, hApprox⟩ := hf.approximates_deriv_on_nhds (Or.inr he₀)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, fun p hp q hq => ?_⟩
  have hErr := hApprox p (hball hp) q (hball hq)
  have hInv := hAnti.le_mul_dist p q
  rw [dist_eq_norm, dist_eq_norm, ← map_sub] at hInv
  have hErr' : ‖f p - f q - A (p - q)‖ ≤ b * ‖A (p - q)‖ := by
    exact hErr.trans ((mul_le_mul_of_nonneg_left hInv (NNReal.coe_nonneg _)).trans_eq
      (by rw [← mul_assoc, heC]; rfl))
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have h₁ : ‖f p - f q‖ ≤ ‖f p - f q - A (p - q)‖ + ‖A (p - q)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f p - f q - A (p - q)) (A (p - q))
  have h₂ : ‖A (p - q)‖ ≤ ‖f p - f q‖ + ‖f p - f q - A (p - q)‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (f p - f q) (f p - f q - A (p - q))
  have hUpper := mul_le_mul_of_nonneg_right (min_le_left (k - 1) (1 - k⁻¹))
    (norm_nonneg (A (p - q)))
  have hLower := mul_le_mul_of_nonneg_right (min_le_right (k - 1) (1 - k⁻¹))
    (norm_nonneg (A (p - q)))
  refine ⟨by nlinarith only [h₁, hErr', hUpper], ?_⟩
  have hBound : k⁻¹ * ‖A (p - q)‖ ≤ ‖f p - f q‖ := by
    nlinarith only [h₂, hErr', hLower]
  rw [inv_mul_eq_div] at hBound
  exact (div_le_iff₀ hk₀).mp hBound |>.trans_eq (mul_comm _ _)

/-- The volume factor of a linear map is continuous, including at
noninjective maps. -/
theorem continuous_normDet_continuousLinearMap {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Continuous (fun A : E →L[ℝ] V => A.toLinearMap.normDet) := by
  let b := stdOrthonormalBasis ℝ E
  let G (A : E →L[ℝ] V) := Matrix.gram ℝ (fun i => A (b i))
  have hG : Continuous G := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_eval_const (b i)).inner
      (continuous_eval_const (b j))
  have hEq (A : E →L[ℝ] V) : A.toLinearMap.normDet = Real.sqrt (G A).det := by
    have h := A.toLinearMap.normDet_sq_eq_det_gram b
    change A.toLinearMap.normDet ^ 2 = (G A).det at h
    rw [← h, Real.sqrt_sq (A.toLinearMap.normDet_nonneg)]
  simpa only [Function.comp_def, ← hEq] using Real.continuous_sqrt.comp hG.matrix_det

open scoped ContDiff in
/-- The area formula for an injective `C¹` immersion between finite-dimensional
Euclidean spaces, using Hausdorff measure with the dimension of the domain. -/
theorem hausdorffMeasure_image_eq_lintegral_normDet_of_contDiffOn
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {U : Set E} (hU : IsOpen U) {f : E → V} (hf : ContDiffOn ℝ 1 f U)
    (hinj : InjOn f U) (hfDeriv : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    ∀ s ⊆ U, MeasurableSet s →
      μH[(Module.finrank ℝ E : ℝ)] (f '' s) =
        ∫⁻ p in s, ENNReal.ofReal (fderiv ℝ f p).toLinearMap.normDet
          ∂(μH[(Module.finrank ℝ E : ℝ)] : Measure E) := by
  have hEmbed := ContinuousOn.measurableEmbedding hU.measurableSet hf.continuousOn hinj
  have hCont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  refine hausdorffMeasure_image_eq_lintegral_of_linear_models (V := V) hU.measurableSet hEmbed
    (continuous_normDet_continuousLinearMap.comp_continuousOn hCont) (fun x hx => ?_) ?_
  · refine lt_of_le_of_ne (LinearMap.normDet_nonneg _) ?_
    have hker : LinearMap.ker ((fderiv ℝ f x) : E →ₗ[ℝ] V) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (hfDeriv x hx)
    exact Ne.symm ((LinearMap.normDet_ne_zero_tfae _).out 2 1 |>.mp hker)
  · intro k hk x hx
    have hS := (hf.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt_fderiv (by norm_num)
    obtain ⟨W, hW, hxW, hComp⟩ := exists_local_distance_comparison_of_hasStrictFDerivAt
      hS (hfDeriv x hx) hk
    exact ⟨fderiv ℝ f x, W, hfDeriv x hx, hW, hxW, rfl, fun p hp q hq => hComp p hp.2 q hq.2⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
