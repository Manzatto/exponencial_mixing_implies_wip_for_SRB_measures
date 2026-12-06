import RenormalisationCLT.Manifold.CompactSmoothing
import RenormalisationCLT.Section2Interpolation

/-! Interpolation of the correlation bound from higher-order chart norms. -/

open Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- Exponential mixing for the usual higher-order regularity, expressed using
a finite cover by relatively compact coordinate balls. -/
def CompactChartCover.ExpMixing (C : CompactChartCover I M) (k : ℕ) (θ : ℝ)
    (T : M → M) (μ : Measure M) : Prop :=
  ∃ C₀ c : ℝ, 0 < c ∧ ∀ (g h : M → ℝ) (A B : ℝ),
    C.normLE k θ g A → C.normLE k θ h B → ∀ n : ℕ, 1 ≤ n →
      |(∫ x, g x * h (T^[n] x) ∂μ) - (∫ x, g x ∂μ) * (∫ x, h x ∂μ)| ≤
        C₀ * Real.exp (-c * n) * A * B

set_option maxHeartbeats 850000 in
/-- The correlation bound for a higher-order chart norm implies the
correlation bound for every positive metric Hölder exponent up to one. -/
theorem CompactChartCover.expMixing_holder_of_higherOrder
    (C : CompactChartCover I M) {k : ℕ} {θ b : ℝ} (hθ : θ ≤ 1)
    {T : M → M} (hT : Measurable T) {μ : Measure M} [IsProbabilityMeasure μ]
    (hb : 0 < b) (hb₁ : b ≤ 1) (hMix : C.ExpMixing k θ T μ) : RenormalisationCLT.ExpMixing b T μ := by
  let : Nonempty M := nonempty_of_isProbabilityMeasure μ
  obtain ⟨C₀, c, hc, hMix⟩ := hMix
  obtain ⟨K, hK, hApprox⟩ := C.exists_smooth_approximation k hb hb₁ hθ
  let D := 1 + K
  let m := k + 1
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (by dsimp [m]; omega)
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  let s := c / (4 * (m : ℝ))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsm : s * (m : ℝ) = c / 4 := by dsimp [s]; field_simp
  have hsb : s * b ≤ c / 2 := by
    have h₁ := mul_le_of_le_one_right hs.le hb₁
    have h₂ := le_mul_of_one_le_right hs.le hm₁
    linarith only [h₁, h₂, hsm, hc]
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hD : 1 ≤ D := le_add_of_nonneg_right hK₀
  refine ⟨4 * D ^ 2 + max C₀ 0 * K ^ 2, s * b, mul_pos hs hb, ?_⟩
  intro g h A B hg hh n hn
  have hBound {u : M → ℝ} {U : ℝ} (hu : HolderNormLE b u U) : 0 ≤ U ∧ ∀ x, |u x| ≤ U := by
    obtain ⟨a, b, ha, hb, hab, hu, _⟩ := hu
    exact ⟨by linarith, fun x => (hu x).trans (by linarith)⟩
  obtain ⟨hA, hAg⟩ := hBound hg
  obtain ⟨hB, hBh⟩ := hBound hh
  let r := Real.exp (-s * n)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (by positivity))
  have hrb₀ : 0 ≤ r ^ b := Real.rpow_nonneg hr.le _
  have hrb₁ : r ^ b ≤ 1 := Real.rpow_le_one hr.le hr₁ hb.le
  have hrb : r ^ b = Real.exp (-(s * b) * n) := by
    dsimp [r]
    rw [← Real.exp_mul]
    congr 1
    ring
  have hrm : r ^ m = Real.exp (-c * n / 4) := by
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    calc
      _ = -(s * (m : ℝ)) * n := by ring
      _ = _ := by rw [hsm]; ring
  obtain ⟨g', hg', hErrg, hStrongg⟩ := hApprox g hg r ⟨hr, hr₁⟩
  obtain ⟨h', hh', hErrh, hStrongh⟩ := hApprox h hh r ⟨hr, hr₁⟩
  have hApproxBound {u v : M → ℝ} {U : ℝ} (hU : 0 ≤ U)
      (hu : ∀ x, |u x| ≤ U) (hv : ∀ x, |v x - u x| ≤ K * U * r ^ b) :
      (∀ x, |u x| ≤ D * U) ∧ (∀ x, |v x| ≤ D * U) ∧
        ∀ x, |u x - v x| ≤ (D * U) * r ^ b := by
    refine ⟨fun x => (hu x).trans (le_mul_of_one_le_left hU hD), ?_, ?_⟩
    · intro x
      calc
        |v x| ≤ |v x - u x| + |u x| := by simpa only [sub_add_cancel] using abs_add_le (v x - u x) (u x)
        _ ≤ K * U * r ^ b + U := add_le_add (hv x) (hu x)
        _ ≤ K * U + U := add_le_add (mul_le_of_le_one_right (mul_nonneg hK₀ hU) hrb₁) le_rfl
        _ = D * U := by dsimp [D]; ring
    · intro x
      rw [abs_sub_comm]
      exact (hv x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) hU) hrb₀)
  obtain ⟨hAg₀, hAg₁, hAg₂⟩ := hApproxBound hA hAg hErrg
  obtain ⟨hBh₀, hBh₁, hBh₂⟩ := hApproxBound hB hBh hErrh
  have hErr := covariance_error μ (hT.iterate n)
    (isHolder_continuous hb ⟨A, hg⟩).measurable hg'.continuous.measurable
    (isHolder_continuous hb ⟨B, hh⟩).measurable hh'.continuous.measurable
    hAg₀ hAg₁ hBh₀ hBh₁ hAg₂ hBh₂
  have hReg := hMix g' h' (K * A / r ^ m) (K * B / r ^ m) hStrongg hStrongh n hn
  let U : ℝ := (∫ x, g x * h (T^[n] x) ∂μ) - (∫ x, g x ∂μ) * (∫ x, h x ∂μ)
  let V : ℝ := (∫ x, g' x * h' (T^[n] x) ∂μ) - (∫ x, g' x ∂μ) * (∫ x, h' x ∂μ)
  have hReg' : |V| ≤ max C₀ 0 * K ^ 2 * (A * B * r ^ b) := by
    refine hReg.trans ?_
    have he : Real.exp (-c * (n : ℝ)) = Real.exp (-c * n / 2) * (r ^ m) * (r ^ m) := by
      rw [hrm, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [he, show C₀ * (Real.exp (-c * n / 2) * r ^ m * r ^ m) * (K * A / r ^ m) *
        (K * B / r ^ m) = C₀ * K ^ 2 * (A * B * Real.exp (-c * n / 2)) by
      field_simp [hr.ne']]
    have hexp : Real.exp (-c * (n : ℝ) / 2) ≤ r ^ b := by
      rw [hrb]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hsb (Nat.cast_nonneg n)])
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (mul_nonneg hA hB)) (by positivity))
  change |U| ≤ _
  calc
    |U| ≤ |U - V| + |V| := by simpa only [sub_add_cancel] using abs_add_le (U - V) V
    _ ≤ 4 * (D * A * (D * B) * r ^ b) + max C₀ 0 * K ^ 2 * (A * B * r ^ b) :=
      add_le_add hErr hReg'
    _ = _ := by rw [hrb]; ring

set_option maxHeartbeats 650000 in
theorem CompactChartCover.holderNormLE_one_of_normLE
    (C : CompactChartCover I M) {K : ℝ} (hK : 1 ≤ K)
    (hChart : ∀ i, ∀ x ∈ (C.chart i).source, C.chart i x ∈ C.closedDomain i →
      ‖mfderiv I 𝓘(ℝ, E) (C.chart i) x‖ ≤ K)
    {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} {f : M → ℝ} {A : ℝ} (hf : C.normLE k θ f A) :
    HolderNormLE 1 f ((1 + K) * A) := by
  obtain ⟨hA, hSmooth, hSup, hD, _⟩ := hf
  have hf₁ : ContMDiff I 𝓘(ℝ) 1 f := hSmooth.of_le (by exact_mod_cast hk)
  rcases hA.eq_or_lt with hzero | hpos
  · have hf₀ (x : M) : f x = 0 :=
      norm_eq_zero.mp (le_antisymm ((hSup x).trans_eq hzero.symm) (norm_nonneg _))
    exact ⟨0, 0, le_rfl, le_rfl, by simp [← hzero], by simp [hf₀], by simp [hf₀]⟩
  have hKA : 0 < K * A := mul_pos (zero_lt_one.trans_le hK) hpos
  have hF (x : M) : ‖mfderiv I 𝓘(ℝ) f x‖ ≤ K * A := by
    obtain ⟨i, hx, hp⟩ := C.covers x
    let e := C.chart i
    let g := f ∘ e.symm
    have hp' : e x ∈ C.closedDomain i := ball_subset_closedBall hp
    have hDiff := mdifferentiableAt_extChartAt
      (I := I) (x := C.center i) (y := x)
      (by simpa only [CompactChartCover.chart, extChartAt_source] using hx)
    have hSymm :=
      ((contMDiffOn_extChartAt_symm (C.center i) (n := 1)).contMDiffAt
        ((isOpen_extChartAt_target (C.center i)).mem_nhds (e.map_source hx))).mdifferentiableAt one_ne_zero
    have hDiffg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (e x) :=
      (hf₁.mdifferentiableAt one_ne_zero).comp _ hSymm
    have hEq : f =ᶠ[𝓝 x] g ∘ e := eventuallyEq_of_mem
      ((isOpen_extChartAt_source (C.center i)).mem_nhds hx) (fun y hy => by
        change f y = f (e.symm (e y))
        rw [e.left_inv hy])
    have hg : ‖fderiv ℝ g (e x)‖ ≤ A := by
      simpa only [norm_iteratedFDeriv_one] using hD i 1 hk _ hp'
    rw [hEq.mfderiv_eq]
    apply ContinuousLinearMap.opNorm_le_bound _ hKA.le
    intro v
    have hEval : mfderiv I 𝓘(ℝ) (g ∘ e) x v =
        fderiv ℝ g (e x) (mfderiv I 𝓘(ℝ, E) e x v) := by
      rw [mfderiv_comp x hDiffg hDiff, mfderiv_eq_fderiv]
      rfl
    change ‖mfderiv I 𝓘(ℝ) (g ∘ e) x v‖ ≤ _
    rw [hEval]
    refine (norm_tangentSpace_vectorSpace (F := ℝ)).trans_le ?_
    change ‖(fderiv ℝ g (e x)) (mfderiv I 𝓘(ℝ, E) e x v)‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ g (e x)‖ * ‖mfderiv I 𝓘(ℝ, E) e x v‖ := by
        rw [norm_tangentSpace_vectorSpace (F := E)]
        exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ A * (K * ‖v‖) := mul_le_mul hg
        ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
          (hChart i x hx hp') (norm_nonneg _))) (norm_nonneg _) hA
      _ = _ := by ring
  have hLip := lipschitzWith_of_norm_mfderiv_le f hf₁ (K * A).toNNReal
    (Real.toNNReal_pos.mpr hKA).ne' (fun x => by simpa only [Real.coe_toNNReal _ hKA.le] using hF x)
  refine ⟨A, K * A, hA, hKA.le, le_of_eq (by ring), fun x => ?_, fun x y => ?_⟩
  · simpa only [Real.norm_eq_abs] using hSup x
  · simpa only [Real.dist_eq, Real.rpow_one, Real.coe_toNNReal _ hKA.le] using hLip.dist_le_mul x y

/-- The higher-order and metric Hölder correlation bounds are equivalent
on a fixed finite cover with controlled coordinate derivatives. -/
theorem CompactChartCover.expMixing_higherOrder_iff_holder
    (C : CompactChartCover I M) {K : ℝ} (hK : 1 ≤ K)
    (hChart : ∀ i, ∀ x ∈ (C.chart i).source, C.chart i x ∈ C.closedDomain i →
      ‖mfderiv I 𝓘(ℝ, E) (C.chart i) x‖ ≤ K)
    {k : ℕ} (hk : 1 ≤ k) {θ b : ℝ} (hθ : θ ≤ 1)
    {T : M → M} (hT : Measurable T) {μ : Measure M} [IsProbabilityMeasure μ]
    (hb : 0 < b) (hb₁ : b ≤ 1) : C.ExpMixing k θ T μ ↔ RenormalisationCLT.ExpMixing b T μ := by
  refine ⟨C.expMixing_holder_of_higherOrder hθ hT hb hb₁, fun hMix => ?_⟩
  obtain ⟨C₀, c, hc, hEM⟩ := hMix.holder_interpolate hT hb hb₁ zero_lt_one le_rfl
  refine ⟨C₀ * (1 + K) ^ 2, c, hc, fun g h A B hg hh n hn => ?_⟩
  have hBound := hEM g h ((1 + K) * A) ((1 + K) * B)
    (C.holderNormLE_one_of_normLE hK hChart hk hg)
    (C.holderNormLE_one_of_normLE hK hChart hk hh) n hn
  convert hBound using 1
  ring

/-- The manuscript's mixing hypothesis at a real regularity exponent.
Below one it uses the metric Hölder norm of (N1). At positive integer
orders it uses the corresponding continuously differentiable chart norm. -/
def CompactChartCover.ExpMixingReal (C : CompactChartCover I M) (α : ℝ)
    (T : M → M) (μ : Measure M) : Prop :=
  if α < 1 then RenormalisationCLT.ExpMixing α T μ
  else C.ExpMixing ⌊α⌋₊ (α - (⌊α⌋₊ : ℝ)) T μ

/-- A real-order mixing estimate implies metric Hölder mixing at each
positive exponent at most one. -/
theorem CompactChartCover.expMixing_holder_of_real
    (C : CompactChartCover I M) {α b : ℝ} (hα : 0 < α) (hb : 0 < b) (hb₁ : b ≤ 1)
    {T : M → M} (hT : Measurable T) {μ : Measure M} [IsProbabilityMeasure μ]
    (hMix : C.ExpMixingReal α T μ) : RenormalisationCLT.ExpMixing b T μ := by
  unfold CompactChartCover.ExpMixingReal at hMix
  split at hMix
  · rename_i h
    exact hMix.holder_interpolate hT hα h.le hb hb₁
  · exact C.expMixing_holder_of_higherOrder (by linarith [Nat.lt_floor_add_one α]) hT hb hb₁ hMix

/-- Lemma 2.5 for the full real-order regularity convention. -/
theorem CompactChartCover.expMixingReal_iff_holder
    (C : CompactChartCover I M) {K : ℝ} (hK : 1 ≤ K)
    (hChart : ∀ i, ∀ x ∈ (C.chart i).source, C.chart i x ∈ C.closedDomain i →
      ‖mfderiv I 𝓘(ℝ, E) (C.chart i) x‖ ≤ K)
    {α b : ℝ} (hα : 0 < α) (hb : 0 < b) (hb₁ : b ≤ 1)
    {T : M → M} (hT : Measurable T) {μ : Measure M} [IsProbabilityMeasure μ] :
    C.ExpMixingReal α T μ ↔ RenormalisationCLT.ExpMixing b T μ := by
  unfold CompactChartCover.ExpMixingReal
  by_cases h : α < 1
  · rw [ite_eq_left h]
    exact ⟨fun hm => hm.holder_interpolate hT hα h.le hb hb₁,
      fun hm => hm.holder_interpolate hT hb hb₁ hα h.le⟩
  · rw [ite_eq_right h]
    have hk : 1 ≤ ⌊α⌋₊ := Nat.le_floor (by simpa using le_of_not_gt h)
    have hθ : α - (⌊α⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one α]
    exact C.expMixing_higherOrder_iff_holder hK hChart hk hθ hT hb hb₁

end RenormalisationCLT.Manifold
