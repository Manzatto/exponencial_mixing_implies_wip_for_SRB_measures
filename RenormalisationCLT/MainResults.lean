import RenormalisationCLT.MainTheoremsHigherOrder
import RenormalisationCLT.MainTheoremsCorollaryBReal
import RenormalisationCLT.MainTheoremCRiemannian
import RenormalisationCLT.ZeroStartPaths
import RenormalisationCLT.Remark413
import RenormalisationCLT.TheoremCWithoutMixing

/-! The three main results in the order of the manuscript. -/

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- (EM) at regularity order `α`. A finite chart cover specifies the norm. -/
def ExponentiallyMixing (α : ℝ) (T : M → M) (μ : Measure M) : Prop :=
  ∃ C : Manifold.CompactChartCover I M, C.ExpMixingReal α T μ

/-- The CLT with the Green–Kubo variance. -/
def SatisfiesCLT (T : M → M) (μ : Measure M) [IsProbabilityMeasure μ] (f : M → ℝ) : Prop :=
  Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n)) atTop
    (𝓝 (gaussian (greenKubo T μ f)))

/-- The WIP with the Green–Kubo variance. -/
def SatisfiesWIP (T : M → M) (μ : Measure M) [IsProbabilityMeasure μ] (f : M → ℝ) : Prop :=
  ∃ P : ProbabilityMeasure ZeroStartPath,
    IsBrownianLawZeroStart (Real.sqrt (greenKubo T μ f)) (P : Measure ZeroStartPath) ∧
    Tendsto (fun n : ℕ => law μ (polygonalZeroStart T f n)) atTop (𝓝 P)

/-- Asymptotic independence of the past and future polygonal paths of length `m`. -/
def AsymptoticallyIndependent (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (f : M → ℝ) : Prop :=
  let W := polygonalZeroStart T f
  let P (m : ℕ) := (law μ (W m) : Measure ZeroStartPath)
  Tendsto (fun m : ℕ => dBLProdSumSeparate
    (μ.map (fun x => (W m ((T.symm : M → M)^[m] x), W m x)))
    ((P m).prod (P m))) atTop (𝓝 0)

private theorem continuous_of_realRegular {α : ℝ} (hα : 0 < α) {f : M → ℝ}
    (hf : IsRealRegularObservable I α f) : Continuous f := by
  unfold IsRealRegularObservable at hf
  split at hf
  · exact isHolder_continuous hα hf
  · rename_i h
    exact (hf.contMDiff I 𝓘(ℝ) (k := 1) (by simpa using le_of_not_gt h)).continuous

/-- **Theorem A.** Exponentially mixing SRB measures satisfy the CLT and the WIP.
Variance zero is equivalent to being an `L²` coboundary, and some smooth observable
has strictly positive variance. -/
theorem Theorem_A {β : ℝ} (T : M ≃ₘ^1⟮I, I⟯ M) (hβ : 0 < β)
    (hT : Pesin.IsContMDiffReal I I (1 + β) T)
    (hInv : Pesin.IsContMDiffReal I I (1 + β) T.symm)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ)
    (hSRB : Pesin.IsSRB I (min 1 β) T.toHomeomorph μ)
    {α : ℝ} (hα : 0 < α) (hMix : ExponentiallyMixing I α T μ)
    (f : M → ℝ) (hf : IsRealRegularObservable I α f) (hf₀ : ∫ x, f x ∂μ = 0) :
    (Summable (fun i : ℕ => |∫ x, f x * f (T^[i] x) ∂μ|) ∧
      0 ≤ greenKubo T μ f ∧ SatisfiesCLT T μ f) ∧
    SatisfiesWIP T μ f ∧
    ((greenKubo T μ f = 0 ↔ ∃ g : M → ℝ, MemLp g 2 μ ∧ f =ᵐ[μ] fun x => g x - g (T x)) ∧
      ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀) := by
  obtain ⟨C, hC⟩ := hMix
  have hSRB' : Pesin.IsSRB I (min 1 ((1 + β) - 1)) T.toHomeomorph μ := by
    rwa [add_sub_cancel_left]
  obtain ⟨hObs, hPositive⟩ :=
    Theorem_A_Riemannian_of_real_orders I T (lt_add_of_pos_right 1 hβ) hT hInv μ hμ hSRB' C hα hC
  obtain ⟨hCLT, hWIP, hCoboundary⟩ := hObs α hα f hf hf₀
  exact ⟨hCLT, (wip_zeroStart_iff T μ f T.continuous (continuous_of_realRegular I hα hf)).mpr hWIP,
    hCoboundary, hPositive⟩

/-- **Corollary B.** An exponentially mixing invariant probability absolutely continuous
with respect to Riemannian volume is SRB. Its centred Hölder observables satisfy the CLT
and the WIP, and some smooth centred observable has strictly positive variance. -/
theorem Theorem_B {β : ℝ} (T : M ≃ₘ^1⟮I, I⟯ M) (hβ : 0 < β)
    (hT : Pesin.IsContMDiffReal I I (1 + β) T)
    (hInv : Pesin.IsContMDiffReal I I (1 + β) T.symm)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ)
    (hAC : μ ≪ Manifold.riemannianVolume I)
    {α : ℝ} (hα : 0 < α) (hMix : ExponentiallyMixing I α T μ) :
    Pesin.IsSRB I (min 1 β) T.toHomeomorph μ ∧
    (∀ b ∈ Ioc (0 : ℝ) 1, ∀ f : M → ℝ, IsHolder b f → ∫ x, f x ∂μ = 0 →
      SatisfiesCLT T μ f ∧ SatisfiesWIP T μ f) ∧
    ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀ := by
  obtain ⟨C, hC⟩ := hMix
  obtain ⟨hSRB, hObs, hPositive⟩ :=
    Corollary_B_Riemannian_of_real_orders I T (lt_add_of_pos_right 1 hβ) hT hInv μ hμ hAC C hα hC
  refine ⟨by simpa only [add_sub_cancel_left] using hSRB, ?_, hPositive⟩
  intro b hb f hf hf₀
  obtain ⟨hCLT, hWIP⟩ := hObs b hb f hf hf₀
  exact ⟨hCLT, (wip_zeroStart_iff T μ f T.continuous (isHolder_continuous hb.1 hf)).mpr hWIP⟩

/-- **Theorem C.** For an exponentially mixing invariant probability, the WIP is equivalent
to asymptotic independence of the past and future paths. Either condition gives the CLT. -/
theorem Theorem_C (T : M ≃ₘ^1⟮I, I⟯ M)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ)
    {α : ℝ} (hα : 0 < α) (hMix : ExponentiallyMixing I α T μ)
    (f : M → ℝ) (hf : IsRealRegularObservable I α f) (hf₀ : ∫ x, f x ∂μ = 0) :
    (AsymptoticallyIndependent I T μ f ↔ SatisfiesWIP T μ f) ∧
    (AsymptoticallyIndependent I T μ f → SatisfiesCLT T μ f) := by
  obtain ⟨C, hC⟩ := hMix
  have hCont := continuous_of_realRegular I hα hf
  let W := polygonalZeroStart T f
  have hMetric := tendsto_dBLProdSumSeparate_iff
    (fun m => μ.map (fun x => (W m ((T.symm : M → M)^[m] x), W m x)))
    (fun m => (μ.map (W m)).prod (μ.map (W m)))
  have hAI := hMetric.trans (asymptoticIndependence_zeroStart_iff T.toHomeomorph μ f hCont)
  have hWIP := wip_zeroStart_iff T μ f T.continuous hCont
  obtain ⟨hEquiv, hCLT⟩ := Theorem_C_Riemannian I T μ hμ C hα hC f hf hf₀
  exact ⟨hAI.trans (hEquiv.trans hWIP.symm), fun h => hCLT (hAI.mp h)⟩

/-- **Remark 4.13.** The CLT is equivalent to vanishing of the scalar renormalisation
defect. Asymptotic independence of the adjacent endpoints suffices, by the displayed
bounded-Lipschitz comparison. -/
theorem Remark_4_13 (T : M ≃ₘ^1⟮I, I⟯ M)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ)
    {α : ℝ} (hα : 0 < α) (hMix : ExponentiallyMixing I α T μ)
    (f : M → ℝ) (hf : IsRealRegularObservable I α f) (hf₀ : ∫ x, f x ∂μ = 0) :
    let X (n : ℕ) (x : M) := birkhoffSum T f n x / Real.sqrt n
    let L (n : ℕ) := (law μ (X n) : Measure ℝ)
    let defect (m : ℕ) := dBL (L (2 * m)) (renorm (L m))
    let dependence (m : ℕ) := dBLProdSumSeparate
      (μ.map (fun x => (X m ((T.symm : M → M)^[m] x), X m x))) ((L m).prod (L m))
    (SatisfiesCLT T μ f ↔ Tendsto defect atTop (𝓝 0)) ∧
    (∀ m ≥ 1, defect m ≤ dependence m) ∧
    (Tendsto dependence atTop (𝓝 0) → SatisfiesCLT T μ f) := by
  intro X L defect dependence
  obtain ⟨C, hC⟩ := hMix
  let b := min α 1
  have hb : 0 < b := lt_min hα zero_lt_one
  have hb1 : b ≤ 1 := min_le_right _ _
  have hfb : IsHolder b f := by
    unfold IsRealRegularObservable at hf
    split at hf
    · rename_i ha
      simpa [b, min_eq_left ha.le] using hf
    · rename_i ha
      rw [show b = 1 from min_eq_right (le_of_not_gt ha)]
      obtain ⟨A, K, hK, hChart⟩ := Manifold.exists_compactChartCover_with_chartDerivativeBound
        (I := I) (M := M)
      obtain ⟨B, hB⟩ := A.exists_normLE_of_contMDiff
        (hf.contMDiff I 𝓘(ℝ) (k := 1) (by simpa using le_of_not_gt ha))
      exact ⟨_, A.holderNormLE_one_of_normLE hK hChart le_rfl hB⟩
  obtain ⟨C₀, c, hc, hEM⟩ := C.expMixing_holder_of_real hα hb hb1 hμ.measurable hC
  obtain ⟨K, hK⟩ := Manifold.exists_lipschitzWith_of_contMDiff_self (I := I) T T.contMDiff
  let system := mkEMSystem T.toHomeomorph K hK μ hμ b C₀ c hb hb1 hc hEM
  let S : Standing M := { system with f := f, f_holder := hfb, f_centred := hf₀ }
  have hEquiv : SatisfiesCLT T μ f ↔ Tendsto defect atTop (𝓝 0) := S.clt_iff_scalarRenorm
  have hBound (m : ℕ) (hm : 1 ≤ m) : defect m ≤ dependence m :=
    S.scalarRenorm_le_endpointDependence m hm
  refine ⟨hEquiv, hBound, fun h => hEquiv.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => dBL_nonneg _ _) ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  exact hBound m hm

private theorem norm_polygonal_eq_running_max {X : Type*} (T : X → X) (f : X → ℝ)
    (n : ℕ) (hn : 1 ≤ n) (x : X) :
    ‖polygonal T f n x‖ =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |birkhoffSum T f k x|) / Real.sqrt n := by
  have hzero : polygonal T (fun _ => 0) n x = 0 := by
    ext t
    simp [polygonal_apply]
  have hsum (k : ℕ) : birkhoffSum T (fun _ => (0 : ℝ)) k x = 0 := by
    simp [birkhoffSum_eq_sum]
  refine le_antisymm ?_ ?_
  · simpa only [hzero, dist_zero_right, hsum, sub_zero] using
      dist_polygonal_le T f n x x (fun _ => 0)
  · have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [div_le_iff₀ hsqrt]
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := dist_ev_le (polygonal T f n x) (polygonal T (fun _ => 0) n x) ((k : ℝ) / n)
    rw [polygonal_grid T f n k hkn x, polygonal_grid T (fun _ => 0) n k hkn x,
      hsum, zero_div, Real.dist_eq, sub_zero, abs_div, abs_of_pos hsqrt,
      div_le_iff₀ hsqrt, hzero, dist_zero_right] at h
    exact h

/-- The WIP implies convergence in law of the normalized running maximum to the
uniform norm of the Brownian limit. -/
theorem SatisfiesWIP.tendsto_law_running_max {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hWIP : SatisfiesWIP T μ f) (hT : Continuous T) (hf : Continuous f) :
    ∃ P : ProbabilityMeasure ZeroStartPath,
      IsBrownianLawZeroStart (Real.sqrt (greenKubo T μ f)) (P : Measure ZeroStartPath) ∧
      Tendsto (fun n : ℕ => law μ (fun x =>
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => |birkhoffSum T f k x|) / Real.sqrt n))
        atTop (𝓝 (P.map fun w : ZeroStartPath => ‖w.val‖)) := by
  obtain ⟨P, hP, hConv⟩ := hWIP
  let pathNorm : ZeroStartPath → ℝ := fun w => ‖w.val‖
  have hNorm : Continuous pathNorm := continuous_norm.comp continuous_subtype_val
  refine ⟨P, hP, (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hConv hNorm).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hPoly : Continuous (polygonalZeroStart T f n) :=
    (continuous_polygonal T f hT hf n).subtype_mk _
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, law_val, Measure.map_map hNorm.measurable hPoly.measurable,
    law_val]
  congr 1
  funext x
  exact norm_polygonal_eq_running_max T f n hn x

end RenormalisationCLT
