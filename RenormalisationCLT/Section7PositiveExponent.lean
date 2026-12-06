import RenormalisationCLT.Section7BlockGrowth
import RenormalisationCLT.Manifold.LocalLipschitz
import RenormalisationCLT.Manifold.RiemannianDerivative
import RenormalisationCLT.Pesin.Oseledets.Spectrum
import RenormalisationCLT.MainTheorems

/-!
# Positive exponents for non-atomic exponentially mixing measures

A fixed iterate gives a local Lipschitz cost controlled by its Riemannian differential.
If all Lyapunov exponents were nonpositive, the expected cost per iterate would converge to
zero. The macroscopic ball image estimate forbids this.
-/

open MeasureTheory Filter Topology Set Manifold Bundle
open scoped ENNReal NNReal ContDiff Manifold

noncomputable section

namespace RenormalisationCLT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] in
private theorem tendsto_posLog_norm_mfderiv_iterate_of_nonpos (T : M → M) (x : M)
    (h : ∀ v : TangentSpace I x, v ≠ 0 → ∃ χ ≤ 0, Pesin.HasLyapunovExp I T x v χ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖mfderiv I I (T^[n]) x‖) atTop (𝓝 0) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x)
  let C := max 1 (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) •
    ‖b.equivFunL.toContinuousLinearMap‖)
  have hC : 1 ≤ C := le_max_left _ _
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (mul_nonneg (by positivity) Real.posLog_nonneg))
  · intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    have hbnd : ∀ᶠ n : ℕ in atTop, ∀ i, ‖mfderiv I I (T^[n]) x (b i)‖ ≤ Real.exp (ε / 2 * n) := by
      apply eventually_all.mpr
      intro i
      obtain ⟨χ, hχ, hlim⟩ := h (b i) (b.ne_zero i)
      filter_upwards [hlim.eventually (eventually_lt_nhds (hχ.trans_lt hhalf)), eventually_gt_atTop (0 : ℕ)]
        with n hn hn0
      by_cases hz : ‖mfderiv I I (T^[n]) x (b i)‖ = 0
      · rw [hz]
        positivity
      · apply (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
        have hn' : (n : ℝ)⁻¹ * Real.log ‖mfderiv I I (T^[n]) x (b i)‖ ≤ ε / 2 := hn.le
        rw [← div_eq_inv_mul] at hn'
        exact (div_le_iff₀ (Nat.cast_pos.mpr hn0)).mp hn'
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog C) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.posLog C)
    filter_upwards [hbnd, hinv.eventually (eventually_lt_nhds hhalf),
      eventually_gt_atTop (0 : ℕ)] with n hn hsmall hn0
    have hnorm : ‖mfderiv I I (T^[n]) x‖ ≤ C * Real.exp (ε / 2 * n) :=
      (b.opNorm_le (Real.exp_pos _).le hn).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have hexp : Real.posLog (Real.exp (ε / 2 * n)) = ε / 2 * n := by
      rw [Real.posLog_eq_log_max_one (Real.exp_pos _).le,
        max_eq_right (Real.one_le_exp (by positivity)), Real.log_exp]
    calc
      _ ≤ (n : ℝ)⁻¹ * (Real.posLog C + ε / 2 * n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Real.posLog_le_posLog (by linarith [norm_nonneg (mfderiv I I (T^[n]) x)]) hnorm).trans
          (by simpa only [hexp] using (Real.posLog_mul (x := C) (y := Real.exp (ε / 2 * n))))
      _ = (n : ℝ)⁻¹ * Real.posLog C + ε / 2 := by
        have hnz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        field_simp
      _ < ε := by linarith

/-- An invariant non-atomic probability with exponential mixing has positive Lyapunov exponent
almost everywhere. The proof uses only `C¹` regularity of the dynamics. -/
theorem hasPositiveExponent_of_expMixing (Mdl : ManifoldModel M)
    (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hinv : MeasurePreserving T μ μ) (hatoms : ∀ x, μ {x} = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hEM : ExpMixing α T μ) :
    Pesin.HasPositiveExponent I T μ := by
  have herg := hEM.ergodic hα hα1 hinv
  obtain ⟨k, lam, _, hspectrum⟩ := Pesin.exists_ae_lyapunov_spectrum T μ herg
  by_contra hpos
  have hlam_nonpos (i : Fin k) : lam i ≤ 0 := by
    by_contra! hi
    exact hpos (hspectrum.mono fun x hx => ⟨lam i, hx.symm ▸ Set.mem_range_self i, hi⟩)
  obtain ⟨s, χ, _, _, _, hvec⟩ := Pesin.oseledets_lyapunov I T μ hinv herg
  have hsubexponential : ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖mfderiv I I ((T : M → M)^[n]) x‖) atTop (𝓝 0) := by
    filter_upwards [hvec, hspectrum] with x hx hxs
    refine tendsto_posLog_norm_mfderiv_iterate_of_nonpos T x (fun v hv => ?_)
    obtain ⟨i, _, hi⟩ := hx.2.2.1 v hv
    have hmem : χ x i ∈ Pesin.exponentsAt I T x := ⟨v, hv, hi⟩
    rw [hxs] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨χ x i, hj ▸ hlam_nonpos j, hi⟩
  obtain ⟨K, _, hK⟩ := Manifold.exists_norm_mfderiv_le T T.contMDiff
  have hnorm (n : ℕ) (x : M) : ‖mfderiv I I ((T : M → M)^[n]) x‖ ≤ (K : ℝ) ^ n := by
    induction n with
    | zero =>
      rw [Function.iterate_zero, mfderiv_id, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)
    | succ n ih =>
      rw [Function.iterate_succ', mfderiv_comp x (T.contMDiff.mdifferentiable one_ne_zero _)
        ((T.contMDiff.iterate n).mdifferentiable one_ne_zero x), pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hK _) ih
        (norm_nonneg _) K.coe_nonneg)
  let q (n : ℕ) (x : M) := Real.log 2 + Real.posLog ‖mfderiv I I ((T : M → M)^[n]) x‖
  have hnormcont (n : ℕ) : Continuous (fun x => ‖mfderiv I I ((T : M → M)^[n]) x‖) :=
    Manifold.continuous_norm_mfderiv _ (T.contMDiff.iterate n)
  have hqcont (n : ℕ) : Continuous (q n) :=
    continuous_const.add (Real.continuous_posLog.comp (hnormcont n))
  have hq0 (n : ℕ) (x : M) : 0 ≤ q n x :=
    add_nonneg (Real.log_nonneg one_le_two) Real.posLog_nonneg
  have hnormalized : Tendsto (fun n : ℕ => ∫ x, (n : ℝ)⁻¹ * q n x ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : M, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.log 2 + Real.posLog K)
      (Eventually.of_forall (fun n => ((hqcont n).const_mul _).measurable.aestronglyMeasurable))
      ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      refine ae_of_all μ (fun x => ?_)
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have ht : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn'
      have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn0.le) (hq0 n x))]
      have hp : Real.posLog ‖mfderiv I I ((T : M → M)^[n]) x‖ ≤ (n : ℝ) * Real.posLog K := by
        rw [← Real.posLog_pow]
        exact Real.posLog_le_posLog (by linarith [norm_nonneg (mfderiv I I ((T : M → M)^[n]) x)])
          (hnorm n x)
      have hqbound : q n x ≤ Real.log 2 + n * Real.posLog K := by
        dsimp [q]
        linarith
      calc
        _ ≤ (n : ℝ)⁻¹ * (Real.log 2 + n * Real.posLog K) :=
          mul_le_mul_of_nonneg_left hqbound (inv_nonneg.mpr hn0.le)
        _ = (n : ℝ)⁻¹ * Real.log 2 + Real.posLog K := by field_simp
        _ ≤ Real.log 2 + Real.posLog K :=
          add_le_add_left (mul_le_of_le_one_left (Real.log_nonneg one_le_two) ht) _
    · filter_upwards [hsubexponential] with x hx
      have hlog : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log 2) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log 2)
      simpa only [q, mul_add, add_zero] using hlog.add hx
  obtain ⟨C₀, c, hc, hmix⟩ := hEM
  obtain ⟨L, hL⟩ := Manifold.exists_lipschitzWith_of_contMDiff (I := I) (J := I) T T.contMDiff
  let sys := mkEMSystem T.toHomeomorph L hL μ hinv α C₀ c hα hα1 hc hmix
  let η := c / (2 * ((Mdl.dim : ℝ) + 1))
  have hdim : 0 < (Mdl.dim : ℝ) + 1 := by positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hrate : η * ((Mdl.dim : ℝ) + 1) < sys.c := by
    change η * ((Mdl.dim : ℝ) + 1) < c
    have heq : η * ((Mdl.dim : ℝ) + 1) = c / 2 := by dsimp [η]; field_simp
    rw [heq]; linarith
  obtain ⟨m, hmMean, hm⟩ := ((hnormalized.eventually (eventually_lt_nhds
    (show 0 < η / 4 by positivity))).and (eventually_gt_atTop (0 : ℕ))).exists
  have hcontr : (∫ x, q m x ∂μ) < η * m / 4 := by
    rw [integral_const_mul, ← div_eq_inv_mul, div_lt_iff₀ (Nat.cast_pos.mpr hm)] at hmMean
    linarith
  obtain ⟨δ, hδ, huniform⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (hnormcont m)) 1 one_pos
  have hb (x y : M) (hy : dist y x < δ) :
      dist (sys.T^[m] y) (sys.T^[m] x) ≤ Real.exp (q m x) * dist y x := by
    apply Manifold.dist_map_le_of_norm_mfderiv_ball (I := I) (J := I)
      ((T : M → M)^[m]) (T.contMDiff.iterate m) (Real.exp_pos _) hy
    intro z hz
    have hdist := huniform (a := z) (b := x) hz
    rw [Real.dist_eq] at hdist
    have hdiff := (abs_lt.mp hdist).2
    have hexp : Real.exp (q m x) = 2 * max 1 ‖mfderiv I I ((T : M → M)^[m]) x‖ := by
      dsimp [q]
      have hn : 0 ≤ ‖mfderiv I I ((T : M → M)^[m]) x‖ :=
        norm_nonneg (mfderiv I I ((T : M → M)^[m]) x)
      rw [Real.exp_add, Real.exp_log (by norm_num),
        Real.posLog_eq_log_max_one hn, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    rw [hexp]
    linarith [le_max_left (1 : ℝ) ‖mfderiv I I ((T : M → M)^[m]) x‖,
      le_max_right (1 : ℝ) ‖mfderiv I I ((T : M → M)^[m]) x‖]
  have hmean := mean_block_growth_lower sys Mdl hatoms hη hrate hm hδ
    (hqcont m).measurable
    ((hqcont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hq0 m) hb
  exact (not_lt_of_ge hcontr.le) hmean

end RenormalisationCLT
