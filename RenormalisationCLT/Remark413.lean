import RenormalisationCLT.Section6Ident
import RenormalisationCLT.Section5ProdSum

/-! The scalar renormalisation criterion of Remark 4.13. -/

open Filter MeasureTheory ProbabilityTheory Set Topology

noncomputable section

namespace RenormalisationCLT

private def averagePair (p : ℝ × ℝ) : ℝ := (p.1 + p.2) / Real.sqrt 2

private theorem continuous_averagePair : Continuous averagePair := by
  unfold averagePair
  fun_prop

private def renormLaw (P : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (P.prod P).map averagePair

@[simp] private theorem coe_renormLaw (P : ProbabilityMeasure ℝ) :
    (renormLaw P : Measure ℝ) = renorm (P : Measure ℝ) := rfl

private theorem continuous_renormLaw : Continuous renormLaw :=
  (ProbabilityMeasure.continuous_map continuous_averagePair).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private def endpointLaw (S : Standing M) (n : ℕ) : ProbabilityMeasure ℝ :=
  law S.μ (fun x => S.Sn n x / Real.sqrt n)

private theorem endpointLaw_odd_bound (S : Standing M) (n : ℕ) (hn : 2 ≤ n)
    (a : ℝ) (ha : ∀ x, |S.f x| ≤ a) :
    dBL (endpointLaw S (2 * (n / 2)) : Measure ℝ) (endpointLaw S n : Measure ℝ) ≤
      2 * a / Real.sqrt n := by
  rw [dBL_comm]
  change dBL (S.μ.map (fun x => S.Sn n x / Real.sqrt n))
    (S.μ.map (fun x => S.Sn (2 * (n / 2)) x / Real.sqrt (2 * (n / 2) : ℕ))) ≤ _
  rw [S.ident_endpoint_eq n, S.ident_endpoint_eq (2 * (n / 2))]
  have hdist (x : M) : dist (((fun w : PathSpace => w 1) ∘ S.W n) x)
      (((fun w : PathSpace => w 1) ∘ S.W (2 * (n / 2))) x) ≤ 2 * a / Real.sqrt n :=
    (dist_ev_le (S.W n x) (S.W (2 * (n / 2)) x) 1).trans ((Lemma_4_2 S n hn a ha).1 x)
  have h₁ := ident_continuous_eval_one.comp (S.continuous_W n)
  have h₂ := ident_continuous_eval_one.comp (S.continuous_W (2 * (n / 2)))
  refine (Lemma_2_2_c S.μ _ _ h₁.measurable.aemeasurable h₂.measurable.aemeasurable
    ((h₁.dist h₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans ?_
  simpa only [integral_const, probReal_univ, one_smul] using
    (integral_mono_of_nonneg (μ := S.μ) (Eventually.of_forall fun _ => dist_nonneg)
      (integrable_const (2 * a / Real.sqrt n)) (Eventually.of_forall hdist))

/-- The Green–Kubo CLT is equivalent to asymptotic consistency under scalar doubling. -/
theorem Standing.clt_iff_scalarRenorm (S : Standing M) :
    Tendsto (fun n : ℕ => law S.μ (fun x => S.Sn n x / Real.sqrt n))
        atTop (𝓝 (gaussian S.sigmaSq)) ↔
      Tendsto (fun m : ℕ => dBL (law S.μ (fun x => S.Sn (2 * m) x / Real.sqrt (2 * m : ℕ)))
        (renorm (law S.μ (fun x => S.Sn m x / Real.sqrt m) : Measure ℝ))) atTop (𝓝 0) := by
  change Tendsto (endpointLaw S) atTop (𝓝 (gaussian S.sigmaSq)) ↔
    Tendsto (fun m => dBL (endpointLaw S (2 * m) : Measure ℝ)
      (renormLaw (endpointLaw S m) : Measure ℝ)) atTop (𝓝 0)
  have hσ := (Lemma_2_6 S).2.1
  constructor
  · intro hCLT
    have hEven : Tendsto (fun m : ℕ => endpointLaw S (2 * m)) atTop
        (𝓝 (gaussian S.sigmaSq)) := hCLT.comp (tendsto_atTop.2 fun b =>
      (eventually_ge_atTop b).mono fun m hm => by omega)
    have hFix : renormLaw (gaussian S.sigmaSq) = gaussian S.sigmaSq :=
      ProbabilityMeasure.toMeasure_injective (Lemma_4_9_d hσ).2
    have hRenorm := (continuous_renormLaw.tendsto _).comp hCLT
    rw [hFix] at hRenorm
    have h1 := (Theorem_2_1_dBL _ _).mp hEven
    have h2 := (Theorem_2_1_dBL _ _).mp hRenorm
    have hSum := h1.add h2
    rw [add_zero] at hSum
    refine squeeze_zero (fun _ => dBL_nonneg _ _) (fun m => ?_) hSum
    simp only [Function.comp_apply]
    rw [dBL_comm ((renormLaw (endpointLaw S m) : Measure ℝ))]
    exact dBL_triangle _ _ _
  · intro hDefect
    refine Filter.tendsto_of_subseq_tendsto fun n hn => ?_
    obtain ⟨φ, hφ, P, hP⟩ := fixed_diagonal S n
    let k := n ∘ φ
    have hk : Tendsto k atTop atTop := hn.comp hφ.tendsto_atTop
    let Q (r : ℕ) := (P r).map (fun w : PathSpace => w 1)
    have hQ (r : ℕ) : Tendsto (fun l => endpointLaw S (k l / 2 ^ r)) atTop (𝓝 (Q r)) :=
      ((ProbabilityMeasure.continuous_map ident_continuous_eval_one).tendsto _ |>.comp (hP r)).congr
        (fun l => S.ident_map_P_endpoint _)
    have hrec (r : ℕ) : (Q r : Measure ℝ) = renorm (Q (r + 1) : Measure ℝ) := by
      let N (l : ℕ) := k l / 2 ^ r
      let m (l : ℕ) := k l / 2 ^ (r + 1)
      have hNm (l : ℕ) : N l / 2 = m l := by simp [N, m, pow_succ, Nat.div_div_eq_div_mul]
      have hN := fixed_tendsto_div_const hk (2 ^ r) (by positivity)
      have hm := fixed_tendsto_div_const hk (2 ^ (r + 1)) (by positivity)
      have hR : Tendsto (fun l => renormLaw (endpointLaw S (m l))) atTop
          (𝓝 (renormLaw (Q (r + 1)))) := (continuous_renormLaw.tendsto _).comp (hQ (r + 1))
      have hEven : Tendsto (fun l => endpointLaw S (2 * m l)) atTop
          (𝓝 (renormLaw (Q (r + 1)))) :=
        Lemma_2_2_b _ _ _ hR ((hDefect.comp hm).congr fun l => dBL_comm _ _)
      obtain ⟨-, a, -, -, -, -, ha, -⟩ := S.f_holder
      have hOdd : Tendsto (fun l => dBL (endpointLaw S (2 * m l) : Measure ℝ)
          (endpointLaw S (N l) : Measure ℝ)) atTop (𝓝 0) := by
        have hlim : Tendsto (fun l => 2 * a / Real.sqrt (N l)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
        refine squeeze_zero' (Eventually.of_forall fun _ => dBL_nonneg _ _) ?_ hlim
        filter_upwards [hN.eventually_ge_atTop 2] with l hl
        rw [← hNm l]
        exact endpointLaw_odd_bound S (N l) hl a ha
      exact congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ))
        (tendsto_nhds_unique (hQ r) (Lemma_2_2_b _ _ _ hEven hOdd))
    obtain ⟨M₄, hM₄⟩ := (Corollary_3_3 S).2.2
    have hMom (r : ℕ) := S.ident_endpoint_limit (fun l => k l / 2 ^ r)
      (fixed_tendsto_div_const hk (2 ^ r) (by positivity)) (P r) (hP r) M₄ hM₄
    have hThird (r : ℕ) : ∫ x, |x| ^ 3 ∂(Q r : Measure ℝ) ≤ 1 + M₄ := by
      obtain ⟨hM, hi, hbound⟩ := hMom r
      have := hM.1
      calc ∫ x, |x| ^ 3 ∂(Q r : Measure ℝ) ≤ ∫ x, (1 + x ^ 4) ∂(Q r : Measure ℝ) :=
            integral_mono hM.2.1 ((integrable_const _).add hi) ident_abs_pow_three_le_one_add_pow_four
        _ ≤ 1 + M₄ := by
          change (∫ x, (1 + x ^ 4) ∂((P r : Measure PathSpace).map (fun w => w 1))) ≤ 1 + M₄
          rw [integral_add (integrable_const _) hi]
          simpa using hbound
    have hGaussian : Q 0 = gaussian S.sigmaSq := ProbabilityMeasure.toMeasure_injective
      (ident_gaussian_of_chain hσ (fun r => (Q r : Measure ℝ))
        (fun r => (hMom r).1) hThird hrec 0)
    refine ⟨φ, ?_⟩
    simpa [hGaussian, k, Function.comp_def] using hQ 0

private theorem dBL_map_averagePair_le (P Q : Measure (ℝ × ℝ))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    dBL (P.map averagePair) (Q.map averagePair) ≤ dBLProdSumSeparate P Q := by
  have hBound : BddAbove (range fun F : BLProdSum ℝ ℝ =>
      |∫ x, (F : ℝ × ℝ → ℝ) x ∂P - ∫ x, (F : ℝ × ℝ → ℝ) x ∂Q|) := by
    refine ⟨P.real univ + Q.real univ, ?_⟩
    rintro _ ⟨F, rfl⟩
    have h (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] : |∫ x, (F : ℝ × ℝ → ℝ) x ∂ν| ≤
        ν.real univ := by
      simpa [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le_const (μ := ν) (f := (F : ℝ × ℝ → ℝ)) (C := 1)
          (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using F.2.1 x))
    exact (abs_sub _ _).trans (add_le_add (h P) (h Q))
  have := BL1_nonempty (X := ℝ)
  refine ciSup_le fun F => ?_
  have hTest : (F : ℝ → ℝ) ∘ averagePair ∈ BLProdSum ℝ ℝ := by
    refine ⟨fun x => F.2.1 _, fun x y => ?_⟩
    have hLip := F.2.2.dist_le_mul (averagePair x) (averagePair y)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hLip
    refine hLip.trans ?_
    have hs : 1 ≤ Real.sqrt 2 := by simp
    rw [averagePair, averagePair, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.dist_eq, Real.dist_eq]
    calc
      _ ≤ |x.1 + x.2 - (y.1 + y.2)| := div_le_self (abs_nonneg _) hs
      _ = |(x.1 - y.1) + (x.2 - y.2)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  rw [integral_map continuous_averagePair.measurable.aemeasurable
      (continuous_of_mem_BL1 F.2).aestronglyMeasurable,
    integral_map continuous_averagePair.measurable.aemeasurable
      (continuous_of_mem_BL1 F.2).aestronglyMeasurable]
  exact le_ciSup hBound ⟨_, hTest⟩

/-- The renormalisation defect is bounded by the independence defect of the two endpoints. -/
theorem Standing.scalarRenorm_le_endpointDependence (S : Standing M) (m : ℕ) (hm : 1 ≤ m) :
    dBL (law S.μ (fun x => S.Sn (2 * m) x / Real.sqrt (2 * m : ℕ)))
      (renorm (law S.μ (fun x => S.Sn m x / Real.sqrt m) : Measure ℝ)) ≤
    dBLProdSumSeparate
      (S.μ.map (fun x => (S.Sn m (S.T.symm^[m] x) / Real.sqrt m, S.Sn m x / Real.sqrt m)))
      ((law S.μ (fun x => S.Sn m x / Real.sqrt m) : Measure ℝ).prod
        (law S.μ (fun x => S.Sn m x / Real.sqrt m) : Measure ℝ)) := by
  let X (n : ℕ) (x : M) := S.Sn n x / Real.sqrt n
  let pair (x : M) := (X m (S.T.symm^[m] x), X m x)
  have hPair : Measurable pair := ((S.ident_continuous_endpoint m).comp
    (S.T.symm.continuous.iterate m)).measurable.prodMk (S.ident_continuous_endpoint m).measurable
  have heq : averagePair ∘ pair = X (2 * m) ∘ S.T.symm^[m] := by
    funext x
    have h := congrArg (fun w : PathSpace => w 1) (Lemma_4_1 S m hm x)
    rw [ident_concat_apply_one_eq] at h
    simpa [averagePair, pair, X, Standing.U, Standing.V, Standing.W, Standing.Sn,
      polygonal_one, polygonal_zero] using h.symm
  have hInv : MeasurePreserving (S.T.symm^[m]) S.μ S.μ :=
    (MeasurePreserving.symm S.T.toMeasurableEquiv S.inv).iterate m
  have hMap : (S.μ.map pair).map averagePair = S.μ.map (X (2 * m)) := by
    rw [Measure.map_map continuous_averagePair.measurable hPair, heq,
      ← Measure.map_map (S.ident_continuous_endpoint _).measurable hInv.measurable, hInv.map_eq]
  change dBL (S.μ.map (X (2 * m))) (((S.μ.map (X m)).prod (S.μ.map (X m))).map averagePair) ≤ _
  rw [← hMap]
  exact dBL_map_averagePair_le _ _

end RenormalisationCLT
