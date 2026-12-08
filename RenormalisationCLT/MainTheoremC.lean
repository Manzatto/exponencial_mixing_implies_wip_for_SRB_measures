import RenormalisationCLT.CitedProofs.ThirdMoment
import RenormalisationCLT.Section6Ident
import RenormalisationCLT.Section5ProdSum

/-! Theorem C: the weak invariance principle is equivalent to asymptotic independence of
the two half-paths. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal unitInterval

noncomputable section

namespace RenormalisationCLT

/-- Split a path into its two half-paths, with Brownian rescaling. -/
private def splitPath (w : PathSpace) : PathSpace × PathSpace :=
  (⟨fun t => Real.sqrt 2 * ev w ((t : ℝ) / 2),
      continuous_const.mul ((continuous_ev_time w).comp (continuous_subtype_val.div_const 2))⟩,
    ⟨fun t => Real.sqrt 2 * (ev w ((1 + (t : ℝ)) / 2) - ev w (1 / 2)),
      continuous_const.mul (((continuous_ev_time w).comp
        ((continuous_const.add continuous_subtype_val).div_const 2)).sub continuous_const)⟩)

private theorem continuous_splitPath : Continuous splitPath := by
  refine Continuous.prodMk ?_ ?_
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : PathSpace × I => Real.sqrt 2 * ev z.1 ((z.2 : ℝ) / 2))
    exact continuous_const.mul (Continuous.eval continuous_fst
      (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).div_const 2)))
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : PathSpace × I => Real.sqrt 2 *
      (ev z.1 ((1 + (z.2 : ℝ)) / 2) - ev z.1 (1 / 2)))
    exact continuous_const.mul ((Continuous.eval continuous_fst (continuous_projIcc.comp
      ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).div_const 2))).sub
        ((ident_continuous_ev_const _).comp continuous_fst))

private theorem splitPath_concat (u v : PathSpace) (hv : v 0 = 0) :
    splitPath (concat (u, v)) = (u, v) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  refine Prod.ext (ContinuousMap.ext fun t => ?_) (ContinuousMap.ext fun t => ?_)
  · change Real.sqrt 2 * ev (concat (u, v)) ((t : ℝ) / 2) = u t
    rw [ident_ev_concat _ (t := (t : ℝ) / 2) (by linarith [t.2.1]) (by linarith [t.2.2]),
      show 2 * ((t : ℝ) / 2) = (t : ℝ) by ring,
      ident_ev_of_mem u t.2.1 t.2.2, ident_ev_of_le_zero v (by linarith [t.2.2])]
    change Real.sqrt 2 * ((u t + v 0 - v 0) / Real.sqrt 2) = u t
    field_simp
    ring
  · change Real.sqrt 2 * (ev (concat (u, v)) ((1 + (t : ℝ)) / 2) -
      ev (concat (u, v)) (1 / 2)) = v t
    rw [ident_ev_concat _ (t := (1 + (t : ℝ)) / 2) (by linarith [t.2.1]) (by linarith [t.2.2]),
      ident_ev_concat _ (t := (1 : ℝ) / 2) (by norm_num) (by norm_num),
      show 2 * ((1 + (t : ℝ)) / 2) = 1 + (t : ℝ) by ring,
      show 1 + (t : ℝ) - 1 = (t : ℝ) by ring,
      ident_ev_of_one_le u (t := 1 + (t : ℝ)) (by linarith [t.2.1]), ident_ev_of_mem v t.2.1 t.2.2,
      show 2 * ((1 : ℝ) / 2) = 1 by norm_num, sub_self, ident_ev_one', ident_ev_zero']
    change Real.sqrt 2 * ((u 1 + v t - v 0) / Real.sqrt 2 -
      (u 1 + v 0 - v 0) / Real.sqrt 2) = v t
    rw [hv]
    field_simp
    ring

private theorem map_concat_map_splitPath (J : Measure (PathSpace × PathSpace))
    (h0 : ∀ᵐ p ∂J, p.2 0 = 0) : (J.map concat).map splitPath = J := by
  rw [Measure.map_map continuous_splitPath.measurable continuous_concat.measurable]
  calc
    J.map (splitPath ∘ concat) = J.map id := by
      apply Measure.map_congr
      filter_upwards [h0] with p hp using splitPath_concat p.1 p.2 hp
    _ = J := Measure.map_id

/-- The dyadic increments of a scaled Brownian law. -/
private theorem map_dyadicIncrements_brownian {P : Measure PathSpace} {s : ℝ}
    (hP : IsBrownianLaw s P) (r : ℕ) :
    P.map (dyadicIncrements r) =
      Measure.pi (fun _ : Fin (2 ^ r) => gaussianReal 0 (s ^ 2 / 2 ^ r).toNNReal) := by
  let J := ident_dyadicFinset r
  have hInc : Measurable (ident_incSel r) := (ident_incSelCLM r).continuous.measurable
  rw [ident_dyadicIncrements_eq_comp,
    ← Measure.map_map hInc (ident_measurable_evalFinset J),
    hP J (ident_dyadicFinset_le_one r), Measure.map_map hInc (by fun_prop)]
  have hscale : ident_incSel r ∘ (fun x : J → ℝ => s • x) =
      (fun x : Fin (2 ^ r) → ℝ => fun i => s * x i) ∘ ident_incSel r := by
    funext x i
    simp [ident_incSel, smul_eq_mul, mul_sub]
  rw [hscale, ← Measure.map_map (by fun_prop) hInc,
    ident_map_incSel_projectiveFamily]
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : ℝ => s * x)).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  ring

/-- Concatenating two independent Brownian paths and rescaling gives the same Brownian law. -/
private theorem brownian_renormPath {P : Measure PathSpace} [IsProbabilityMeasure P]
    {s : ℝ} (hs_nonneg : 0 ≤ s) (hP : IsBrownianLaw s P) : renormPath P = P := by
  have h0 := ident_ae_zero_of_isBrownianLaw hP
  have : IsProbabilityMeasure (renormPath P) := by unfold renormPath; infer_instance
  have hstart : ∀ᵐ w ∂(renormPath P), w 0 = 0 := by
    apply (ae_map_iff continuous_concat.measurable.aemeasurable
      (measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const)).2
    filter_upwards [(measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae h0]
      with p hp using concat_apply_zero_of p hp
  apply IsBrownianLaw.unique _ hP
  apply isBrownianLaw_of_dyadicIncrements hs_nonneg _ hstart
  intro r
  cases r with
  | zero =>
    have hEnd : P.map (fun w => w 1) = gaussianReal 0 (s ^ 2).toNNReal := by
      simpa only [NNReal.coe_one, mul_one, ident_ev_one'] using
        ident_map_eval_of_isBrownianLaw hP 1 le_rfl
    rw [ident_map_dyadicIncrements_zero _ hstart, ident_endpoint_renorm _ h0, hEnd,
      (Lemma_4_9_d (sq_nonneg s)).2]
    simp
  | succ r =>
    rw [ident_map_dyadicIncrements_renormPath _ _ r (map_dyadicIncrements_brownian hP r)]
    congr 1
    funext i
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_mk, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      div_div, pow_succ (2 : ℝ) r]

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem asymptoticIndependence_of_wip (S : Standing M) (P : ProbabilityMeasure PathSpace)
    (hP : IsBrownianLaw (Real.sqrt S.sigmaSq) (P : Measure PathSpace))
    (hconv : Tendsto S.P atTop (𝓝 P)) : S.AsymptoticallyIndependent := by
  let J (m : ℕ) := law S.μ (fun x => (S.U m x, S.V m x))
  have hsplit : P.map splitPath = P.prod P := by
    apply ProbabilityMeasure.toMeasure_injective
    change (P : Measure PathSpace).map splitPath = (P : Measure PathSpace).prod P
    let W : Measure PathSpace := P
    have hW := brownian_renormPath (Real.sqrt_nonneg _) hP
    have h0 : ∀ᵐ p ∂(W.prod W), p.2 0 = 0 :=
      (measurePreserving_snd (μ := W) (ν := W)).quasiMeasurePreserving.ae
        (ident_ae_zero_of_isBrownianLaw hP)
    calc
      W.map splitPath = (renormPath W).map splitPath := congrArg (fun ν => ν.map splitPath) hW.symm
      _ = W.prod W := map_concat_map_splitPath _ h0
  have hdouble : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 2 * m by omega) tendsto_id
  have hJ : Tendsto J atTop (𝓝 (P.prod P)) := by
    rw [← hsplit]
    refine (((ProbabilityMeasure.continuous_map continuous_splitPath).tendsto P).comp
      (hconv.comp hdouble)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    apply ProbabilityMeasure.toMeasure_injective
    change ((S.P (2 * m) : Measure PathSpace)).map splitPath = (J m : Measure _)
    rw [Lemma_4_1_law S m hm]
    apply map_concat_map_splitPath
    refine (ae_map_iff ((S.measurable_U m).prodMk (S.measurable_V m)).aemeasurable
      (measurableSet_eq_fun ((continuous_eval_const 0).measurable.comp measurable_snd)
        measurable_const)).2 ?_
    exact Eventually.of_forall fun x => polygonal_zero _ _ m x
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto (P, P)).comp
    (hconv.prodMk_nhds hconv)
  have hJdist := dBL_tendsto_zero_of_tendsto J (P.prod P) hJ
  have hPdist := dBL_tendsto_zero_of_tendsto (fun m => (S.P m).prod (S.P m)) (P.prod P) hprod
  refine squeeze_zero (fun _ => dBL_nonneg _ _) (fun m => ?_) (by simpa using hJdist.add hPdist)
  let Q := (P.prod P : Measure (PathSpace × PathSpace))
  let Qm := ((S.P m).prod (S.P m) : Measure (PathSpace × PathSpace))
  change dBL (J m : Measure _) Qm ≤ dBL (J m : Measure _) Q + dBL Qm Q
  rw [dBL_comm Qm Q]
  exact dBL_triangle _ _ _

/-- (AI) in the paper's sum metric is equivalent to (AI) in the max metric. -/
theorem Standing.asymptoticallyIndependent_iff_prodSum (S : Standing M) :
    S.AsymptoticallyIndependent ↔
      Tendsto (fun m : ℕ => dBLProdSum (S.μ.map (fun x => (S.U m x, S.V m x)))
        ((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace))) atTop (𝓝 0) := by
  unfold Standing.AsymptoticallyIndependent
  let P (m : ℕ) := S.μ.map (fun x => (S.U m x, S.V m x))
  let Q (m : ℕ) := (S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace)
  have h₁ (m : ℕ) : dBL (P m) (Q m) ≤ 2 * dBLProdSum (P m) (Q m) :=
    (dBLNormOne_bounds _ _).2.trans (mul_le_mul_of_nonneg_left (dBLProdSum_bounds _ _).1 (by norm_num))
  have h₂ (m : ℕ) : dBLProdSum (P m) (Q m) ≤ 2 * dBL (P m) (Q m) :=
    (dBLProdSum_bounds _ _).2.trans (mul_le_mul_of_nonneg_left (dBLNormOne_bounds _ _).1 (by norm_num))
  constructor
  · intro h
    have hb := h.const_mul (2 : ℝ)
    rw [mul_zero] at hb
    exact squeeze_zero (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) h₂ hb
  · intro h
    have hb := h.const_mul (2 : ℝ)
    rw [mul_zero] at hb
    exact squeeze_zero (fun _ => dBL_nonneg _ _) h₁ hb

/-- Under the standing hypotheses, asymptotic independence of the two half-paths is equivalent to the
weak invariance principle with the Green–Kubo variance. In each block, `t : I` is the
time within the path and `m` is the block length. -/
theorem asymptoticallyIndependent_iff_wip (S : Standing M) :
    let U (m : ℕ) (x : M) : PathSpace :=
      ⟨fun t : I => S.W m (S.T.symm^[m] x) t, (S.W m (S.T.symm^[m] x)).continuous⟩
    let V (m : ℕ) (x : M) : PathSpace :=
      ⟨fun t : I => S.W m x t, (S.W m x).continuous⟩
    (Tendsto (fun m : ℕ => dBLProdSum (S.μ.map (fun x => (U m x, V m x)))
      ((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace))) atTop (𝓝 0)) ↔
    ∃ P : ProbabilityMeasure PathSpace,
      IsBrownianLaw (Real.sqrt S.sigmaSq) (P : Measure PathSpace) ∧ Tendsto S.P atTop (𝓝 P) := by
  exact S.asymptoticallyIndependent_iff_prodSum.symm.trans
    ⟨fun h => (limitLaws_of_asymptoticIndependence S h).2.2.2,
      fun ⟨P, hP, hconv⟩ => asymptoticIndependence_of_wip S P hP hconv⟩

/-- The scalar central limit theorem under asymptotic independence in the sum metric. -/
theorem clt_of_asymptoticallyIndependent_prodSum (S : Standing M)
    (hAI : Tendsto (fun m : ℕ => dBLProdSum (S.μ.map (fun x => (S.U m x, S.V m x)))
      ((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => law S.μ (fun x => S.Sn n x / Real.sqrt n))
      atTop (𝓝 (gaussian S.sigmaSq)) :=
  (limitLaws_of_asymptoticIndependence S (S.asymptoticallyIndependent_iff_prodSum.mpr hAI)).2.2.1


section PathLawCriterion

variable (P : ℕ → ProbabilityMeasure PathSpace) (J : ℕ → ProbabilityMeasure (PathSpace × PathSpace))

/-- Adjacent half-paths become independent in bounded Lipschitz distance. -/
def PathHalvesIndependent : Prop :=
  Tendsto (fun m => dBL (J m : Measure (PathSpace × PathSpace)) ((P m).prod (P m) : Measure (PathSpace × PathSpace))) atTop (𝓝 0)

private theorem path_chain (hCompact : IsCompact (closure (range P)))
    (hStart : ∀ n, ∀ᵐ w ∂(P n : Measure PathSpace), w 0 = 0)
    (hDouble : ∀ m ≥ 1, P (2 * m) = (J m).map concat)
    (hOdd : Tendsto (fun n => dBL (P (2 * (n / 2)) : Measure PathSpace) (P n : Measure PathSpace)) atTop (𝓝 0))
    (hAI : PathHalvesIndependent P J) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : ℕ → ProbabilityMeasure PathSpace,
      (∀ r : ℕ, Tendsto (fun l => P (n (φ l) / 2 ^ r)) atTop (𝓝 (Q r))) ∧
      (∀ r : ℕ, (Q r : Measure PathSpace) = renormPath (Q (r + 1) : Measure PathSpace)) ∧
      (∀ r : ℕ, ∀ᵐ w ∂(Q r : Measure PathSpace), w 0 = 0) := by
  have hK : IsCompact (Set.pi univ fun _ : ℕ => closure (range P)) :=
    isCompact_univ_pi fun _ => hCompact
  obtain ⟨Q, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun l (r : ℕ) => P (n l / 2 ^ r))
    (fun l => Set.mem_univ_pi.2 fun r => subset_closure ⟨_, rfl⟩)
  have hQ r : Tendsto (fun l => P (n (φ l) / 2 ^ r)) atTop (𝓝 (Q r)) :=
    (tendsto_pi_nhds.1 hlim) r
  have hk := hn.comp hφ.tendsto_atTop
  refine ⟨φ, hφ, Q, hQ, ?_, ?_⟩
  · intro r
    let m (l : ℕ) := n (φ l) / 2 ^ (r + 1)
    let N (l : ℕ) := n (φ l) / 2 ^ r
    have hm : Tendsto m atTop atTop := fixed_tendsto_div_const hk _ (by positivity)
    have hN : Tendsto N atTop atTop := fixed_tendsto_div_const hk _ (by positivity)
    have hNm l : N l / 2 = m l := by simp [N, m, Nat.div_div_eq_div_mul, pow_succ]
    have hPr : Tendsto (fun l => P (m l)) atTop (𝓝 (Q (r + 1))) := hQ (r + 1)
    have hprod := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hPr.prodMk_nhds hPr)
    have hJ := Lemma_2_2_b _ _ _ hprod ((hAI.comp hm).congr fun l => dBL_comm _ _)
    have hEven : Tendsto (fun l => P (2 * m l)) atTop
        (𝓝 (((Q (r + 1)).prod (Q (r + 1))).map concat)) := by
      refine (((ProbabilityMeasure.continuous_map continuous_concat).tendsto _).comp hJ).congr' ?_
      filter_upwards [hm.eventually_ge_atTop 1] with l hl using (hDouble (m l) hl).symm
    have hOdd' := (hOdd.comp hN).congr (f₂ := fun l => dBL (P (2 * m l) : Measure PathSpace) (P (N l) : Measure PathSpace))
      (fun l => by simp only [Function.comp_apply, hNm])
    have heq := tendsto_nhds_unique (hQ r) (Lemma_2_2_b _ _ _ hEven hOdd')
    rw [heq]
    simp [renormPath]
  · intro r
    have hF : IsClosed {w : PathSpace | w 0 = 0} :=
      isClosed_eq (continuous_eval_const 0) continuous_const
    have hOne (N : ℕ) : (P N : Measure PathSpace) {w | w 0 = 0} = 1 := by
      rw [← prob_compl_eq_zero_iff hF.measurableSet]
      exact ae_iff.mp (hStart N)
    have hLim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hQ r) hF
    simp only [hOne, limsup_const] at hLim
    have heq : (Q r : Measure PathSpace) {w | w 0 = 0} = 1 := le_antisymm prob_le_one hLim
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hF.measurableSet).mpr heq

/-- The law-level form of Theorem C, with a compact family of laws and uniform endpoint
third moments in place of exponential mixing. -/
theorem pathHalvesIndependent_iff_brownian
    (hCompact : IsCompact (closure (range P)))
    (hStart : ∀ n, ∀ᵐ w ∂(P n : Measure PathSpace), w 0 = 0)
    (hJStart : ∀ m, ∀ᵐ z ∂(J m : Measure (PathSpace × PathSpace)), z.2 0 = 0)
    (hDouble : ∀ m ≥ 1, P (2 * m) = (J m).map concat)
    (hOdd : Tendsto (fun n => dBL (P (2 * (n / 2)) : Measure PathSpace) (P n : Measure PathSpace)) atTop (𝓝 0))
    (hThird : ∃ C : ℝ, ∀ n, Integrable (fun w : PathSpace => |w 1| ^ 3) (P n : Measure PathSpace) ∧
      ∫ w, |w 1| ^ 3 ∂(P n : Measure PathSpace) ≤ C)
    (hMean : ∀ n, ∫ w, w 1 ∂(P n : Measure PathSpace) = 0)
    {v : ℝ} (hv : 0 ≤ v)
    (hVar : Tendsto (fun n => ∫ w, (w 1) ^ 2 ∂(P n : Measure PathSpace)) atTop (𝓝 v)) :
    PathHalvesIndependent P J ↔ ∃ Q : ProbabilityMeasure PathSpace,
      IsBrownianLaw (Real.sqrt v) (Q : Measure PathSpace) ∧ Tendsto P atTop (𝓝 Q) := by
  constructor
  · intro hAI
    obtain ⟨C, hC⟩ := hThird
    have key (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
        ∃ φ : ℕ → ℕ, ∃ Q : ProbabilityMeasure PathSpace,
          IsBrownianLaw (Real.sqrt v) (Q : Measure PathSpace) ∧
          Tendsto (fun l => P (n (φ l))) atTop (𝓝 Q) := by
      obtain ⟨φ, hφ, Q, hQ, hrec, h0⟩ := path_chain P J hCompact hStart hDouble hOdd hAI n hn
      let ν (r : ℕ) := (Q r).map (fun w : PathSpace => w 1)
      have hm (r : ℕ) : (ν r : Measure ℝ) ∈ Mset v ∧ ∫ x, |x| ^ 3 ∂(ν r : Measure ℝ) ≤ C := by
        let N (l : ℕ) := n (φ l) / 2 ^ r
        have hN : Tendsto N atTop atTop :=
          fixed_tendsto_div_const (hn.comp hφ.tendsto_atTop) _ (by positivity)
        have he (l : ℕ) : AEMeasurable (fun w : PathSpace => w 1) (P (N l) : Measure PathSpace) :=
          ident_continuous_eval_one.measurable.aemeasurable
        let laws (l : ℕ) := (P (N l)).map (fun w : PathSpace => w 1)
        have hConv : Tendsto laws atTop (𝓝 (ν r)) :=
          ((ProbabilityMeasure.continuous_map ident_continuous_eval_one).tendsto _).comp (hQ r)
        have hCube : Continuous (fun x : ℝ => |x| ^ 3) := continuous_abs.pow 3
        have hi l : Integrable (fun x : ℝ => |x| ^ 3) (laws l : Measure ℝ) := by
          change Integrable _ ((P (N l) : Measure PathSpace).map (fun w => w 1))
          rw [integrable_map_measure hCube.aestronglyMeasurable (he l)]
          exact (hC _).1
        have hB l : ∫ x, |x| ^ 3 ∂(laws l : Measure ℝ) ≤ C := by
          change (∫ x, |x| ^ 3 ∂((P (N l) : Measure PathSpace).map (fun w => w 1))) ≤ C
          rw [integral_map (he l) hCube.aestronglyMeasurable]
          exact (hC _).2
        obtain ⟨⟨hi', hB'⟩, hMom⟩ := CitedProofs.moments_of_tendsto_of_thirdMoment hConv C hi hB
        refine ⟨⟨inferInstance, hi', ?_, ?_⟩, hB'⟩
        · have h1 := hMom 1 (by decide) (by decide)
          simp only [pow_one] at h1
          refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr ?_)
          intro l
          change 0 = ∫ x, x ∂((P (N l) : Measure PathSpace).map (fun w => w 1))
          rw [integral_map (he l) (show Continuous (fun x : ℝ => x) from continuous_id).aestronglyMeasurable, hMean]
        · refine tendsto_nhds_unique (hMom 2 (by decide) (by decide)) ((hVar.comp hN).congr ?_)
          intro l
          change (∫ w, (w 1) ^ 2 ∂(P (N l) : Measure PathSpace)) =
            ∫ x, x ^ 2 ∂((P (N l) : Measure PathSpace).map (fun w => w 1))
          rw [integral_map (he l) (continuous_pow 2).aestronglyMeasurable]
      have hRecν (r : ℕ) : (ν r : Measure ℝ) = renorm (ν (r + 1) : Measure ℝ) := by
        change ((Q r : Measure PathSpace).map (fun w => w 1)) =
          renorm ((Q (r + 1) : Measure PathSpace).map (fun w => w 1))
        rw [hrec r]
        exact ident_endpoint_renorm _ (h0 _)
      have hg (r : ℕ) : (Q r : Measure PathSpace).map (fun w => w 1) = gaussianReal 0 v.toNNReal :=
        ident_gaussian_of_chain hv (fun r => (ν r : Measure ℝ)) (fun r => (hm r).1)
          (fun r => (hm r).2) hRecν r
      refine ⟨φ, Q 0, ?_, by simpa using hQ 0⟩
      refine isBrownianLaw_of_dyadicIncrements (Real.sqrt_nonneg _) _ (h0 0) fun r => ?_
      rw [Lemma_4_12 Q hrec h0 0 r, zero_add, hg r, gaussianReal_map_div_const]
      congr 1
      funext i
      congr 1
      · simp
      · apply NNReal.eq
        rw [NNReal.coe_div, NNReal.coe_mk, Real.coe_toNNReal _ hv, Real.coe_toNNReal _ (by positivity),
          Real.sq_sqrt hv, Real.sq_sqrt (by positivity)]
    obtain ⟨-, Q, hQB, -⟩ := key id tendsto_id
    refine ⟨Q, hQB, Filter.tendsto_of_subseq_tendsto fun n hn => ?_⟩
    obtain ⟨φ, R, hRB, hR⟩ := key n hn
    have heq : R = Q := ProbabilityMeasure.toMeasure_injective (IsBrownianLaw.unique hRB hQB)
    exact ⟨φ, heq ▸ hR⟩
  · rintro ⟨Q, hQ, hconv⟩
    have hSplit : Q.map splitPath = Q.prod Q := by
      apply ProbabilityMeasure.toMeasure_injective
      change (Q : Measure PathSpace).map splitPath = (Q : Measure PathSpace).prod Q
      conv_lhs => rw [← brownian_renormPath (Real.sqrt_nonneg v) hQ]
      exact map_concat_map_splitPath _
        ((measurePreserving_snd (μ := (Q : Measure PathSpace)) (ν := (Q : Measure PathSpace))).quasiMeasurePreserving.ae
          (ident_ae_zero_of_isBrownianLaw hQ))
    have hdouble : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m => show m ≤ 2 * m by omega) tendsto_id
    have hJ : Tendsto J atTop (𝓝 (Q.prod Q)) := by
      rw [← hSplit]
      refine (((ProbabilityMeasure.continuous_map continuous_splitPath).tendsto Q).comp
        (hconv.comp hdouble)).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      apply ProbabilityMeasure.toMeasure_injective
      change ((P (2 * m) : Measure PathSpace)).map splitPath = (J m : Measure (PathSpace × PathSpace))
      rw [hDouble m hm]
      exact map_concat_map_splitPath _ (hJStart m)
    have hProd := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hconv.prodMk_nhds hconv)
    have hJdist := dBL_tendsto_zero_of_tendsto J (Q.prod Q) hJ
    have hPdist := dBL_tendsto_zero_of_tendsto (fun m => (P m).prod (P m)) (Q.prod Q) hProd
    refine squeeze_zero (fun _ => dBL_nonneg _ _) (fun m => ?_) (by simpa using hJdist.add hPdist)
    exact (dBL_triangle (J m : Measure (PathSpace × PathSpace))
      ((Q : Measure PathSpace).prod (Q : Measure PathSpace))
      ((P m : Measure PathSpace).prod (P m : Measure PathSpace))).trans_eq
      (congrArg (dBL (J m : Measure (PathSpace × PathSpace)) _ + ·) (dBL_comm _ _))

end PathLawCriterion

end RenormalisationCLT
