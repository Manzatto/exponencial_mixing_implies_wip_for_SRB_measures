import RenormalisationCLT.Section6Ident
import RenormalisationCLT.Section5ProdSum

/-! Theorem C: the weak invariance principle is equivalent to asymptotic independence of
the two half-paths. -/

open MeasureTheory ProbabilityTheory Filter Topology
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

end RenormalisationCLT
