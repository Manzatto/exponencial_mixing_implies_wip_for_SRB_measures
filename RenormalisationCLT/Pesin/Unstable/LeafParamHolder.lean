import RenormalisationCLT.Pesin.Unstable.LeafParamSmooth
import RenormalisationCLT.Pesin.Unstable.ChartsTransition
import RenormalisationCLT.Pesin.Unstable.ManifoldHolderCalculus

/-! Hölder regularity of the assembled unstable leaf. -/

open Set Filter Topology Metric Manifold
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.PesinUnstable

open PesinCore DominatedSystem Charts

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [FiniteDimensional ℝ U]
  {sys : DominatedSystem U S}

private theorem holder_fderiv_gpt (r : sys.Rate) (hC : ∀ n, ContDiff ℝ 1 (sys.h n))
    (hθ : sys.theta < 1) {β : ℝ} (n : ℤ)
    (h : ∀ u, LocHolderAt (fderiv ℝ (graphMap r n)) β u) (a : U) :
    LocHolderAt (fderiv ℝ (gpt r n)) β a := by
  have hd (u : U) : fderiv ℝ (gpt r n) u =
      (ContinuousLinearMap.id ℝ U).prod (fderiv ℝ (graphMap r n) u) := by
    exact ((hasFDerivAt_id u).prodMk
      (((contDiff_graphMap r hC hθ n).differentiable one_ne_zero u).hasFDerivAt)).fderiv
  obtain ⟨C, hC₀, V, hV, hV'⟩ := h a
  refine ⟨C, hC₀, V, hV, fun u hu v hv => ?_⟩
  rw [hd u, hd v, show (ContinuousLinearMap.id ℝ U).prod (fderiv ℝ (graphMap r n) u) -
      (ContinuousLinearMap.id ℝ U).prod (fderiv ℝ (graphMap r n) v) =
      (0 : U →L[ℝ] U).prod (fderiv ℝ (graphMap r n) u - fderiv ℝ (graphMap r n) v) by
        ext w <;> simp]
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact hV' u hu v hv

private theorem holder_fderiv_pre (r : sys.Rate) (hC : ∀ n, ContDiff ℝ 1 (sys.h n))
    (hθ : sys.theta < 1) {β : ℝ} (hβ : 0 ≤ β)
    (hF : ∀ n p, LocHolderAt (fderiv ℝ (sys.F n)) β p)
    (hG : ∀ n u, LocHolderAt (fderiv ℝ (graphMap r n)) β u)
    (n : ℤ) (u : U) : LocHolderAt (fderiv ℝ (pre r n)) β u := by
  let f := (ContinuousLinearMap.fst ℝ U S) ∘ sys.F n ∘ gpt r n
  have hCs : ContDiff ℝ 1 (sys.F n) := by rw [F_eq]; exact (sys.J n).contDiff.add (hC n)
  have hCg : ContDiff ℝ 1 (gpt r n) := contDiff_id.prodMk (contDiff_graphMap r hC hθ n)
  have hCf : ContDiff ℝ 1 f := (ContinuousLinearMap.fst ℝ U S).contDiff.comp (hCs.comp hCg)
  have hCp : ContDiff ℝ 1 (pre r n) := contDiff_iff_contDiffAt.mpr
    (fun w => (smooth_pre r hC hθ n w).choose_spec.2)
  have hLeft : Function.LeftInverse f (pre r n) := fun w => congrArg Prod.fst (F_gpt_pre r n w)
  have hDiff : ∀ w, ∃ e : U ≃L[ℝ] U, HasFDerivAt (pre r n) (e : U →L[ℝ] U) w :=
    fun w => let h := smooth_pre r hC hθ n w; ⟨h.choose, h.choose_spec.1⟩
  apply LocHolderAt.fderiv_inverse hβ hCf hCp hLeft hDiff
  apply LocHolderAt.fderiv_comp hβ (ContinuousLinearMap.fst ℝ U S).contDiff.contDiffAt
    ((hCs.comp hCg).contDiffAt)
  · refine (LocHolderAt.const (ContinuousLinearMap.fst ℝ U S)
      ((sys.F n ∘ gpt r n) (pre r n u))).congr ?_
    exact Eventually.of_forall (fun _ => (ContinuousLinearMap.fst ℝ U S).hasFDerivAt.fderiv.symm)
  · exact LocHolderAt.fderiv_comp hβ hCs.contDiffAt hCg.contDiffAt (hF n _)
      (holder_fderiv_gpt r hC hθ n (hG n) _)

private theorem holder_fderiv_preIter (r : sys.Rate) (hC : ∀ n, ContDiff ℝ 1 (sys.h n))
    (hθ : sys.theta < 1) {β : ℝ} (hβ : 0 ≤ β)
    (hF : ∀ n p, LocHolderAt (fderiv ℝ (sys.F n)) β p)
    (hG : ∀ n u, LocHolderAt (fderiv ℝ (graphMap r n)) β u)
    (k : ℕ) (u : U) : LocHolderAt (fderiv ℝ (preIter r k)) β u := by
  induction k with
  | zero =>
    exact (LocHolderAt.const (ContinuousLinearMap.id ℝ U) u).congr
      (Eventually.of_forall fun w => (hasFDerivAt_id w).fderiv.symm)
  | succ k ih =>
    exact LocHolderAt.fderiv_comp hβ (smooth_pre r hC hθ _ _).choose_spec.2
      (smooth_preIter r hC hθ k u).choose_spec.2
      (holder_fderiv_pre r hC hθ hβ hF hG _ _) ih

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 650000 in
/-- Under full-exponent bounds on the cut-off dynamics and the graphs, the
assembled immersion retains the Hölder exponent in manifold coordinates. -/
theorem leafParamOnRadii_isC1PlusHolder (r : sys.Rate)
    (hC : ∀ n, ContDiff ℝ 1 (sys.h n)) (hθ : sys.theta < 1)
    {β : ℝ} (F : Pesin.C1PlusHolderDiffeo I M β)
    (hF : ∀ n p, LocHolderAt (fderiv ℝ (sys.F n)) β p)
    (hG : ∀ n u, LocHolderAt (fderiv ℝ (graphMap r n)) β u)
    {Φ : ℤ → U × S → M} {ρ : ℕ → ℝ} {η : ℝ}
    (hs : ∀ k, Real.exp (-η) * ρ k ≤ ρ (k + 1))
    (hR : RealizesOnBackwardRadii r F.toHomeomorph.toEquiv Φ ρ)
    (hη : η < r.γ) (hρ : 0 < ρ 0)
    (hΦ : ∀ k : ℕ, ∃ (c x : M) (L : (U × S) ≃L[ℝ] E),
      Φ (-(k : ℤ)) = affineChart I c x L ∧ ball 0 (ρ k) ⊆ (affineChart I c x L).source) :
    Pesin.IsC1PlusHolder 𝓘(ℝ, U) I β (leafParamOnRadii r F.toHomeomorph.toEquiv Φ ρ) := by
  let P := leafParamOnRadii r F.toHomeomorph.toEquiv Φ ρ
  rw [Pesin.isC1PlusHolder_iff_locHolderAt]
  refine ⟨(leafParamOnRadii_contMDiff_immersion r hC hθ F.toDiffeomorph hs hR hη hρ hΦ).1,
    fun u => ?_⟩
  obtain ⟨k, _, hk⟩ := exists_preIter_lt_radius_from hs hη hρ u 0
  obtain ⟨c, x, L, he, hSource⟩ := hΦ k
  let g := gpt r (-(k : ℤ)) ∘ preIter r k
  let l (v : U × S) := L v + extChartAt I c x
  let J := (⇑F.toDiffeomorph)^[k]
  have hnear := leafParamOnRadii_eventuallyEq_term hs hR hη.le hk
  have hterm : term r F.toHomeomorph.toEquiv Φ k = J ∘ (extChartAt I c).symm ∘ l ∘ g := by
    funext v
    change J (Φ (-(k : ℤ)) (g v)) = J ((extChartAt I c).symm (l (g v)))
    rw [he, affineChart_apply]
  rw [hterm] at hnear
  have hJ : Pesin.IsC1PlusHolder I I β J := F.holder.iterate F.β_pos.le k
  have hD : l (g u) ∈ chartDom I J c (P u) := by
    refine ⟨(mem_affineChart_source I).mp (hSource ?_), ?_⟩
    · rw [mem_ball_zero_iff]
      change ‖gpt r (-(k : ℤ)) (preIter r k u)‖ < ρ k
      rwa [norm_gpt]
    · change J ((extChartAt I c).symm (l (g u))) ∈ (extChartAt I (P u)).source
      have heq : P u = J ((extChartAt I c).symm (l (g u))) := hnear.eq_of_nhds
      rw [← heq]
      exact mem_extChartAt_source (P u)
  have hReg : ContDiffAt ℝ 1 (chartRep I J c (P u)) (l (g u)) :=
    (contDiffOn_chartRep hJ.1 c (P u)).contDiffAt
      ((isOpen_chartDom hJ.1.continuous c (P u)).mem_nhds hD)
  have hl : ContDiff ℝ 2 l := L.contDiff.add contDiff_const
  have hg : ContDiffAt ℝ 1 g u := (smooth_graph_preIter r hC hθ k u).1
  have hDg : LocHolderAt (fderiv ℝ g) β u :=
    LocHolderAt.fderiv_comp F.β_pos.le
      ((contDiff_id.prodMk (contDiff_graphMap r hC hθ (-(k : ℤ))) :
        ContDiff ℝ 1 (gpt r (-(k : ℤ)))).contDiffAt)
      (smooth_preIter r hC hθ k u).choose_spec.2 (holder_fderiv_gpt r hC hθ _ (hG _) _)
      (holder_fderiv_preIter r hC hθ F.β_pos.le hF hG k u)
  have hRe := LocHolderAt.fderiv_comp (f := chartRep I J c (P u)) (g := l ∘ g) F.β_pos.le hReg
    ((hl.of_le (by norm_num)).contDiffAt.comp u hg)
    (locHolderAt_fderiv_chartRep hJ F.β_pos F.β_le_one hD)
    (LocHolderAt.fderiv_comp F.β_pos.le (hl.contDiffAt.of_le (by norm_num)) hg
      (LocHolderAt.of_contDiffAt (hl.contDiffAt.fderiv_right (by norm_num)) F.β_le_one) hDg)
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  refine hRe.congr (Filter.EventuallyEq.fderiv ?_)
  filter_upwards [hnear] with a ha
  simpa only [Function.comp_apply, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, chartRep] using
    congrArg (extChartAt I (P u)) ha.symm

end RenormalisationCLT.PesinUnstable
