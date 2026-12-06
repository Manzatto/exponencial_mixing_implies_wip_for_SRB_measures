import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyAnchor
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyGlobalTransversal
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyMetricCoordinates
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyModelGraphs
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyPatchJacobian
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyRealizedPatch
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyReferenceBranch
import RenormalisationCLT.Pesin.UnstableHolonomyIntrinsicCover

/-! Absolute continuity of compact, locally anchored unstable holonomies. -/

open Set Filter Topology Metric MeasureTheory MeasureTheory.Measure Manifold Bundle
open scoped ContDiff Manifold ENNReal NNReal

noncomputable section

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000

namespace RenormalisationCLT.Pesin.Maldonado

open ChartBA10

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsProbabilityMeasure μ] {lam : ℝ} {du ds : ℕ}

/-- Parallel slices through a sufficiently small box have absolutely
continuous unstable holonomy on compact subsets whose exact pairs are
anchored in local unstable plaques of a common Pesin block. -/
theorem exists_absolutelyContinuous_anchored_unstable_holonomy
    {β : ℝ} (hβ : β ∈ Ioc 0 1) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
      HasAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C →
      HasFullHolderCharts C.toLocalLyapunovCharts β →
      0 < C.K⁻¹ - δ → 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 / 2 ≤ 1 →
      ∀ γ : ℝ, (4 + 2 * β⁻¹) * δ + 3 * δ < γ →
      (∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ∀ q ∈ C.chartUnstable w, ∀ i : ℕ,
        ‖C.bwd w i p - C.bwd w i q‖ ≤ Real.exp (-γ * i) * ‖p - q‖) →
      ∀ τ > (0 : ℝ), ∀ z ∈ C.reg, ∀ a₁ a₂ : Eu du, ∀ c : Eu ds, ∀ r R : ℝ,
        0 < r → r < R → (∀ b ∈ ball c R, (a₁, b) ∈ (C.chart z).source) →
        ∀ (U V : Set (Eu ds)), IsCompact U → IsCompact V → U ⊆ closedBall c (r / 2) →
        ∀ h : Eu ds → Eu ds, Measurable h → ContinuousOn h U → V ⊆ h '' U →
          (∀ b ∈ U, (a₂, h b) ∈ (C.chart z).source) →
          (∀ b ∈ U, ∃ w ∈ C.pesinSet τ,
            ∃ (A : Coord du ds →L[ℝ] Coord du ds) (v p q : Coord du ds),
              ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4 ∧
              (∀ u ∈ (C.chart w).source,
                A u + v ∈ (C.chart z).source ∧ C.chart z (A u + v) = C.chart w u) ∧
              p ∈ C.chartUnstable w ∧ q ∈ C.chartUnstable w ∧
              ‖p‖ ≤ τ / 2 ∧ ‖q‖ ≤ τ / 2 ∧ ‖p - q‖ ≤ τ ^ 3 / 8 ∧
              A p + v = (a₁, b) ∧ A q + v = (a₂, h b)) →
          (volume.restrict V : Measure (Eu ds)) ≪ (volume.restrict U).map h := by
  classical
  obtain ⟨δG, hδG, hGraphs⟩ := exists_backward_graphs_of_parallel_affine_sections
    (T := T.toHomeomorph) (μ := μ) (du := du) (ds := ds) hβ hlam
  obtain ⟨δJ, hδJ, hJac⟩ := exists_cdet_model_holonomy_bound_of_shrinking_patch
    (T := T.toHomeomorph) (μ := μ) (du := du) (ds := ds) hlam
  refine ⟨min δG δJ, lt_min hδG hδJ, ?_⟩
  intro δ hδ C hAffine hCollar hFull hK hBudget γ hγ hBack τ hτ z hz a₁ a₂ c r R hr hR hSrc
    U V hU hV hCore h hh hCont hImage hTar hAnchor
  have hδPos : 0 < δ := hδ.1
  let a := (4 + 2 * β⁻¹) * δ
  let σ := γ - δ
  let D := τ ^ 2 / 8
  have hβ' : 0 < β⁻¹ := inv_pos.mpr hβ.1
  have hRate : a + 2 * δ < σ := by dsimp [a, σ]; linarith only [hγ]
  have ha : 0 < a := by dsimp [a]; positivity
  have hδa : 2 * δ ≤ a := by dsimp [a]; nlinarith only [hδ.1, mul_pos hβ' hδ.1]
  have hδσ : 2 * δ ≤ σ := by linarith only [ha, hRate]
  have hδγ : δ ≤ γ := by
    change a + 2 * δ < γ - δ at hRate
    linarith only [hRate, ha, hδPos]
  have hD : 0 < D := by dsimp [D]; positivity
  have hDτ : D < τ ^ 2 / 4 := by dsimp [D]; nlinarith [sq_pos_of_pos hτ]
  obtain ⟨H₀, hH₀, hGraph⟩ := hGraphs δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ C hFull
  obtain ⟨s₀, hs₀, m, hm, B, hB, hMetric⟩ := exists_transversal_metric_bounds_of_collared hCollar hβ hH₀
  let r₀ := min (s₀ * τ ^ (2 * β⁻¹)) (τ / 4)
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  obtain ⟨J, hJ, hJ'⟩ :=
    hJac δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ C hK a ha hδa σ (by linarith only [hRate, hδPos])
      r₀ hr₀.le τ hτ.le
  have hTrue (y : Eu ds) (hy : y ∈ U) (i : ℕ) :
      dist ((⇑T.toHomeomorph.symm)^[i] (C.chart z (a₂, h y)))
        ((⇑T.toHomeomorph.symm)^[i] (C.chart z (a₁, y))) ≤ D * Real.exp (-σ * i) := by
    obtain ⟨w, hw, A, v, p, q, _, hChange, hp, hq, hp₀, hq₀, hD₀, hp', hq'⟩ := hAnchor y hy
    have hP : p ∈ (C.chart w).source := C.ball_subset_source _ hw.1
      (mem_ball_zero_iff.mpr (hp₀.trans_lt ((half_lt_self hτ).trans_le hw.2)))
    have hQ : q ∈ (C.chart w).source := C.ball_subset_source _ hw.1
      (mem_ball_zero_iff.mpr (hq₀.trans_lt ((half_lt_self hτ).trans_le hw.2)))
    have he₁ := (hChange _ hP).2
    have he₂ := (hChange _ hQ).2
    rw [hp'] at he₁
    rw [hq'] at he₂
    rw [he₁, he₂]
    have hD' : τ⁻¹ * ‖q - p‖ ≤ D := by
      rw [norm_sub_rev]
      calc
        _ ≤ τ⁻¹ * (τ ^ 3 / 8) := mul_le_mul_of_nonneg_left hD₀ (inv_pos.mpr hτ).le
        _ = _ := by dsimp [D]; field_simp
    exact (dist_symm_iterate_chart_plaque_le C hτ hδγ hw hq hp
      (hq₀.trans (by linarith only [hτ])) (hp₀.trans (by linarith only [hτ])) (hBack w hw.1) i).trans
        (mul_le_mul_of_nonneg_right hD' (Real.exp_pos _).le)
  apply restrict_absolutelyContinuous_of_intrinsic_model_holonomy (I := I) (M := M) (F := Eu ds)
    (volume : Measure (Eu ds)) hU hV hh hCont hImage J
  intro K hCompact hKU r' hr'
  let r'' := min r' (r / 2)
  have hr'' : 0 < r'' := lt_min hr' (half_pos hr)
  have hScales := eventually_transverse_model_patch_scales (B := B) (D := D) (P := τ) (m := m)
    hδ.1 hβ hτ hm hs₀ hr₀ (min_le_left _ _) (min_le_right _ _) hr'' hRate
  obtain ⟨n, hn⟩ := hScales.exists
  let t := r₀ * Real.exp (-a * n)
  let ρ := (m * τ * r₀ / 24) * Real.exp (-(a + δ) * n)
  obtain ⟨ht, hρ, hSc, hSmall, hErr, hCtr⟩ := hn
  change 0 < t at ht
  change 0 < ρ at hρ
  obtain ⟨f, hf, hfCore⟩ := exists_smooth_backward_transversal_parameter C hAffine hz a₁ c hr hR hSrc n
  have hfBound (s : ℝ) (_ : 0 < s) := exists_mfderiv_bound_on_transverse_closedBall hf s
  have hLocal (y : Eu ds) (hy : y ∈ K) :
      (∃ φ : Eu ds → Eu ds, ∀ u ∈ K, pullEDist I f y u < ENNReal.ofReal (4 * ρ) →
        ∀ v ∈ K, pullEDist I f y v < ENNReal.ofReal (4 * ρ) →
          ENNReal.ofReal (dist (φ u) (φ v) / 2) ≤ pullEDist I f u v ∧
            pullEDist I f u v ≤ ENNReal.ofReal (2 * dist (φ u) (φ v))) ∧
      ∃ (W : Set (Eu ds)) (ψ : Eu ds → Eu ds) (dψ : Eu ds → Eu ds →L[ℝ] Eu ds),
        MeasurableSet W ∧ W ⊆ ball y r' ∧ (∀ u ∈ W, pullEDist I f y u < ENNReal.ofReal (2 * ρ)) ∧
        InjOn ψ W ∧ (∀ u ∈ W, HasFDerivWithinAt ψ (dψ u) W u) ∧
        (∀ u ∈ W, |LinearMap.det (dψ u : Eu ds →ₗ[ℝ] Eu ds)| ≤ J) ∧
        ∀ u ∈ K, pullEDist I f y u ≤ ENNReal.ofReal ρ → h u ∈ ψ '' W := by
    obtain ⟨w, hw, A, v, p, q, hA, hChange, hp, hq, hp₀, hq₀, _, hp', hq'⟩ := hAnchor y (hKU hy)
    let x := (⇑T.toHomeomorph.symm)^[n] w
    let b₁ := (C.bwd w n p).2
    let b₂ := (C.bwd w n q).2
    have hx : x ∈ C.reg := C.symm_iterate_mem_reg hw.1 n
    have hRad : τ * Real.exp (-δ * n) ≤ C.rad x := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hw.2 (Real.exp_pos _).le).trans (C.rad_symm_iterate_lower hw.1 n)
    obtain ⟨hScale, hTube, hSize⟩ := hSc (C.rad x) hRad
    obtain ⟨F, hF, hConst, hAll⟩ := hGraph A v (η := (1 / 4 : ℝ≥0)) (by exact_mod_cast hA) (by norm_num)
      (by simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using hBudget)
    have hFbound (u : Coord du ds) : LipschitzWith 1 (F.Φ u) := by
      obtain ⟨g, _, hLip, _, _, hEq⟩ := hAll w hw.1 0 u
      have hEq' : F.Φ u = g := by
        funext b
        have hMem : (F.Φ u b, b) ∈ C.fakeLeaf w 0 F u := rfl
        rwa [hEq] at hMem
      rwa [hEq']
    have hGraphs' (x' : M) (hx' : x' ∈ C.reg) (k : ℕ) (_ : k ≤ n) (u : Coord du ds) :
        ∃ g : Eu ds → Eu du, LipschitzWith 1 g ∧ C.fakeLeaf x' k F u = {p | p.1 = g p.2} := by
      obtain ⟨g, _, hg, _, _, hEq⟩ := hAll x' hx' k u
      exact ⟨g, hg, hEq⟩
    choose g₁ hg₁ hLip₁ hD₁ hH₁ hG₁ using fun i : ℕ =>
      hAll ((⇑T.toHomeomorph.symm)^[i] w) (C.symm_iterate_mem_reg hw.1 i) i (C.bwd w i p)
    choose g₂ hg₂ hLip₂ hD₂ hH₂ hG₂ using fun i : ℕ =>
      hAll ((⇑T.toHomeomorph.symm)^[i] w) (C.symm_iterate_mem_reg hw.1 i) i (C.bwd w i q)
    have hG₁' (i : ℕ) (u : Coord du ds) :
        u.1 = g₁ i u.2 ↔ C.fwd ((⇑T.toHomeomorph.symm)^[i] w) i u ∈ F.leaf p := by
      have hEq : u ∈ C.fakeLeaf ((⇑T.toHomeomorph.symm)^[i] w) i F (C.bwd w i p) ↔
          C.fwd ((⇑T.toHomeomorph.symm)^[i] w) i u ∈ F.leaf p := by
        unfold LyapunovCharts.fakeLeaf
        rw [C.fwd_bwd]
        rfl
      rwa [hG₁ i] at hEq
    have hG₂' (i : ℕ) (u : Coord du ds) :
        u.1 = g₂ i u.2 ↔ C.fwd ((⇑T.toHomeomorph.symm)^[i] w) i u ∈ F.leaf q := by
      have hEq : u ∈ C.fakeLeaf ((⇑T.toHomeomorph.symm)^[i] w) i F (C.bwd w i q) ↔
          C.fwd ((⇑T.toHomeomorph.symm)^[i] w) i u ∈ F.leaf q := by
        unfold LyapunovCharts.fakeLeaf
        rw [C.fwd_bwd]
        rfl
      rwa [hG₂ i] at hEq
    have hP i : ‖C.bwd w i p‖ ≤ C.rad ((⇑T.toHomeomorph.symm)^[i] w) / 2 :=
      (chart_bwd_of_half_radius_unstable C hτ hδγ hw hp hp₀ (hBack w hw.1) i).1
    have hQ i : ‖C.bwd w i q‖ ≤ C.rad ((⇑T.toHomeomorph.symm)^[i] w) / 2 :=
      (chart_bwd_of_half_radius_unstable C hτ hδγ hw hq hq₀ (hBack w hw.1) i).1
    obtain ⟨e₁, he₁₀, hG₁₀, he₁, he₁', he₁Eq, he₁Lip, he₁Real⟩ :=
      exists_reference_branch_of_anchored_graph C hw.1 hδ.1.le n F A v (ε := (1 / 4 : ℝ≥0))
        (by exact_mod_cast hA) (by norm_num) (fun p hp => (hChange p hp).2) hF hFbound
        p hp' (hg₁ n) (hLip₁ n) (hG₁ n) hGraphs' (fun i _ => hP i) hTube
    obtain ⟨e₂, he₂₀, hG₂₀, he₂, he₂', he₂Eq, he₂Lip, he₂Real⟩ :=
      exists_reference_branch_of_anchored_graph C hw.1 hδ.1.le n F A v (ε := (1 / 4 : ℝ≥0))
        (by exact_mod_cast hA) (by norm_num) (fun p hp => (hChange p hp).2) hF hFbound
        q hq' (hg₂ n) (hLip₂ n) (hG₂ n) hGraphs' (fun i _ => hQ i) hTube
    obtain ⟨L, hL, hTangent⟩ := hMetric x hx (g₁ n) (hg₁ n) (hLip₁ n) (hH₁ n) b₁ (by
      rw [hG₁₀]
      exact hP n)
    have hLocalEq : EqOn (f ∘ e₁) (fun b => C.chart x (g₁ n b, b)) (ball b₁ t) := by
      intro u hu
      have hDist := he₁Lip u
      have hu' := mem_ball.mp hu
      have ht' : dist (e₁ u) y ≤ r / 2 := by
        refine hDist.trans ?_
        have hNonneg : 0 ≤ 2 * (Real.exp δ + δ) ^ n := by positivity
        exact ((mul_le_mul_of_nonneg_left hu'.le hNonneg).trans hSmall.le).trans (min_le_right _ _)
      have hy' := mem_closedBall.mp (hCore (hKU hy))
      have hIn : e₁ u ∈ closedBall c r := mem_closedBall.mpr <|
        (dist_triangle _ y _).trans (by linarith only [ht', hy'])
      change f (e₁ u) = _
      rw [hfCore hIn]
      exact (he₁Real u hu).2.2
    have hm' : 0 < m * C.rad x := mul_pos hm (C.rad_pos x hx)
    obtain ⟨φ, hRead, hNorm, hCompare, hUpper⟩ := exists_intrinsic_coordinates_of_transverse_graph
      hf hρ hm' hSize L (fun a => (hL a).1) e₁ he₁ he₁' hLocalEq
      (fun u hu a => (hTangent u (by
        rw [← dist_eq_norm]
        exact (mem_ball.mp hu).le.trans hScale)).2 a)
    have hPair (i : ℕ) (hi : i ≤ n) : ‖C.bwd w i p - C.bwd w i q‖ ≤ τ * Real.exp (-σ * i) := by
      have hPQ := norm_sub_le p q
      have hpq : ‖p - q‖ ≤ τ := hPQ.trans (by linarith only [hp₀, hq₀])
      have hExp : Real.exp (-γ * (i : ℝ)) ≤ Real.exp (-σ * i) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show -γ ≤ -σ by dsimp [σ]; linarith [hδ.1]) (Nat.cast_nonneg _))
      exact (hBack w hw.1 p hp q hq i).trans
        ((mul_le_mul hExp hpq (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _))
    have hB₁₂ : ‖b₁ - b₂‖ ≤ t / 3 :=
      (norm_snd_le (C.bwd w n p - C.bwd w n q)).trans ((hPair n le_rfl).trans hCtr)
    have hDet (u : Eu ds) (hu : pullEDist I f (e₁ b₁) u < ENNReal.ofReal (2 * ρ)) :
        |LinearMap.det (fderiv ℝ (e₁.symm.trans e₂) u : Eu ds →ₗ[ℝ] Eu ds)| ≤ J := by
      let b := e₁.symm u
      have hu' : pullEDist I f (e₁ b₁) u ≤ ENNReal.ofReal (4 * ρ) :=
        hu.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hρ]))
      have hb₁ : ‖b - b₁‖ ≤ t / 3 :=
        norm_model_parameter_sub_le_of_intrinsic_close hm' hSize hRead (fun a => (hL a).1) hNorm hu'
      have hb₂ : ‖b - b₂‖ ≤ t := by
        have hN := norm_sub_le_norm_sub_add_norm_sub b b₁ b₂
        linarith only [hN, hb₁, hB₁₂, ht]
      have hShiftPoint (g : Eu ds → Eu du) (hLip : LipschitzWith 1 g) (b₀ : Eu ds) :
          ‖((g b, b) : Coord du ds) - (g b₀, b₀)‖ = ‖b - b₀‖ := by
        have h := hLip.dist_le_mul b b₀
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
        exact max_eq_right h
      have hd₁ : ‖((g₁ n b, b) : Coord du ds) - C.bwd w n p‖ ≤ t := by
        rw [← hG₁₀, hShiftPoint _ (hLip₁ n)]
        exact hb₁.trans (by linarith only [ht])
      have hd₂ : ‖((g₂ n b, b) : Coord du ds) - C.bwd w n q‖ ≤ t := by
        rw [← hG₂₀, hShiftPoint _ (hLip₂ n)]
        exact hb₂
      have h := hJ' w hw.1 n A v hA (by norm_num) F hF hConst hGraphs'
        p q hPair hg₁ hD₁ hG₁' hg₂ hD₂ hG₂' e₁ e₂ he₁ he₁' he₂ he₁Eq he₂Eq b hd₁ hd₂
      change |cdet (fderiv ℝ (e₁.symm.trans e₂) (e₁ (e₁.symm u)))| ≤ J at h
      rwa [e₁.apply_symm_apply] at h
    constructor
    · refine ⟨φ, fun u _ hu v _ hv => ?_⟩
      rw [← he₁₀] at hu hv
      exact hCompare u v hu.le hv.le
    · have hLow (b : Eu ds) (hb : pullEDist I f (e₁ b₁) b ≤ ENNReal.ofReal (4 * ρ)) :
          ENNReal.ofReal (dist (φ b) 0 / 2) ≤ pullEDist I f (e₁ b₁) b := by
        have hφ0 : φ (e₁ b₁) = 0 := by rw [hRead, sub_self, map_zero]
        simpa only [hφ0, dist_comm] using
          (hCompare (e₁ b₁) b (by rw [pullEDist_self hf]; exact bot_le) hb).1
      have hG₂'' (u : Coord du ds) :
          u.1 = g₂ n u.2 ↔ (A (C.fwd x n u) + v).1 = a₂ := by
        rw [hG₂', hF q, hq']
        rfl
      have hGrow : 0 ≤ 2 * (Real.exp δ + δ) ^ n := by positivity
      have hTiny : (2 * (Real.exp δ + δ) ^ n) * (t / 3) < r' :=
        ((mul_le_mul_of_nonneg_left (by linarith only [ht]) hGrow).trans_lt hSmall).trans_le (min_le_left _ _)
      have hLip (u : Eu ds) : dist (e₁ u) (e₁ b₁) ≤ 2 * (Real.exp δ + δ) ^ n * dist u b₁ := by
        rw [he₁₀]
        exact he₁Lip u
      have hPatch := exists_realized_model_patch_of_backward_approach (I := I) C hf hfBound
        hτ hD.le hDτ hδσ hρ hm' hSize hTiny hw n (a₁ := a₁) (a₂ := a₂)
        (fun u hu => hTar u (hKU hu)) (fun u hu i _ => hTrue u (hKU hu) i)
        A v hChange e₁ e₂ φ L hB.le hL hRead he₁' he₂ hGrow hLip hNorm hLow hUpper
        (fun u hu => (he₁Real u hu).1) (fun u hu => (he₁Real u hu).2.1) hG₂'' he₂Eq hErr hDet
      rwa [he₁₀] at hPatch
  exact ⟨f, ρ, hρ, hf, hfBound, fun y hy => (hLocal y hy).1, fun y hy => (hLocal y hy).2⟩

end RenormalisationCLT.Pesin.Maldonado
