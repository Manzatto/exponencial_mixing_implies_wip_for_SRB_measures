import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyLocal
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyOrbitDistortion
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSGraphHolder

/-! The product formula for the transverse derivative of the local model holonomy. -/

open Set Finset MeasureTheory
open scoped ContDiff

noncomputable section

set_option synthInstance.maxHeartbeats 120000

namespace RenormalisationCLT.Pesin.Maldonado

open ChartBA10

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- The complete model pullbacks of one transverse sheet can be chosen
simultaneously along its backward chart orbit. -/
theorem exists_backwardTransversalGraphs (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      ∀ x ∈ C.reg, ∀ F : CSGraphFoliation du ds, ∀ y : Coord du ds, ∀ κ ≥ (0 : ℝ),
      (∀ z b, ‖fderiv ℝ (F.Φ z) b‖ ≤ κ) →
      2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + κ ≤ 1 →
      ∃ g : ℕ → Eu ds → Eu du,
        (∀ i, ContDiff ℝ 1 (g i)) ∧ (∀ i b, ‖fderiv ℝ (g i) b‖ ≤ 1) ∧
        ∀ i (p : Coord du ds), p.1 = g i p.2 ↔ C.fwd ((⇑T.symm)^[i] x) i p ∈ F.leaf y := by
  classical
  obtain ⟨_, δ₁, _, hδ₁, hGraphs⟩ := fakeLeaf_graph_proof (M := M) lam hlam
  refine ⟨min δ₁ (lam ^ 2), lt_min hδ₁ (sq_pos_of_pos hlam), ?_⟩
  intro δ hδ C x hx F y κ hκ hF hSum
  have ht : Real.exp (-lam + Real.sqrt δ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [(Real.sqrt_lt' hlam).2 (hδ.2.trans_le (min_le_right _ _))]
  have hκ' : κ ≤ 1 := (le_add_of_nonneg_left (div_nonneg (mul_nonneg (by norm_num) hδ.1.le) (sub_nonneg.mpr ht.le))).trans hSum
  have hExist (i : ℕ) : ∃ g : Eu ds → Eu du, ContDiff ℝ 1 g ∧
      (∀ b, ‖fderiv ℝ g b‖ ≤ 1) ∧
        ∀ p : Coord du ds, p.1 = g p.2 ↔ C.fwd ((⇑T.symm)^[i] x) i p ∈ F.leaf y := by
    obtain ⟨g, hg, hG, hD⟩ := hGraphs δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C
      ((⇑T.symm)^[i] x) (C.symm_iterate_mem_reg hx i) i F κ hκ' hF (C.bwd x i y)
    have hi : Real.exp ((-lam + Real.sqrt δ) * i) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (Real.exp_le_one_iff.mp ht.le) (Nat.cast_nonneg _)
    refine ⟨g, hg, fun b => (hD b).trans ?_, fun p => ?_⟩
    · exact (add_le_add le_rfl (mul_le_of_le_one_left hκ hi)).trans hSum
    · have hEq : p ∈ C.fakeLeaf ((⇑T.symm)^[i] x) i F (C.bwd x i y) ↔
          C.fwd ((⇑T.symm)^[i] x) i p ∈ F.leaf y := by
        unfold LyapunovCharts.fakeLeaf
        rw [Set.mem_preimage, C.fwd_bwd]
      rwa [hG] at hEq
  choose g hg hNorm hGraph using hExist
  exact ⟨g, hg, hNorm, hGraph⟩

/-- The projected map from the graph at its backward time to the terminal base. -/
def backwardGraphProjection (x : M) (g : ℕ → Eu ds → Eu du) (i : ℕ) (b : Eu ds) : Eu ds :=
  (C.fwd ((⇑T.symm)^[i] x) i (g i b, b)).2

private theorem backwardGraph_forward_model (x : M) {F : CSGraphFoliation du ds} {y : Coord du ds}
    {g : ℕ → Eu ds → Eu du}
    (hGraph : ∀ i (p : Coord du ds), p.1 = g i p.2 ↔ C.fwd ((⇑T.symm)^[i] x) i p ∈ F.leaf y)
    (i : ℕ) (b : Eu ds) :
    let z := C.fext ((⇑T.symm)^[i + 1] x) (g (i + 1) b, b)
    z.1 = g i z.2 := by
  intro z
  apply (hGraph i z).mpr
  have hX : T ((⇑T.symm)^[i + 1] x) = ((⇑T.symm)^[i] x) := by
    rw [Function.iterate_succ_apply', T.apply_symm_apply]
  have hDyn := C.fwd_succ_first ((⇑T.symm)^[i + 1] x) i
  rw [hX] at hDyn
  rw [show C.fwd ((⇑T.symm)^[i] x) i z =
    C.fwd ((⇑T.symm)^[i + 1] x) (i + 1) (g (i + 1) b, b)
    from (congrFun hDyn (g (i + 1) b, b)).symm]
  exact (hGraph (i + 1) _).mp rfl

private theorem backwardGraphProjection_succ (x : M) {F : CSGraphFoliation du ds} {y : Coord du ds}
    {g : ℕ → Eu ds → Eu du}
    (hGraph : ∀ i (p : Coord du ds), p.1 = g i p.2 ↔ C.fwd ((⇑T.symm)^[i] x) i p ∈ F.leaf y)
    (i : ℕ) :
    backwardGraphProjection C x g (i + 1) =
      backwardGraphProjection C x g i ∘ fun b => (C.fext ((⇑T.symm)^[i + 1] x) (g (i + 1) b, b)).2 := by
  let X (i : ℕ) := (⇑T.symm)^[i] x
  have hX : T (X (i + 1)) = X i := by
    change T ((⇑T.symm)^[i + 1] x) = _
    rw [Function.iterate_succ_apply', T.apply_symm_apply]
  have hDyn := C.fwd_succ_first (X (i + 1)) i
  rw [hX] at hDyn
  funext b
  let p : Coord du ds := (g (i + 1) b, b)
  let z := C.fext (X (i + 1)) p
  have hz : z.1 = g i z.2 := backwardGraph_forward_model C x hGraph i b
  change (C.fwd (X (i + 1)) (i + 1) p).2 = (C.fwd (X i) i (g i z.2, z.2)).2
  rw [show (g i z.2, z.2) = z from Prod.ext hz.symm rfl, congrFun hDyn p]
  rfl

/-- The determinant of a backward graph projection is the product of
the centre-stable projected determinants at its successive chart points. -/
theorem log_abs_cdet_backwardGraphProjection_eq_sum
    {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ) (hm : 0 < C.K⁻¹ - δ)
    {F : CSGraphFoliation du ds} {y : Coord du ds} {g : ℕ → Eu ds → Eu du}
    (hg : ∀ i, ContDiff ℝ 1 (g i)) (hL : ∀ i b, ‖fderiv ℝ (g i) b‖ ≤ 1)
    (hGraph : ∀ i (p : Coord du ds), p.1 = g i p.2 ↔ C.fwd ((⇑T.symm)^[i] x) i p ∈ F.leaf y)
    (p : Coord du ds) (hp : p ∈ F.leaf y) (n : ℕ) :
    let z (i : ℕ) := C.bwd x i p
    let Q (i : ℕ) := backwardGraphProjection C x g i
    cdet (fderiv ℝ (Q n) (z n).2) ≠ 0 ∧
    Real.log (|cdet (fderiv ℝ (Q n) (z n).2)|) =
      ∑ i ∈ range n, Real.log (|cdet (csProjected
        (fderiv ℝ (C.fext ((⇑T.symm)^[i + 1] x)) (z (i + 1)))
        (fderiv ℝ (g (i + 1)) (z (i + 1)).2))|) := by
  intro z Q
  let D (i : ℕ) := csProjected (fderiv ℝ (C.fext ((⇑T.symm)^[i + 1] x)) (z (i + 1)))
    (fderiv ℝ (g (i + 1)) (z (i + 1)).2)
  change cdet (fderiv ℝ (Q n) (z n).2) ≠ 0 ∧
    Real.log (|cdet (fderiv ℝ (Q n) (z n).2)|) = ∑ i ∈ range n, Real.log (|cdet (D i)|)
  have hz (i : ℕ) : (z i).1 = g i (z i).2 := by
    apply (hGraph i (z i)).mpr
    exact (C.fwd_bwd x i p).symm ▸ hp
  have hDiff (i : ℕ) : Differentiable ℝ (Q i) :=
    (((contDiff_fwd_of_charts C ((⇑T.symm)^[i] x) i).comp ((hg i).prodMk contDiff_id)).snd).differentiable one_ne_zero
  have hDnonzero (i : ℕ) : cdet (D i) ≠ 0 := cdet_ne_zero_of_lower_bound _ hm
    (csProjected_fderiv_conorm_and_norm C (C.symm_iterate_mem_reg hx (i + 1)) hδ _ (hL _ _)).1
  have hChain (i : ℕ) :
      cdet (fderiv ℝ (Q (i + 1)) (z (i + 1)).2) =
        cdet (fderiv ℝ (Q i) (z i).2) * cdet (D i) := by
    let J (b : Eu ds) := (C.fext ((⇑T.symm)^[i + 1] x) (g (i + 1) b, b)).2
    have hJval : J (z (i + 1)).2 = (z i).2 := by
      change (C.fext ((⇑T.symm)^[i + 1] x) (g (i + 1) (z (i + 1)).2, (z (i + 1)).2)).2 = _
      rw [show (g (i + 1) (z (i + 1)).2, (z (i + 1)).2) = z (i + 1)
        from Prod.ext (hz (i + 1)).symm rfl]
      exact congrArg Prod.snd (fext_bwd_succ C x p i)
    have hJ : HasFDerivAt J (D i) (z (i + 1)).2 := by
      let c := (z (i + 1)).2
      let G (b : Eu ds) : Coord du ds := (g (i + 1) b, b)
      have hG : HasFDerivAt G (csGraphCLM (fderiv ℝ (g (i + 1)) c)) c :=
        ((hg (i + 1)).differentiable one_ne_zero c).hasFDerivAt.prodMk (hasFDerivAt_id c)
      have hEq : G c = z (i + 1) := Prod.ext (hz (i + 1)).symm rfl
      have hF : HasFDerivAt (C.fext ((⇑T.symm)^[i + 1] x))
          (fderiv ℝ (C.fext ((⇑T.symm)^[i + 1] x)) (z (i + 1))) (G c) := by
        rw [hEq]
        exact ((C.contDiff_fext _).differentiable one_ne_zero _).hasFDerivAt
      exact (ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)).hasFDerivAt.comp c (hF.comp (f := G) c hG)
    have hQi : HasFDerivAt (Q i) (fderiv ℝ (Q i) (z i).2) (J (z (i + 1)).2) := by
      rw [hJval]
      exact (hDiff i _).hasFDerivAt
    have hComp := (hQi.comp (z (i + 1)).2 hJ).fderiv
    have hEq : Q (i + 1) = Q i ∘ J := backwardGraphProjection_succ C x hGraph i
    rw [hEq, hComp, cdet_comp]
  induction n with
  | zero =>
    have hQ0 : Q 0 = id := rfl
    rw [hQ0, fderiv_id, cdet_id]
    simp
  | succ n ih =>
    rw [hChain]
    refine ⟨mul_ne_zero ih.1 (hDnonzero n), ?_⟩
    rw [abs_mul, Real.log_mul (abs_ne_zero.mpr ih.1) (abs_ne_zero.mpr (hDnonzero n)),
      ih.2, sum_range_succ]

/-- The projected logarithmic distortion of the full backward transversal
maps follows from the actual inverse graph transforms and the backward
separation of the two points. -/
theorem exists_abs_log_cdet_backwardGraphProjection_sub_le (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      0 < C.K⁻¹ - δ → ∀ x ∈ C.reg, ∀ {F₁ F₂ : CSGraphFoliation du ds}
      {y₁ y₂ : Coord du ds} {g₁ g₂ : ℕ → Eu ds → Eu du},
      (∀ i, ContDiff ℝ 1 (g₁ i)) → (∀ i b, ‖fderiv ℝ (g₁ i) b‖ ≤ 1) →
      (∀ i (p : Coord du ds), p.1 = g₁ i p.2 ↔ C.fwd ((⇑T.symm)^[i] x) i p ∈ F₁.leaf y₁) →
      (∀ i, ContDiff ℝ 1 (g₂ i)) → (∀ i b, ‖fderiv ℝ (g₂ i) b‖ ≤ 1) →
      (∀ i (p : Coord du ds), p.1 = g₂ i p.2 ↔ C.fwd ((⇑T.symm)^[i] x) i p ∈ F₂.leaf y₂) →
      ∀ p ∈ F₁.leaf y₁, ∀ p' ∈ F₂.leaf y₂, ∀ n : ℕ,
      let z (i : ℕ) := C.bwd x i p
      let z' (i : ℕ) := C.bwd x i p'
      let d := ∑ i ∈ range n, ‖z (i + 1) - z' (i + 1)‖ ^ C.α₂
      let q := Real.exp (-lam + Real.sqrt δ)
      let a := ‖fderiv ℝ (g₁ 0) p.2 - fderiv ℝ (g₂ 0) p'.2‖
      |Real.log (|cdet (fderiv ℝ (backwardGraphProjection C x g₁ n) (z n).2)|) -
        Real.log (|cdet (fderiv ℝ (backwardGraphProjection C x g₂ n) (z' n).2)|)| ≤
        (ds : ℝ) / (C.K⁻¹ - δ) * (δ * d + δ * ((a + (6 * δ) * d) / (1 - q))) := by
  classical
  obtain ⟨δ₁, hδ₁, hG⟩ := graph_transform_cs_proof (M := M) lam hlam
  refine ⟨min δ₁ (lam ^ 2), lt_min hδ₁ (sq_pos_of_pos hlam), ?_⟩
  intro δ hδ C hm x hx F₁ F₂ y₁ y₂ g₁ g₂ hSmooth₁ hNorm₁ h₁ hSmooth₂ hNorm₂ h₂ p hp p' hp' n z z' d q a
  let X (i : ℕ) := (⇑T.symm)^[i + 1] x
  have hq : q < 1 := by
    change Real.exp (-lam + Real.sqrt δ) < 1
    rw [Real.exp_lt_one_iff]
    linarith [(Real.sqrt_lt' hlam).2 (hδ.2.trans_le (min_le_right _ _))]
  choose Γ hΓ using fun i => hG δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C
    (X i) (C.symm_iterate_mem_reg hx (i + 1))
  have hSlope {F : CSGraphFoliation du ds} {y : Coord du ds} {g : ℕ → Eu ds → Eu du}
      (hSmooth : ∀ i, ContDiff ℝ 1 (g i)) (hNorm : ∀ i b, ‖fderiv ℝ (g i) b‖ ≤ 1)
      (hGraph : ∀ i (p : Coord du ds), p.1 = g i p.2 ↔ C.fwd ((⇑T.symm)^[i] x) i p ∈ F.leaf y)
      (p : Coord du ds) (hp : p ∈ F.leaf y) (i : ℕ) :
      fderiv ℝ (g (i + 1)) (C.bwd x (i + 1) p).2 =
        Γ i (C.bwd x (i + 1) p) (fderiv ℝ (g i) (C.bwd x i p).2) := by
    let b := (C.bwd x (i + 1) p).2
    have hEq : (g (i + 1) b, b) = C.bwd x (i + 1) p := by
      apply Prod.ext
      · exact ((hGraph (i + 1) (C.bwd x (i + 1) p)).mpr ((C.fwd_bwd x (i + 1) p).symm ▸ hp)).symm
      · rfl
    have hDyn : C.fext (X i) (g (i + 1) b, b) = C.bwd x i p := by
      rw [hEq]
      exact fext_bwd_succ C x p i
    have hTransform : fderiv ℝ (C.fext (X i)) (g (i + 1) b, b) ⁻¹'
        graphCS (fderiv ℝ (g i) (C.fext (X i) (g (i + 1) b, b)).2) =
        graphCS (Γ i (g (i + 1) b, b) (fderiv ℝ (g i) (C.fext (X i) (g (i + 1) b, b)).2)) :=
      ((hΓ i).1 _ _ (hNorm i _)).1
    have hc := fderiv_eq_inverseGraphTransform ((C.contDiff_fext (X i)).differentiable one_ne_zero)
      ((hSmooth i).differentiable one_ne_zero) ((hSmooth (i + 1)).differentiable one_ne_zero)
      (backwardGraph_forward_model C x hGraph i) b hTransform
    rwa [hDyn, hEq] at hc
  let L (i : ℕ) := fderiv ℝ (g₁ i) (z i).2
  let L' (i : ℕ) := fderiv ℝ (g₂ i) (z' i).2
  have hStep (i : ℕ) : ‖L (i + 1) - L' (i + 1)‖ ≤ q * ‖L i - L' i‖ + (6 * δ) * ‖z (i + 1) - z' (i + 1)‖ ^ C.α₂ := by
    change ‖fderiv ℝ (g₁ (i + 1)) (C.bwd x (i + 1) p).2 -
      fderiv ℝ (g₂ (i + 1)) (C.bwd x (i + 1) p').2‖ ≤ _
    rw [hSlope hSmooth₁ hNorm₁ h₁ p hp i, hSlope hSmooth₂ hNorm₂ h₂ p' hp' i]
    exact (hΓ i).2 _ _ _ _ (hNorm₁ _ _) (hNorm₂ _ _)
  have hDist := abs_sum_log_csProjected_fderiv_sub_le C hδ.1.le hm X
    (fun i => z (i + 1)) (fun i => z' (i + 1)) L L' (show 0 ≤ q from (Real.exp_pos _).le) hq n
    (fun i _ => C.symm_iterate_mem_reg hx (i + 1)) (fun i _ => hNorm₁ _ _) (fun i _ => hNorm₂ _ _)
    (fun i _ => hStep i)
  rw [(log_abs_cdet_backwardGraphProjection_eq_sum C hx hδ.1.le hm hSmooth₁ hNorm₁ h₁ p hp n).2,
    (log_abs_cdet_backwardGraphProjection_eq_sum C hx hδ.1.le hm hSmooth₂ hNorm₂ h₂ p' hp' n).2]
  exact hDist

end RenormalisationCLT.Pesin.Maldonado
