import RenormalisationCLT.Pesin.Maldonado.ChartIteration
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartB_A10Det

/-! Positivity of projected unstable Jacobians for the holonomy determinant ratio. -/

open Set MeasureTheory

noncomputable section

set_option synthInstance.maxHeartbeats 65000

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

private theorem fderiv_fwd_cone_step {x : M} (hx : x ∈ C.reg) {z v : Coord du ds}
    (hδ : 0 ≤ δ) (hcone : ‖v.2‖ ≤ ‖v.1‖)
    (hgap : Real.exp δ + δ ≤ Real.exp (lam - δ) - δ) :
    let D := fderiv ℝ (C.fext x) z
    ‖(D v).2‖ ≤ ‖(D v).1‖ ∧
      (Real.exp (lam - δ) - δ) * ‖v.1‖ ≤ ‖(D v).1‖ := by
  let D := fderiv ℝ (C.fext x) z
  let A := C.lin x
  have hF := ((C.contDiff_fext x).differentiable one_ne_zero z).hasFDerivAt
  have hdiff := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (C.lipschitz_pert x hx)
  change ‖fderiv ℝ ((C.fext x : Coord du ds → Coord du ds) - (A : Coord du ds → Coord du ds)) z‖ ≤ ↑δ.toNNReal at hdiff
  rw [(hF.sub A.hasFDerivAt).fderiv, Real.coe_toNNReal _ hδ] at hdiff
  have herror : ‖(D - A) v‖ ≤ δ * ‖v.1‖ := by
    exact ((D - A).le_opNorm _).trans
      (by simpa only [Prod.norm_def, max_eq_left hcone] using
        mul_le_mul_of_nonneg_right hdiff (norm_nonneg v))
  have h₁ : ‖(D v).1 - (A v).1‖ ≤ δ * ‖v.1‖ := by
    have h := le_max_left (‖((D - A) v).1‖) (‖((D - A) v).2‖)
    exact (show _ ≤ ‖(D - A) v‖ from h).trans herror
  have h₂ : ‖(D v).2 - (A v).2‖ ≤ δ * ‖v.1‖ := by
    have h := le_max_right (‖((D - A) v).1‖) (‖((D - A) v).2‖)
    exact (show _ ≤ ‖(D - A) v‖ from h).trans herror
  have hdec : A v = A (v.1, 0) + A (0, v.2) :=
    congrArg A (show v = (v.1, 0) + (0, v.2) by
      exact Prod.ext (add_zero _).symm (zero_add _).symm) |>.trans (map_add A _ _)
  have ha₁ : (A v).1 = (A (v.1, 0)).1 := by
    have h := congrArg Prod.fst hdec
    change (A v).1 = (A (v.1, 0)).1 + (C.lin x (0, v.2)).1 at h
    rwa [C.lin_inr_fst, add_zero] at h
  have ha₂ : (A v).2 = (A (0, v.2)).2 := by
    have h := congrArg Prod.snd hdec
    change (A v).2 = (C.lin x (v.1, 0)).2 + (A (0, v.2)).2 at h
    rwa [C.lin_inl_snd, zero_add] at h
  have hLow : (Real.exp (lam - δ) - δ) * ‖v.1‖ ≤ ‖(D v).1‖ := by
    have hlin := C.lin_expand x hx v.1
    rw [show (C.lin x (v.1, 0)).1 = (A v).1 from ha₁.symm] at hlin
    have htri : ‖(A v).1‖ ≤ ‖(D v).1‖ + ‖(D v).1 - (A v).1‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (D v).1 ((D v).1 - (A v).1)
    rw [sub_mul]
    linarith
  have hHigh : ‖(D v).2‖ ≤ (Real.exp δ + δ) * ‖v.1‖ := by
    calc
      _ ≤ ‖(D v).2 - (A v).2‖ + ‖(A v).2‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((D v).2 - (A v).2) (A v).2
      _ ≤ δ * ‖v.1‖ + Real.exp δ * ‖v.1‖ := by
        have hA : ‖(A v).2‖ ≤ Real.exp δ * ‖v.1‖ := by
          rw [ha₂]
          exact (C.lin_contract x hx v.2).trans
            (mul_le_mul_of_nonneg_left hcone (Real.exp_pos _).le)
        exact add_le_add h₂ hA
      _ = _ := by ring
  exact ⟨hHigh.trans ((mul_le_mul_of_nonneg_right hgap (norm_nonneg _)).trans hLow), hLow⟩

/-- The forward derivative preserves the unstable cone and expands its first coordinate. -/
theorem fderiv_fwd_cone_lower {x : M} (hx : x ∈ C.reg) (z : Coord du ds) (n : ℕ)
    (L : Eu du →L[ℝ] Eu ds) (hL : ‖L‖ ≤ 1) (hδ : 0 ≤ δ)
    (hgap : Real.exp δ + δ ≤ Real.exp (lam - δ) - δ) :
    ∀ u : Eu du, let D := fderiv ℝ (C.fwd x n) z
      ‖(D (u, L u)).2‖ ≤ ‖(D (u, L u)).1‖ ∧
        (Real.exp (lam - δ) - δ) ^ n * ‖u‖ ≤ ‖(D (u, L u)).1‖ := by
  let a := Real.exp (lam - δ) - δ
  have ha : 0 < a := (add_pos_of_pos_of_nonneg (Real.exp_pos _) hδ).trans_le hgap
  let D (m : ℕ) := fderiv ℝ (C.fwd x m) z
  have hDiff (m : ℕ) : Differentiable ℝ (C.fwd x m) := by
    induction m with
    | zero => exact differentiable_id
    | succ m ih =>
      exact ((C.contDiff_fext _).differentiable one_ne_zero).comp ih
  have hD (m : ℕ) : D (m + 1) =
      fderiv ℝ (C.fext ((⇑T)^[m] x)) (C.fwd x m z) ∘L D m := by
    exact (((C.contDiff_fext _).differentiable one_ne_zero _).hasFDerivAt.comp z
      (hDiff m z).hasFDerivAt).fderiv
  have hC (u : Eu du) (m : ℕ) :
      ‖(D m (u, L u)).2‖ ≤ ‖(D m (u, L u)).1‖ ∧
        a ^ m * ‖u‖ ≤ ‖(D m (u, L u)).1‖ := by
    induction m with
    | zero =>
      have hLip : ‖L u‖ ≤ ‖u‖ := (L.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
      simpa [D, LyapunovCharts.fwd, fderiv_id] using hLip
    | succ m ih =>
      have hc := fderiv_fwd_cone_step C (C.iterate_mem_reg hx m) hδ ih.1 hgap
        (z := C.fwd x m z)
      rw [hD]
      refine ⟨hc.1, ?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.2 ha.le).trans hc.2
  exact fun u => hC u n

open ChartBA10 in
/-- An initial horizontal slope in the unstable cone gives an invertible
projected forward derivative. -/
theorem projJac_fwd_pos {x : M} (hx : x ∈ C.reg) (z : Coord du ds) (n : ℕ)
    (L : Eu du →L[ℝ] Eu ds) (hL : ‖L‖ ≤ 1) (hδ : 0 ≤ δ)
    (hgap : Real.exp δ + δ ≤ Real.exp (lam - δ) - δ) :
    0 < projJac (fderiv ℝ (C.fwd x n) z) L := by
  have ha : 0 < Real.exp (lam - δ) - δ :=
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) hδ).trans_le hgap
  exact abs_pos.mpr (cdet_ne_zero_of_lower_bound _ (pow_pos ha n) fun a =>
    (fderiv_fwd_cone_lower C hx z n L hL hδ hgap a).2)

open ChartBA10 in
/-- The image of a horizontal tangent graph through a cone-preserving map
is itself a graph when the projected derivative is bounded below. -/
theorem exists_graphCLM_comp_of_cone_lower {A : Coord du ds →L[ℝ] Coord du ds}
    {L : Eu du →L[ℝ] Eu ds} {m : ℝ} (hm : 0 < m)
    (h : ∀ a : Eu du, ‖(A (a, L a)).2‖ ≤ ‖(A (a, L a)).1‖ ∧
      m * ‖a‖ ≤ ‖(A (a, L a)).1‖) :
    ∃ L' : Eu du →L[ℝ] Eu ds, ‖L'‖ ≤ 1 ∧
      A ∘L graphCLM L =
        graphCLM L' ∘L (ContinuousLinearMap.fst ℝ (Eu du) (Eu ds) ∘L A ∘L graphCLM L) := by
  let P := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds) ∘L A ∘L graphCLM L
  let Q := ContinuousLinearMap.snd ℝ (Eu du) (Eu ds) ∘L A ∘L graphCLM L
  obtain ⟨Pi, hPi, hiP, _⟩ := exists_inverse_of_lower_bound P hm (fun a => (h a).2)
  let L' := Q ∘L Pi
  have hL' : ‖L'‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a => ?_
    have hEq : P (Pi a) = a := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun f : Eu du →L[ℝ] Eu du => f a) hPi
    change ‖Q (Pi a)‖ ≤ 1 * ‖a‖
    rw [one_mul]
    exact (h (Pi a)).1.trans_eq (congrArg (fun u : Eu du => ‖u‖) hEq)
  refine ⟨L', hL', ?_⟩
  apply ContinuousLinearMap.ext
  intro a
  have hEq : Pi (P a) = a := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun f : Eu du →L[ℝ] Eu du => f a) hiP
  apply Prod.ext
  · rfl
  · change Q a = Q (Pi (P a))
    rw [hEq]

open ChartBA10 in
/-- A small affine transition changes the projected log-Jacobian of any
horizontal slope in the unstable cone by at most twice its linear error
times the unstable dimension. -/
theorem projJac_affine_transition_bound
    {A : Coord du ds →L[ℝ] Coord du ds} {L : Eu du →L[ℝ] Eu ds} {ε : ℝ}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ ε)
    (hε : ε ≤ 1 / 2) (hL : ‖L‖ ≤ 1) :
    0 < projJac A L ∧ |Real.log (projJac A L)| ≤ 2 * du * ε := by
  let P := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)
  let G := graphCLM L
  let I := ContinuousLinearMap.id ℝ (Eu du)
  let Q := P ∘L A ∘L G
  have hG : ‖G‖ ≤ 1 := by
    change ‖(ContinuousLinearMap.id ℝ (Eu du)).prod L‖ ≤ _
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le ContinuousLinearMap.norm_id_le hL
  have hQ : ‖Q - I‖ ≤ ε := by
    have hEq : I = P ∘L ContinuousLinearMap.id ℝ (Coord du ds) ∘L G := by ext a; rfl
    rw [hEq, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    calc
      _ ≤ ‖P‖ * ‖(A - ContinuousLinearMap.id ℝ (Coord du ds)) ∘L G‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(A - ContinuousLinearMap.id ℝ (Coord du ds)) ∘L G‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)
      _ ≤ ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hG)
      _ ≤ _ := hA
  have hLow (a : Eu du) : (1 / 2) * ‖a‖ ≤ ‖Q a‖ := by
    have hΔ := ((Q - I).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (hQ.trans hε) (norm_nonneg a))
    change ‖Q a - a‖ ≤ _ at hΔ
    have hTri : ‖a‖ ≤ ‖Q a‖ + ‖Q a - a‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (Q a) (Q a - a)
    linarith
  have hI (a : Eu du) : (1 / 2) * ‖a‖ ≤ ‖I a‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  refine ⟨abs_pos.mpr (cdet_ne_zero_of_lower_bound Q (by norm_num) hLow), ?_⟩
  have hDet := abs_log_cdet_sub_le Q I (by norm_num : 0 < (1 / 2 : ℝ)) hLow hI
  rw [cdet_id, abs_one, Real.log_one, sub_zero] at hDet
  change |Real.log (|cdet Q|)| ≤ _
  exact hDet.trans (by
    rw [div_div_eq_mul_div, div_one, mul_comm (du : ℝ) 2]
    exact mul_le_mul_of_nonneg_left hQ (by positivity))

/-- A small source transition takes graphs of slope at most one half into
the unstable cone. -/
theorem affine_transition_cone_lower
    {A : Coord du ds →L[ℝ] Coord du ds} {L : Eu du →L[ℝ] Eu ds} {ε : ℝ}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ ε)
    (hε : ε ≤ 1 / 4) (hL : ‖L‖ ≤ 1 / 2) (u : Eu du) :
    (‖(A (u, L u)).2‖ ≤ ‖(A (u, L u)).1‖ ∧
      (1 - ε) * ‖u‖ ≤ ‖(A (u, L u)).1‖) ∧
      ‖(A (u, L u)).2‖ ≤ (‖L‖ + ε) * ‖u‖ := by
  let w : Coord du ds := (u, L u)
  have hLw : ‖L u‖ ≤ (1 / 2) * ‖u‖ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hw : ‖w‖ = ‖u‖ := by
    change max ‖u‖ ‖L u‖ = ‖u‖
    exact max_eq_left (hLw.trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)))
  have hPert := ((A - ContinuousLinearMap.id ℝ (Coord du ds)).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [hw] at hPert
  change ‖A w - w‖ ≤ _ at hPert
  have h₁ : ‖(A w).1 - u‖ ≤ ε * ‖u‖ :=
    (show _ ≤ ‖A w - w‖ from le_max_left _ _).trans hPert
  have h₂ : ‖(A w).2 - L u‖ ≤ ε * ‖u‖ :=
    (show _ ≤ ‖A w - w‖ from le_max_right _ _).trans hPert
  have h₁' : ‖u‖ ≤ ‖(A w).1‖ + ‖(A w).1 - u‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (A w).1 ((A w).1 - u)
  have h₂' : ‖(A w).2‖ ≤ ‖(A w).2 - L u‖ + ‖L u‖ := by
    simpa only [sub_add_cancel] using norm_add_le ((A w).2 - L u) (L u)
  refine ⟨⟨by nlinarith only [h₁, h₂, h₁', h₂', hLw,
    mul_le_mul_of_nonneg_right hε (norm_nonneg u)], by nlinarith only [h₁, h₁']⟩, ?_⟩
  nlinarith only [h₂, h₂', L.le_opNorm u]

open ChartBA10 in
/-- The projected derivative of the orbit with its two affine chart changes
has the same logarithmic estimate as the derivative in the reference charts,
up to the two small affine errors. -/
theorem projJac_composed_affine_bound {x : M} (hx : x ∈ C.reg) (z : Coord du ds) (n : ℕ)
    {A B : Coord du ds →L[ℝ] Coord du ds} {ea eb : ℝ}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ ea)
    (hB : ‖B - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ eb)
    (hea : ea ≤ 1 / 4) (heb : eb ≤ 1 / 2)
    (L : Eu du →L[ℝ] Eu ds) (hL : ‖L‖ ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hgap : Real.exp δ + δ ≤ Real.exp (lam - δ) - δ) :
    let D := fderiv ℝ (C.fwd x n) z
    ∃ L₀ : Eu du →L[ℝ] Eu ds, ‖L₀‖ ≤ 1 ∧ ‖L₀‖ ≤ 2 * (‖L‖ + ea) ∧
      0 < projJac (B ∘L D ∘L A) L ∧
      |Real.log (projJac (B ∘L D ∘L A) L) - Real.log (projJac D L₀)| ≤
        2 * du * (ea + eb) := by
  intro D
  have hLow : 0 < 1 - ea := by linarith
  obtain ⟨L₀, hL₀, hIn⟩ := exists_graphCLM_comp_of_cone_lower hLow
    (fun u => (affine_transition_cone_lower hA hea hL u).1)
  let S := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds) ∘L A ∘L graphCLM L
  obtain ⟨Si, hSi, _, _⟩ := exists_inverse_of_lower_bound S hLow
    (fun u => (affine_transition_cone_lower hA hea hL u).1.2)
  have hea₀ : 0 ≤ ea := (norm_nonneg _).trans hA
  have hL₀' : ‖L₀‖ ≤ 2 * (‖L‖ + ea) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hii : S (Si u) = u := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun f : Eu du →L[ℝ] Eu du => f u) hSi
    have hn := (affine_transition_cone_lower hA hea hL (Si u)).1.2
    change (1 - ea) * ‖Si u‖ ≤ ‖S (Si u)‖ at hn
    rw [hii] at hn
    have hNorm : ‖Si u‖ ≤ 2 * ‖u‖ := by
      nlinarith only [hn, mul_le_mul_of_nonneg_right hea (norm_nonneg (Si u)), norm_nonneg (Si u)]
    have hQ := congrArg (fun f : Eu du →L[ℝ] Coord du ds => (f (Si u)).2) hIn
    change (A (Si u, L (Si u))).2 = L₀ (S (Si u)) at hQ
    rw [hii] at hQ
    rw [← hQ]
    exact ((affine_transition_cone_lower hA hea hL (Si u)).2.trans
      (mul_le_mul_of_nonneg_left hNorm (add_nonneg (norm_nonneg _) hea₀))).trans_eq (by ring)
  have hRate : 0 < Real.exp (lam - δ) - δ :=
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) hδ).trans_le hgap
  obtain ⟨L₁, hL₁, hOut⟩ := exists_graphCLM_comp_of_cone_lower (pow_pos hRate n)
    (fderiv_fwd_cone_lower C hx z n L₀ hL₀ hδ hgap)
  have hPa := projJac_affine_transition_bound hA (hea.trans (by norm_num)) (hL.trans (by norm_num))
  have hPb := projJac_affine_transition_bound hB heb hL₁
  have hPd := projJac_fwd_pos C hx z n L₀ hL₀ hδ hgap
  let P := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)
  let Q (M : Coord du ds →L[ℝ] Coord du ds) (L : Eu du →L[ℝ] Eu ds) := P ∘L M ∘L graphCLM L
  have hFact : Q (B ∘L D ∘L A) L = Q B L₁ ∘L Q D L₀ ∘L Q A L := by
    apply ContinuousLinearMap.ext
    intro u
    have h₁ := congrArg (fun f : Eu du →L[ℝ] Coord du ds => f u) hIn
    have h₂ := congrArg (fun f : Eu du →L[ℝ] Coord du ds => f (Q A L u)) hOut
    change A (graphCLM L u) = graphCLM L₀ (Q A L u) at h₁
    change D (graphCLM L₀ (Q A L u)) = graphCLM L₁ (Q D L₀ (Q A L u)) at h₂
    change P (B (D (A (graphCLM L u)))) = P (B (graphCLM L₁ (Q D L₀ (Q A L u))))
    rw [h₁, h₂]
  have hProd : projJac (B ∘L D ∘L A) L = projJac B L₁ * (projJac D L₀ * projJac A L) := by
    change |cdet (Q (B ∘L D ∘L A) L)| = |cdet (Q B L₁)| * (|cdet (Q D L₀)| * |cdet (Q A L)|)
    rw [hFact, cdet_comp, cdet_comp, abs_mul, abs_mul]
  refine ⟨L₀, hL₀, hL₀', by rw [hProd]; exact mul_pos hPb.1 (mul_pos hPd hPa.1), ?_⟩
  rw [hProd, Real.log_mul hPb.1.ne' (mul_pos hPd hPa.1).ne', Real.log_mul hPd.ne' hPa.1.ne']
  have hEq : Real.log (projJac B L₁) + (Real.log (projJac D L₀) + Real.log (projJac A L)) -
      Real.log (projJac D L₀) = Real.log (projJac B L₁) + Real.log (projJac A L) := by ring
  rw [hEq]
  exact (abs_add_le _ _).trans ((add_le_add hPb.2 hPa.2).trans_eq (by ring))

end RenormalisationCLT.Pesin.Maldonado
