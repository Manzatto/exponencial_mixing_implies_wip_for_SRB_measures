import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSGraphCoordinates
import RenormalisationCLT.Pesin.Maldonado.GoodBoxesData

/-! Small affine transitions preserve the regularity needed for fake leaves. -/

open Set
open scoped NNReal

noncomputable section

set_option synthInstance.maxHeartbeats 65000

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

/-- The fibers of an affine horizontal label close to projection have constant
graph derivatives and uniform slope. -/
theorem exists_csGraphFoliation_of_affine_transition
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) {e : ℝ≥0}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ (e : ℝ))
    (he : (e : ℝ) ≤ 1 / 2) :
    ∃ F : CSGraphFoliation du ds,
      (∀ y, F.leaf y = {p | (A p + v).1 = (A y + v).1}) ∧
      (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ 2 * (e : ℝ)) ∧
      ∀ y b c, fderiv ℝ (F.Φ y) b = fderiv ℝ (F.Φ y) c := by
  let E := Coord du ds
  let P := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)
  let g (p : E) := (A p + v).1
  let L : E →L[ℝ] Eu du := P ∘L (A - ContinuousLinearMap.id ℝ E)
  have hL : ‖L‖ ≤ (e : ℝ) := calc
    _ ≤ ‖P‖ * ‖A - ContinuousLinearMap.id ℝ E‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A - ContinuousLinearMap.id ℝ E‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)
    _ ≤ _ := hA
  have hEq (p : E) : g p - p.1 = L p + v.1 := by
    change (A p).1 + v.1 - p.1 = ((A p).1 - p.1) + v.1
    abel
  have hLip : LipschitzWith e (fun p : E => g p - p.1) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    change dist (g p - p.1) (g q - q.1) ≤ _
    rw [hEq, hEq, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, dist_eq_norm]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hg : ContDiff ℝ 1 g := (A.contDiff.add contDiff_const).fst
  obtain ⟨F, hF, hSlope⟩ := exists_csGraphFoliation_of_near_projection g hg hLip he
  refine ⟨F, hF, hSlope, fun y b c => ?_⟩
  let G (b : Eu ds) : E := (F.Φ y b, b)
  have hGraph (b : Eu ds) : g (G b) = g y :=
    (Set.ext_iff.mp (hF y) (G b)).mp (show G b ∈ F.leaf y from rfl)
  have hAdd (b c : Eu ds) : F.Φ y (b + c) = F.Φ y b + F.Φ y c - F.Φ y 0 := by
    have hS : g (G b + G c - G 0) = g y := by
      have hCalc : g (G b + G c - G 0) = g (G b) + g (G c) - g (G 0) := by
        simp only [g, map_sub, map_add, Prod.fst_add, Prod.fst_sub]
        abel
      rw [hCalc, hGraph b, hGraph c, hGraph 0, add_sub_cancel_right]
    have hMem := (Set.ext_iff.mp (hF y) (G b + G c - G 0)).mpr hS
    change F.Φ y b + F.Φ y c - F.Φ y 0 = F.Φ y (b + c - 0) at hMem
    simpa only [sub_zero] using hMem.symm
  have hD (b : Eu ds) : fderiv ℝ (F.Φ y) b = fderiv ℝ (F.Φ y) 0 := by
    have hTrans : F.Φ y = fun t => F.Φ y (t - b) + (F.Φ y b - F.Φ y 0) := by
      funext t
      rw [← add_sub_assoc, ← hAdd, sub_add_cancel]
    have hShift : HasFDerivAt (fun t : Eu ds => t - b) (ContinuousLinearMap.id ℝ (Eu ds)) b :=
      (hasFDerivAt_id (𝕜 := ℝ) b).sub_const b
    have hZero : HasFDerivAt (F.Φ y) (fderiv ℝ (F.Φ y) 0) ((fun t : Eu ds => t - b) b) := by
      change HasFDerivAt (F.Φ y) (fderiv ℝ (F.Φ y) 0) (b - b)
      rw [sub_self]
      exact ((F.contDiff y).differentiable one_ne_zero 0).hasFDerivAt
    have hOther := ((hZero.comp b (f := fun t : Eu ds => t - b) hShift).add_const (F.Φ y b - F.Φ y 0)).fderiv
    change fderiv ℝ (fun t => F.Φ y (t - b) + (F.Φ y b - F.Φ y 0)) b =
      fderiv ℝ (F.Φ y) 0 ∘L ContinuousLinearMap.id ℝ (Eu ds) at hOther
    rw [← hTrans, ContinuousLinearMap.comp_id] at hOther
    exact hOther
  rw [hD b, hD c]

set_option maxHeartbeats 1000000 in
/-- A change by a small affine map reparametrizes a vertical graph over the
whole stable coordinate space. The Hölder exponent of the graph is preserved. -/
theorem affine_image_csGraph_isC1Hol
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) {e : ℝ≥0}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ (e : ℝ))
    (he : (e : ℝ) ≤ 1 / 2) {α L : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1) {φ : Eu ds → Eu du} (hφ : IsC1Hol α L φ) :
    ∃ ψ : Eu ds → Eu du, IsC1Hol α (12 * (L + (e : ℝ))) ψ ∧
      (fun p => A p + v) '' {p : Coord du ds | p.1 = φ p.2} = {p | p.1 = ψ p.2} := by
  let E := Coord du ds
  let J := ContinuousLinearMap.id ℝ E
  let R := A - J
  let P := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)
  let Q := ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)
  let G (x : Eu ds) : E := (φ x, x)
  let U (x : Eu ds) := (A (G x) + v).1
  let d (x : Eu ds) := (R (G x) + v).2
  have hG : ContDiff ℝ 1 G := hφ.1.prodMk contDiff_id
  have hU : ContDiff ℝ 1 U := ((A.contDiff.comp hG).add contDiff_const).fst
  have hd : ContDiff ℝ 1 d := ((R.contDiff.comp hG).add contDiff_const).snd
  have hGDeriv (x : Eu ds) : HasFDerivAt G
      ((fderiv ℝ φ x).prod (ContinuousLinearMap.id ℝ (Eu ds))) x :=
    ((hφ.1.differentiable one_ne_zero x).hasFDerivAt).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  let Dg (x : Eu ds) := fderiv ℝ G x
  have hDg (x : Eu ds) : ‖Dg x‖ ≤ 1 := by
    change ‖fderiv ℝ G x‖ ≤ _
    rw [(hGDeriv x).fderiv, ContinuousLinearMap.opNorm_prod]
    exact max_le ((hφ.2.1 x).trans hL₁) (ContinuousLinearMap.norm_id_le)
  have hDgHol (x y : Eu ds) : ‖Dg x - Dg y‖ ≤ L * ‖x - y‖ ^ α := by
    change ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ _
    rw [(hGDeriv x).fderiv, (hGDeriv y).fderiv,
      show (fderiv ℝ φ x).prod (ContinuousLinearMap.id ℝ (Eu ds)) -
          (fderiv ℝ φ y).prod (ContinuousLinearMap.id ℝ (Eu ds)) =
          (fderiv ℝ φ x - fderiv ℝ φ y).prod 0 by
        ext u <;> simp,
      ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact hφ.2.2 x y
  let Qr := Q ∘L R
  let Pr := P ∘L R
  have hQr : ‖Qr‖ ≤ (e : ℝ) := calc
    _ ≤ ‖Q‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ := mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)
    _ ≤ _ := hA
  have hPr : ‖Pr‖ ≤ (e : ℝ) := calc
    _ ≤ ‖P‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ := mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)
    _ ≤ _ := hA
  have hdD (x : Eu ds) : HasFDerivAt d (Qr ∘L Dg x) x := by
    exact (Qr.hasFDerivAt.comp x (hG.differentiable one_ne_zero x).hasFDerivAt).add_const v.2
  have hdLip : LipschitzWith e d := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hd.differentiable one_ne_zero)
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ d x‖ ≤ (e : ℝ)
    rw [(hdD x).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hDg x)).trans hQr)
  let I := ContinuousLinearEquiv.refl ℝ (Eu ds)
  have hI : ‖(I.symm : Eu ds →L[ℝ] Eu ds)‖₊ ≤ (1 : ℝ≥0) := by
    exact_mod_cast (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Eu ds))
  obtain ⟨S, hS, hS₁, hSInv, hDev⟩ :=
    PesinCore.exists_homeomorph_add_lipschitz I hd hdLip hI (by simpa using he)
  have hStable (x : Eu ds) : S x = (A (G x) + v).2 := by
    rw [hS]
    change x + ((A (G x)).2 - x + v.2) = (A (G x)).2 + v.2
    abel
  have hInvLip : LipschitzWith 2 S.symm := by
    have hDev' : LipschitzWith (2 * e) (fun y : Eu ds => S.symm y - y) := by
      simpa only [one_pow, mul_one, I, ContinuousLinearEquiv.refl_symm,
        ContinuousLinearEquiv.refl_apply] using hDev
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := hDev'.dist_le_mul x y
    rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, dist_eq_norm] at h
    have hΔ : S.symm x - S.symm y = ((S.symm x - x) - (S.symm y - y)) + (x - y) := by abel
    change ‖S.symm x - S.symm y‖ ≤ (2 : ℝ) * ‖x - y‖
    rw [hΔ]
    exact (norm_add_le _ _).trans (by nlinarith only [h, he, norm_nonneg (x - y)])
  let DS (x : Eu ds) := fderiv ℝ S x
  let V (x : Eu ds) := fderiv ℝ S.symm x
  have hV (x : Eu ds) : ‖V x‖ ≤ 2 :=
    norm_fderiv_le_of_lipschitz ℝ hInvLip
  have hDS (x : Eu ds) : DS x = ContinuousLinearMap.id ℝ (Eu ds) + Qr ∘L Dg x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).add (hdD x)
    have hEq : (S : Eu ds → Eu ds) = fun x => x + d x := funext hS
    change fderiv ℝ (S : Eu ds → Eu ds) x = _
    rw [hEq]
    exact h.fderiv
  have hDSDiff (x y : Eu ds) : ‖DS x - DS y‖ ≤ (e : ℝ) * (L * ‖x - y‖ ^ α) := by
    rw [hDS x, hDS y, add_sub_add_left_eq_sub, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hQr (hDgHol x y) (norm_nonneg _) (NNReal.coe_nonneg _))
  have hVS (x : Eu ds) : V x ∘L DS (S.symm x) = ContinuousLinearMap.id ℝ (Eu ds) := by
    have h := ((hSInv.differentiable one_ne_zero (S (S.symm x))).hasFDerivAt.comp (S.symm x)
      (hS₁.differentiable one_ne_zero (S.symm x)).hasFDerivAt).fderiv
    rw [show (S.symm : Eu ds → Eu ds) ∘ S = id from funext S.symm_apply_apply,
      fderiv_id, S.apply_symm_apply] at h
    exact h.symm
  have hSV (x : Eu ds) : DS (S.symm x) ∘L V x = ContinuousLinearMap.id ℝ (Eu ds) := by
    have h := ((hS₁.differentiable one_ne_zero (S.symm x)).hasFDerivAt.comp x
      (hSInv.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [show (S : Eu ds → Eu ds) ∘ S.symm = id from funext S.apply_symm_apply, fderiv_id] at h
    exact h.symm
  have hPow (x y : Eu ds) : ‖S.symm x - S.symm y‖ ^ α ≤ 2 * ‖x - y‖ ^ α := by
    have hLip := hInvLip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat] at hLip
    calc
      _ ≤ (2 * ‖x - y‖) ^ α := Real.rpow_le_rpow (norm_nonneg _) hLip hα
      _ = 2 ^ α * ‖x - y‖ ^ α := Real.mul_rpow (by norm_num) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hα₁)
        (Real.rpow_nonneg (norm_nonneg _) _)
  have hVDiff (x y : Eu ds) : ‖V x - V y‖ ≤ 8 * (e : ℝ) * L * ‖x - y‖ ^ α := by
    have hEq : V x - V y =
        (V x ∘L (DS (S.symm y) - DS (S.symm x))) ∘L V y := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_assoc, hSV y, ContinuousLinearMap.comp_id,
        hVS x, ContinuousLinearMap.id_comp]
    have hds := (hDSDiff (S.symm y) (S.symm x)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hPow y x) hL₀) (NNReal.coe_nonneg _))
    rw [norm_sub_rev y x] at hds
    rw [hEq]
    calc
      _ ≤ ‖V x‖ * ‖DS (S.symm y) - DS (S.symm x)‖ * ‖V y‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 2 * ((e : ℝ) * (L * (2 * ‖x - y‖ ^ α))) * 2 := by
        have hDiff := norm_nonneg (DS (S.symm y) - DS (S.symm x))
        have hMid := mul_le_mul (hV x) hds hDiff (show (0 : ℝ) ≤ 2 by norm_num)
        exact mul_le_mul hMid (hV y) (norm_nonneg _)
          (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (hDiff.trans hds))
      _ = _ := by ring
  let DU (x : Eu ds) := fderiv ℝ U x
  have hDU (x : Eu ds) : DU x = fderiv ℝ φ x + Pr ∘L Dg x := by
    have h := ((hφ.1.differentiable one_ne_zero x).hasFDerivAt.add
      ((Pr.hasFDerivAt.comp x (hG.differentiable one_ne_zero x).hasFDerivAt).add_const v.1)).fderiv
    have hEq : U = fun x => φ x + (Pr (G x) + v.1) := by
      funext x
      change (A (G x)).1 + v.1 = φ x + (((A (G x)).1 - φ x) + v.1)
      abel
    change fderiv ℝ U x = _
    rw [hEq]
    exact h
  have hDU₀ (x : Eu ds) : ‖DU x‖ ≤ L + (e : ℝ) := by
    rw [hDU]
    exact (norm_add_le _ _).trans (add_le_add (hφ.2.1 x)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hDg x)).trans hPr)))
  have hDUDiff (x y : Eu ds) : ‖DU x - DU y‖ ≤ (1 + (e : ℝ)) * (L * ‖x - y‖ ^ α) := by
    rw [hDU x, hDU y, add_sub_add_comm, ← ContinuousLinearMap.comp_sub]
    calc
      _ ≤ ‖fderiv ℝ φ x - fderiv ℝ φ y‖ + ‖Pr ∘L (Dg x - Dg y)‖ := norm_add_le _ _
      _ ≤ L * ‖x - y‖ ^ α + (e : ℝ) * (L * ‖x - y‖ ^ α) :=
        add_le_add (hφ.2.2 x y) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hPr (hDgHol x y) (norm_nonneg _) (NNReal.coe_nonneg _)))
      _ = _ := by ring
  let ψ := U ∘ S.symm
  have hDer (x : Eu ds) : fderiv ℝ ψ x = DU (S.symm x) ∘L V x :=
    ((hU.differentiable one_ne_zero _).hasFDerivAt.comp x
      (hSInv.differentiable one_ne_zero _).hasFDerivAt).fderiv
  have hψHol : IsC1Hol α (12 * (L + (e : ℝ))) ψ := by
    refine ⟨hU.comp hSInv, fun x => ?_, fun x y => ?_⟩
    · rw [hDer]
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hDU₀ _) (hV _) (norm_nonneg _) (by positivity))).trans (by linarith)
    · rw [hDer x, hDer y]
      let X := DU (S.symm x)
      let Y := DU (S.symm y)
      have hEq : X ∘L V x - Y ∘L V y =
          (X - Y) ∘L V x + Y ∘L (V x - V y) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
        abel
      change ‖X ∘L V x - Y ∘L V y‖ ≤ _
      rw [hEq]
      have h1 := (hDUDiff (S.symm x) (S.symm y)).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hPow x y) hL₀) (by positivity : 0 ≤ 1 + (e : ℝ)))
      have h2 := hVDiff x y
      have hD₁ : (1 + (e : ℝ)) * (L * (2 * ‖x - y‖ ^ α)) * 2 ≤
          6 * L * ‖x - y‖ ^ α := by
        have h := mul_le_mul_of_nonneg_right he (mul_nonneg hL₀ (Real.rpow_nonneg (norm_nonneg (x - y)) α))
        nlinarith only [h]
      have hD₂ : (L + (e : ℝ)) * (8 * (e : ℝ) * L * ‖x - y‖ ^ α) ≤
          6 * L * ‖x - y‖ ^ α := by
        have h := mul_nonneg hL₀ (Real.rpow_nonneg (norm_nonneg (x - y)) α)
        have hLe : (L + (e : ℝ)) * (e : ℝ) ≤ 3 / 4 := by
          calc
            _ ≤ (3 / 2) * (1 / 2) := mul_le_mul (by linarith) he (NNReal.coe_nonneg _) (by norm_num)
            _ = _ := by norm_num
        nlinarith only [mul_le_mul_of_nonneg_right hLe h]
      calc
        _ ≤ ‖(X - Y) ∘L V x‖ + ‖Y ∘L (V x - V y)‖ := norm_add_le _ _
        _ ≤ ‖X - Y‖ * ‖V x‖ + ‖Y‖ * ‖V x - V y‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ (1 + (e : ℝ)) * (L * (2 * ‖x - y‖ ^ α)) * 2 +
            (L + (e : ℝ)) * (8 * (e : ℝ) * L * ‖x - y‖ ^ α) :=
          add_le_add (mul_le_mul h1 (hV x) (norm_nonneg _) (by positivity))
            (mul_le_mul (hDU₀ _) h2 (norm_nonneg _) (by positivity))
        _ ≤ 12 * (L + (e : ℝ)) * ‖x - y‖ ^ α := by
          have h := mul_nonneg (NNReal.coe_nonneg e) (Real.rpow_nonneg (norm_nonneg (x - y)) α)
          nlinarith only [hD₁, hD₂, h]
  refine ⟨ψ, hψHol, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q = G q.2 := Prod.ext hq rfl
    change (A q + v).1 = ψ (A q + v).2
    rw [hq', ← hStable]
    exact congrArg U (S.symm_apply_apply _).symm
  · intro hp
    refine ⟨G (S.symm p.2), rfl, Prod.ext ?_ ?_⟩
    · exact hp.symm
    · exact (hStable (S.symm p.2)).symm.trans (S.apply_symm_apply p.2)

open MeasureTheory in
/-- Reparametrize a set contained in a reference graph in the original box
chart. The restriction of the domain gives precisely the centre-stable base
used for (F1). -/
theorem image_symm_subset_vGraph_of_affine_transition
    {M : Type*} [MetricSpace M] [MeasurableSpace M] {T : M ≃ₜ M} {μ : Measure M}
    {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)
    {B : BoxFamily M du ds} {τ ε D γ l r ξ : ℝ}
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (j : Fin B.N)
    {w : M} {S : Set M} (hS : S ⊆ (C.chart w).target)
    (hSBox : S ⊆ B.box C ξ r j) {φ : Eu ds → Eu du} {α L : ℝ}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1)
    (hφ : IsC1Hol α L φ) (hGraph : (C.chart w).symm '' S ⊆ {p | p.1 = φ p.2})
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) {e : ℝ≥0}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ (e : ℝ))
    (he : (e : ℝ) ≤ 1 / 2)
    (hAff : ∀ p ∈ (C.chart w).source, (C.chart (B.z j)).symm (C.chart w p) = A p + v) :
    ∃ ψ : Eu ds → Eu du, IsC1Hol α (12 * (L + (e : ℝ))) ψ ∧
      (fun p => A p + v) '' {p | p.1 = φ p.2} = {q | q.1 = ψ q.2} ∧
      (C.chart (B.z j)).symm '' S ⊆ vGraph (B.c j) r ψ := by
  obtain ⟨ψ, hψ, hψEq⟩ := affine_image_csGraph_isC1Hol A v hA he hα hα₁ hL₀ hL₁ hφ
  refine ⟨ψ, hψ, hψEq, ?_⟩
  rintro q ⟨y, hy, rfl⟩
  let p := (C.chart w).symm y
  have hp : p ∈ (C.chart w).source := (C.chart w).map_target (hS hy)
  have hEq : (C.chart (B.z j)).symm y = A p + v := by
    have hP : C.chart w p = y := (C.chart w).right_inv (hS hy)
    have h := hAff p hp
    rwa [hP] at h
  have hMem : (C.chart (B.z j)).symm y ∈ {p | p.1 = ψ p.2} := by
    rw [← hψEq, hEq]
    exact mem_image_of_mem _ (hGraph (mem_image_of_mem _ hy))
  refine ⟨?_, hMem⟩
  obtain ⟨z, hz, rfl⟩ := hSBox hy
  rw [(C.chart (B.z j)).left_inv (C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j hz))]
  exact hz.2

end RenormalisationCLT.Pesin.Maldonado
