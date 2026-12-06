import RenormalisationCLT.Pesin.Maldonado.Basic
import RenormalisationCLT.Pesin.Unstable.GlobalChartExtension

/-! Quantitative reparametrization of a horizontal graph by an affine coordinate change. -/

open Set Metric
open scoped ContDiff NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

private theorem graph_lipschitz_one {g : Eu du → Eu ds} (hg : LipschitzWith 1 g) :
    LipschitzWith 1 (fun a : Eu du => (a, g a)) := by
  simpa using LipschitzWith.id.prodMk hg

private theorem affine_horizontal_equiv (A : Coord du ds →L[ℝ] Coord du ds)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 8)
    (b : Coord du ds) {g : Eu du → Eu ds}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith 1 g) :
    ∃ e : Eu du ≃ₜ Eu du,
      (∀ a, e a = (A (a, g a) + b).1) ∧
      ContDiff ℝ 1 (e : Eu du → Eu du) ∧ ContDiff ℝ 1 (e.symm : Eu du → Eu du) ∧
      LipschitzWith 2 (e.symm : Eu du → Eu du) := by
  let E := A - ContinuousLinearMap.id ℝ (Coord du ds)
  let h (a : Eu du) := (E (a, g a) + b).1
  have hSmooth : ContDiff ℝ 1 h :=
    ((E.contDiff.comp (contDiff_id.prodMk hg)).add contDiff_const).fst
  have hE : LipschitzWith (1 / 8) E :=
    ContinuousLinearMap.opNorm_le_iff_lipschitzWith.mp (by exact_mod_cast hA)
  have hh : LipschitzWith (1 / 8) h := by
    apply LipschitzWith.of_dist_le_mul
    intro a a'
    have hb := (hE.comp (graph_lipschitz_one hLip)).dist_le_mul a a'
    calc
      _ ≤ dist (E (a, g a) + b) (E (a', g a') + b) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      _ ≤ _ := by simpa only [dist_add_right, mul_one, Function.comp_apply] using hb
  have hId : ‖(((ContinuousLinearEquiv.refl ℝ (Eu du)).symm : Eu du ≃L[ℝ] Eu du) :
      Eu du →L[ℝ] Eu du)‖₊ ≤ (1 : ℝ≥0) := by
    exact_mod_cast (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Eu du))
  obtain ⟨e, he, hs, hs', hDev⟩ := PesinCore.exists_homeomorph_add_lipschitz
    (ContinuousLinearEquiv.refl ℝ (Eu du)) hSmooth hh hId (by norm_num)
  refine ⟨e, ?_, hs, hs', ?_⟩
  · intro a
    rw [he]
    simp [h, E]
    abel
  · have hInv : (⇑e.symm : Eu du → Eu du) = fun a => (e.symm a - a) + a := by
      funext a
      abel
    rw [hInv]
    refine (hDev.add (LipschitzWith.id : LipschitzWith 1 (id : Eu du → Eu du))).weaken ?_
    exact_mod_cast (by norm_num : (2 : ℝ) * 1 ^ 2 * (1 / 8) + 1 ≤ 2)

private theorem opNorm_graphCLM_le_one {L : Eu du →L[ℝ] Eu ds} (hL : ‖L‖ ≤ 1) :
    ‖graphCLM L‖ ≤ 1 := by
  rw [graphCLM, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le ContinuousLinearMap.norm_id_le hL

private theorem opNorm_graphCLM_sub (L L' : Eu du →L[ℝ] Eu ds) :
    ‖graphCLM L - graphCLM L'‖ = ‖L - L'‖ := by
  have heq : graphCLM L - graphCLM L' = (0 : Eu du →L[ℝ] Eu du).prod (L - L') := by
    apply ContinuousLinearMap.ext
    intro a
    exact Prod.ext (sub_self a) rfl
  rw [heq, ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- A near-identity affine coordinate change takes a globally horizontal graph to a
global graph. On the unstable ball of radius τ/2 both the old and new graph lie in
their coordinate balls of radius τ, provided the translation is at most τ/8. -/
theorem exists_affine_graph_transport (A : Coord du ds →L[ℝ] Coord du ds)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 8)
    (b : Coord du ds) {g : Eu du → Eu ds} {α K τ : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hg : IsC1Hol α K g) (hLip : LipschitzWith 1 g) (hzero : g 0 = 0)
    (hτ : 0 < τ) (hb : ‖b‖ ≤ τ / 8) :
    ∃ (e : Eu du ≃ₜ Eu du) (g' : Eu du → Eu ds),
      (∀ u, A (u, g u) + b = (e u, g' (e u))) ∧
      IsC1Hol α (max 4 (20 * K * (2 : ℝ) ^ α)) g' ∧
      ContDiff ℝ 1 (e.symm : Eu du → Eu du) ∧
      LipschitzWith 2 (e.symm : Eu du → Eu du) ∧
      (∀ a, ‖fderiv ℝ g' a‖ ≤ 2 * (‖fderiv ℝ g (e.symm a)‖ +
        ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖)) ∧
      (∀ a, ‖a‖ < τ / 2 → ‖e.symm a‖ < 5 * τ / 7 ∧ ‖g' a‖ < τ) := by
  obtain ⟨e, he, hE, hEi, hLipI⟩ := affine_horizontal_equiv A hA b hg.1 hLip
  let F (u : Eu du) : Coord du ds := A (u, g u) + b
  let g' (a : Eu du) := (F (e.symm a)).2
  let D (u : Eu du) := (ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)).comp
    (A.comp (graphCLM (fderiv ℝ g u)))
  let S (u : Eu du) := (ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)).comp
    (A.comp (graphCLM (fderiv ℝ g u)))
  let L (a : Eu du) := fderiv ℝ g' a
  let R (a : Eu du) := fderiv ℝ e.symm a
  have hnormA : ‖A‖ ≤ 9 / 8 := by
    calc
      ‖A‖ = ‖(A - ContinuousLinearMap.id ℝ (Coord du ds)) +
          ContinuousLinearMap.id ℝ (Coord du ds)‖ := by rw [sub_add_cancel]
      _ ≤ 1 / 8 + 1 := (norm_add_le _ _).trans (add_le_add hA ContinuousLinearMap.norm_id_le)
      _ = _ := by ring
  have hnormAb : ‖A‖ ≤ 2 := hnormA.trans (by norm_num)
  have hF (u : Eu du) : HasFDerivAt F (A.comp (graphCLM (fderiv ℝ g u))) u :=
    (A.hasFDerivAt.comp u ((hasFDerivAt_id u).prodMk
      (hg.1.differentiable one_ne_zero u).hasFDerivAt)).add_const b
  have hSmooth : ContDiff ℝ 1 g' :=
    ((A.contDiff.comp (contDiff_id.prodMk hg.1)).add contDiff_const).snd.comp hEi
  have hD (u : Eu du) : HasFDerivAt e (D u) u := by
    exact (funext he).symm ▸ (hF u).fst
  have hS (u : Eu du) : HasFDerivAt (fun v => (F v).2) (S u) u := (hF u).snd
  have hG (a : Eu du) : L a = (S (e.symm a)).comp (R a) :=
    ((hS (e.symm a)).comp a (hEi.differentiable one_ne_zero a).hasFDerivAt).fderiv
  have hRD (a : Eu du) : (D (e.symm a)).comp (R a) = ContinuousLinearMap.id ℝ (Eu du) := by
    have hId : (⇑e : Eu du → Eu du) ∘ e.symm = id := funext e.apply_symm_apply
    exact ((hD (e.symm a)).comp a (hEi.differentiable one_ne_zero a).hasFDerivAt).fderiv.symm.trans
      (by rw [hId, fderiv_id])
  have hLD (a : Eu du) : (L (e a)).comp (D a) = S a := by
    have heq : g' ∘ e = fun a => (F a).2 := by funext a; simp [g']
    rw [← ((hSmooth.differentiable one_ne_zero (e a)).hasFDerivAt.comp a (hD a)).fderiv,
      heq, (hS a).fderiv]
  have hR (a : Eu du) : ‖R a‖ ≤ 2 := by
    exact norm_fderiv_le_of_lipschitz ℝ hLipI
  have hL (a : Eu du) : ‖L a‖ ≤ 4 := by
    have hdg : ‖fderiv ℝ g (e.symm a)‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hLip
    have hProd : ‖A.comp (graphCLM (fderiv ℝ g (e.symm a)))‖ ≤ 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (opNorm_graphCLM_le_one hdg)).trans hnormAb)
    rw [hG]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hS' : ‖S (e.symm a)‖ ≤ 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans hProd)
    calc
      _ ≤ 2 * 2 := mul_le_mul hS' (hR a) (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hdiff {d : ℕ}
      (p : Coord du ds →L[ℝ] Eu d) (hp : ‖p‖ ≤ 1) (u v : Eu du) :
      ‖p.comp (A.comp (graphCLM (fderiv ℝ g u))) -
        p.comp (A.comp (graphCLM (fderiv ℝ g v)))‖ ≤ 2 * (K * ‖u - v‖ ^ α) := by
    rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_sub]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp)).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [opNorm_graphCLM_sub]
            exact mul_le_mul hnormAb (hg.2.2 u v) (norm_nonneg _) (by norm_num)))
  have hLdiff (a a' : Eu du) : ‖L a - L a'‖ ≤ 20 * K * (2 : ℝ) ^ α * ‖a - a'‖ ^ α := by
    let u := e.symm a
    let v := e.symm a'
    have lua : L a ∘L D u = S u := by simpa [u] using hLD u
    have lva : L a' ∘L D v = S v := by simpa [v] using hLD v
    have heq : L a - L a' = (S u - S v - (L a').comp (D u - D v)).comp (R a) := by
      have hh : S u - S v - (L a').comp (D u - D v) = (L a - L a').comp (D u) := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, lua, lva]
        abel
      rw [hh, ContinuousLinearMap.comp_assoc, hRD a, ContinuousLinearMap.comp_id]
    have hs : ‖S u - S v‖ ≤ 2 * (K * ‖u - v‖ ^ α) :=
      hdiff (ContinuousLinearMap.snd ℝ (Eu du) (Eu ds))
        (ContinuousLinearMap.norm_snd_le ℝ (Eu du) (Eu ds)) u v
    have hd : ‖D u - D v‖ ≤ 2 * (K * ‖u - v‖ ^ α) :=
      hdiff (ContinuousLinearMap.fst ℝ (Eu du) (Eu ds))
        (ContinuousLinearMap.norm_fst_le ℝ (Eu du) (Eu ds)) u v
    have hPower : ‖u - v‖ ^ α ≤ (2 : ℝ) ^ α * ‖a - a'‖ ^ α := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ hα
      simpa only [u, v, ← dist_eq_norm, NNReal.coe_ofNat] using hLipI.dist_le_mul a a'
    rw [heq]
    calc
      _ ≤ (‖S u - S v‖ + ‖(L a').comp (D u - D v)‖) * 2 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (norm_sub_le _ _) (hR a) (norm_nonneg _) (by positivity))
      _ ≤ (2 * (K * ‖u - v‖ ^ α) + 4 * (2 * (K * ‖u - v‖ ^ α))) * 2 := by
        exact mul_le_mul_of_nonneg_right
          (add_le_add hs ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hL a') hd (norm_nonneg _) (by norm_num)))) (by norm_num)
      _ = 20 * K * ‖u - v‖ ^ α := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hPower (by positivity)).trans_eq (by ring)
  refine ⟨e, g', fun u => Prod.ext (he u).symm (by simp [g', F]), ⟨hSmooth, ?_, ?_⟩, hEi, hLipI,
    ?_, ?_⟩
  · exact fun a => (hL a).trans (le_max_left _ _)
  · intro a a'
    exact (hLdiff a a').trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro a
    let V := fderiv ℝ g (e.symm a)
    let E := A - ContinuousLinearMap.id ℝ (Coord du ds)
    let p := ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)
    have hS' : S (e.symm a) = V + p.comp (E.comp (graphCLM V)) := by
      apply ContinuousLinearMap.ext
      intro w
      change (A (w, V w)).2 = V w + (E (w, V w)).2
      simp [E]
    have hDev : ‖p.comp (E.comp (graphCLM V))‖ ≤ ‖E‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans <|
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) (opNorm_graphCLM_le_one
              (norm_fderiv_le_of_lipschitz ℝ hLip)))
    change ‖L a‖ ≤ 2 * (‖V‖ + ‖E‖)
    rw [hG, hS']
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul ((norm_add_le _ _).trans (add_le_add le_rfl hDev))
      (hR _) (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro a ha
    let u := e.symm a
    have hu : ‖((u, g u) : Coord du ds)‖ = ‖u‖ := by
      simp only [Prod.norm_def]
      apply max_eq_left
      have hl := hLip.dist_le_mul u 0
      simpa [hzero, dist_zero_right] using hl
    let E := A - ContinuousLinearMap.id ℝ (Coord du ds)
    have ha' : a = u + (E (u, g u) + b).1 := by
      rw [← e.apply_symm_apply a, he]
      simp [E, u]
      abel
    have hDev : ‖(E (u, g u) + b).1‖ ≤ (1 / 8) * ‖u‖ + τ / 8 := by
      refine (norm_fst_le _).trans ((norm_add_le _ _).trans (add_le_add ?_ hb))
      exact (E.le_opNorm _).trans (by rw [hu]; gcongr)
    have hLower : ‖u‖ ≤ ‖a‖ + ((1 / 8) * ‖u‖ + τ / 8) := by
      have hEq : u = a - (E (u, g u) + b).1 := by rw [ha', add_sub_cancel_right]
      exact (congrArg norm hEq).le.trans ((norm_sub_le _ _).trans (add_le_add le_rfl hDev))
    have hu' : ‖u‖ < 5 * τ / 7 := by linarith
    refine ⟨hu', (norm_snd_le _).trans_lt ?_⟩
    change ‖F u‖ < τ
    have hbound : ‖F u‖ ≤ (9 / 8) * ‖u‖ + τ / 8 :=
      (norm_add_le _ _).trans (add_le_add ((A.le_opNorm _).trans
        (by rw [hu]; gcongr)) hb)
    linarith

end RenormalisationCLT.Pesin.Maldonado
