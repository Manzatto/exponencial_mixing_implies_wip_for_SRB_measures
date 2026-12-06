import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSAffineGraphs

/-! Smooth base changes for parallel transverse sections in two affine charts. -/

open Set
open scoped ContDiff NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

/-- Stable-coordinate projection across a small affine change gives a global
smooth change of parameter on a transverse graph of slope at most one. -/
theorem exists_smooth_stableBase_of_affine_transition
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) {e : ℝ≥0}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ (e : ℝ))
    (he : (e : ℝ) ≤ 1 / 2) {g : Eu ds → Eu du}
    (hg : ContDiff ℝ 1 g) (hLip : LipschitzWith 1 g) :
    ∃ S : Eu ds ≃ₜ Eu ds, (∀ b, S b = (A (g b, b) + v).2) ∧
      ContDiff ℝ 1 S ∧ ContDiff ℝ 1 S.symm ∧ LipschitzWith 2 S := by
  let G (b : Eu ds) : Coord du ds := (g b, b)
  let P := ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)
  let Q := P ∘L (A - ContinuousLinearMap.id ℝ (Coord du ds))
  let d (b : Eu ds) := Q (G b) + v.2
  have hId : LipschitzWith 1 (id : Eu ds → Eu ds) :=
    LipschitzWith.of_dist_le_mul fun a b => by simp
  have hG : LipschitzWith 1 G := by simpa [G] using hLip.prodMk hId
  have hQ : ‖Q‖ ≤ (e : ℝ) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans hA)
  have hd : LipschitzWith e d := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change dist (Q (G a) + v.2) (Q (G b) + v.2) ≤ _
    rw [dist_add_right, dist_eq_norm, ← map_sub]
    exact (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hQ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [← dist_eq_norm, NNReal.coe_one, one_mul] using hG.dist_le_mul a b) e.coe_nonneg))
  have hdDiff : ContDiff ℝ 1 d := (Q.contDiff.comp (hg.prodMk contDiff_id)).add contDiff_const
  let J := ContinuousLinearEquiv.refl ℝ (Eu ds)
  have hJ : ‖(J.symm : Eu ds →L[ℝ] Eu ds)‖₊ ≤ (1 : ℝ≥0) := by
    exact_mod_cast (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Eu ds))
  obtain ⟨S, hS, hSmooth, hSmoothInv, _⟩ :=
    PesinCore.exists_homeomorph_add_lipschitz J hdDiff hd hJ (by simpa using he)
  have hEq (b : Eu ds) : S b = (A (g b, b) + v).2 := by
    rw [hS]
    change b + ((A (G b)).2 - b + v.2) = (A (G b)).2 + v.2
    abel
  refine ⟨S, hEq, hSmooth, hSmoothInv, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hxy := hd.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hxy
  rw [hS x, hS y, dist_eq_norm, dist_eq_norm]
  change ‖x + d x - (y + d y)‖ ≤ 2 * ‖x - y‖
  rw [show x + d x - (y + d y) = (x - y) + (d x - d y) by abel]
  exact (norm_add_le _ _).trans (by nlinarith only [hxy, he, norm_nonneg (x - y)])

/-- Parallel affine transverse sections have equal graph derivatives in
any chart whose affine transition has norm distance less than one from the identity. -/
theorem fderiv_eq_of_parallel_affine_sections
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) {e : ℝ}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ e) (he : e < 1)
    {g h : Eu ds → Eu du} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    {a a' : Eu du} (hG : ∀ b, (A (g b, b) + v).1 = a)
    (hH : ∀ b, (A (h b, b) + v).1 = a') :
    ∀ b, fderiv ℝ g b = fderiv ℝ h b := by
  let P : Eu du →L[ℝ] Eu du :=
    ContinuousLinearMap.fst ℝ (Eu du) (Eu ds) ∘L A ∘L
      ContinuousLinearMap.inl ℝ (Eu du) (Eu ds)
  have hPdist : ‖P - ContinuousLinearMap.id ℝ (Eu du)‖ ≤ e := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hA) fun x => ?_
    change ‖(A (x, 0)).1 - x‖ ≤ e * ‖x‖
    have h := (norm_fst_le ((A - ContinuousLinearMap.id ℝ (Coord du ds)) (x, 0))).trans
      (((A - ContinuousLinearMap.id ℝ (Coord du ds)).le_opNorm (x, 0)).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
    simpa only [sub_apply, ContinuousLinearMap.id_apply, Prod.fst_sub,
      Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using h
  have hPinj : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro x hx
    have h := ((P - ContinuousLinearMap.id ℝ (Eu du)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hPdist (norm_nonneg _))
    rw [sub_apply, ContinuousLinearMap.id_apply, hx, zero_sub, norm_neg] at h
    exact norm_eq_zero.mp (le_antisymm (by nlinarith only [h, he, norm_nonneg x]) (norm_nonneg _))
  have hPr (b : Eu ds) : P (g b - h b) = a - a' := by
    change (A (g b - h b, 0)).1 = _
    have h := congrArg₂ (· - ·) (hG b) (hH b)
    rw [Prod.fst_add, Prod.fst_add, add_sub_add_right_eq_sub, ← Prod.fst_sub, ← map_sub] at h
    simpa only [Prod.mk_sub_mk, sub_self] using h
  have hDiff : (fun b => g b - h b) = fun _ => g 0 - h 0 := by
    funext b
    exact hPinj ((hPr b).trans (hPr 0).symm)
  intro b
  have hSub := ((hg.differentiable one_ne_zero b).hasFDerivAt.sub
    (hh.differentiable one_ne_zero b).hasFDerivAt).fderiv
  change fderiv ℝ (fun u => g u - h u) b = _ at hSub
  rw [hDiff] at hSub
  have hZero : fderiv ℝ (fun _ : Eu ds => g 0 - h 0) b = 0 := by simp
  rw [hZero] at hSub
  exact sub_eq_zero.mp hSub.symm

end RenormalisationCLT.Pesin.Maldonado
