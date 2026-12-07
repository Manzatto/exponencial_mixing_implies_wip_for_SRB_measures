import RenormalisationCLT.Pesin.Defs.Unstable

/-!
# Metric theory of immersed leaves: the pulled-back length distance

For a `C¹` map `f : F → M` from a normed space into a manifold whose tangent spaces carry
(Riemannian) norms, `pullEDist I f a b` is the infimum of the lengths in `M` of the curves
`f ∘ γ`, `γ` a `C¹` path from `a` to `b` in `F`.  `ImmersedLeaf.edist` is `pullEDist I L.param`.

We follow Mathlib's proof that `riemannianEDist` is an extended pseudo-distance
(`Mathlib/Geometry/Manifold/Riemannian/PathELength.lean`):
* `pullEDist_le_pathELength`, `exists_lt_of_pullEDist_lt`,
  `exists_lt_locally_constant_of_pullEDist_lt` (the gluing device);
* `pullEDist_self`, `pullEDist_comm`, `pullEDist_triangle`;
* `riemannianEDist_le_pullEDist`: lengths in `M` dominate the Riemannian distance of `M`.
-/

open Set Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

section Pull

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

/-- The length distance pulled back by `f : F → M`: the infimum of the lengths in `M` of the
curves `f ∘ γ`, `γ` a `C¹` path in `F` from `a` to `b`. -/
def pullEDist (f : F → M) (a b : F) : ℝ≥0∞ :=
  ⨅ (γ : Path a b) (_ : CMDiff 1 γ), ∫⁻ t, ‖mfderiv% (f ∘ γ) t 1‖ₑ

variable {I} {f : F → M} {x y z : F} {r : ℝ≥0∞} {a b : ℝ}

theorem pullEDist_le_pathELength (hf : ContMDiff 𝓘(ℝ, F) I 1 f) {γ : ℝ → F}
    (hγ : CMDiff[Icc a b] 1 γ) (ha : γ a = x) (hb : γ b = y) (hab : a ≤ b) :
    pullEDist I f x y ≤ pathELength I (f ∘ γ) a b := by
  let η : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.lineMap a b
  have hη : CMDiff[Icc 0 1] 1 (γ ∘ η) := by
    apply hγ.comp
    · rw [contMDiffOn_iff_contDiffOn]
      exact η.contDiff.contDiffOn
    · rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
      simp [hab]
  let g : unitInterval → F := fun t ↦ (γ ∘ η) t
  have hg : CMDiff 1 g := by
    rw [← contMDiffOn_comp_projIcc_iff]
    apply hη.congr (fun t ht ↦ ?_)
    simp only [Function.comp_apply, g, projIcc_of_mem, ht]
  let p : Path x y := by
    refine ⟨⟨g, hg.continuous⟩, ?_, ?_⟩ <;>
    simp [g, η, ContinuousAffineMap.coe_lineMap_eq, ha, hb]
  have A : pullEDist I f x y ≤ ∫⁻ t, ‖mfderiv% (f ∘ p) t 1‖ₑ := by
    rw [pullEDist]
    exact (iInf_le _ p).trans (iInf_le _ hg)
  apply A.trans_eq
  rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  have E : pathELength I ((f ∘ p) ∘ projIcc 0 1 zero_le_one) 0 1 =
      pathELength I ((f ∘ γ) ∘ η) 0 1 := by
    apply pathELength_congr (fun t ht ↦ ?_)
    simp only [Function.comp_apply, ht, projIcc_of_mem]
    rfl
  rw [E, pathELength_comp_of_monotoneOn zero_le_one _ η.differentiableOn]
  · simp [η, ContinuousAffineMap.coe_lineMap_eq]
  · have h1 : CMDiff[Icc a b] 1 (f ∘ γ) := hf.comp_contMDiffOn hγ
    simpa [η, ContinuousAffineMap.coe_lineMap_eq] using h1.mdifferentiableOn one_ne_zero
  · apply (AffineMap.lineMap_mono hab).monotoneOn

theorem exists_lt_of_pullEDist_lt (hr : pullEDist I f x y < r) :
    ∃ γ : ℝ → F, γ 0 = x ∧ γ 1 = y ∧ CMDiff[Icc 0 1] 1 γ ∧
    pathELength I (f ∘ γ) 0 1 < r := by
  simp only [pullEDist, iInf_lt_iff, exists_prop] at hr
  rcases hr with ⟨γ, γ_smooth, hγ⟩
  refine ⟨γ ∘ (projIcc 0 1 zero_le_one), by simp, by simp,
    contMDiffOn_comp_projIcc_iff.2 γ_smooth, ?_⟩
  have := lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc (I := I) (γ := f ∘ γ)
  rw [this] at hγ
  exact hγ

theorem exists_lt_locally_constant_of_pullEDist_lt (hf : ContMDiff 𝓘(ℝ, F) I 1 f)
    (hr : pullEDist I f x y < r) (hab : a < b) :
    ∃ γ : ℝ → F, γ a = x ∧ γ b = y ∧ CMDiff 1 γ ∧
    pathELength I (f ∘ γ) a b < r ∧ γ =ᶠ[𝓝 a] (fun _ ↦ x) ∧ γ =ᶠ[𝓝 b] (fun _ ↦ y) := by
  rcases exists_lt_of_pullEDist_lt hr with ⟨γ, hγx, hγy, γ_smooth, hγ⟩
  rcases exists_between hab with ⟨a', haa', ha'b⟩
  rcases exists_between ha'b with ⟨b', ha'b', hb'b⟩
  let η (t : ℝ) : ℝ := Real.smoothTransition ((b' - a')⁻¹ * (t - a'))
  have A (t) (ht : t < a') : η t = 0 := by
    simp only [η, Real.smoothTransition.zero_iff_nonpos]
    apply mul_nonpos_of_nonneg_of_nonpos
    · simpa using ha'b'.le
    · linarith
  have A' (t) (ht : t < a') : (γ ∘ η) t = x := by simp [A t ht, hγx]
  have B (t) (ht : b' < t) : η t = 1 := by
    simp only [η, Real.smoothTransition.eq_one_iff_one_le, inv_mul_eq_div]
    rw [one_le_div₀] <;> linarith
  have B' (t) (ht : b' < t) : (γ ∘ η) t = y := by simp [B t ht, hγy]
  refine ⟨γ ∘ η, A' _ haa', B' _ hb'b, ?_, ?_, ?_, ?_⟩
  · rw [← contMDiffOn_univ]
    apply γ_smooth.comp
    · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      fun_prop
    · intro t ht
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · convert hγ using 1
    rw [← A a haa', ← B b hb'b]
    change pathELength I ((f ∘ γ) ∘ η) a b = _
    apply pathELength_comp_of_monotoneOn hab.le
    · apply Monotone.monotoneOn
      apply Real.smoothTransition.monotone.comp
      intro t u htu
      dsimp only
      gcongr
    · simp only [η]
      apply (ContDiff.contDiffOn _).differentiableOn one_ne_zero
      fun_prop
    · rw [A a haa', B b hb'b]
      exact (hf.comp_contMDiffOn γ_smooth).mdifferentiableOn one_ne_zero
  · filter_upwards [Iio_mem_nhds haa'] with t ht using A' t ht
  · filter_upwards [Ioi_mem_nhds hb'b] with t ht using B' t ht

theorem pullEDist_self (hf : ContMDiff 𝓘(ℝ, F) I 1 f) : pullEDist I f x x = 0 := by
  apply le_antisymm _ bot_le
  exact (pullEDist_le_pathELength hf (γ := fun (_ : ℝ) ↦ x) (a := 0) (b := 0)
    contMDiffOn_const rfl rfl le_rfl).trans_eq (by simp)

theorem pullEDist_comm (hf : ContMDiff 𝓘(ℝ, F) I 1 f) : pullEDist I f x y = pullEDist I f y x := by
  suffices H : ∀ x y, pullEDist I f y x ≤ pullEDist I f x y from le_antisymm (H y x) (H x y)
  intro x y
  apply le_of_forall_gt (fun r hr ↦ ?_)
  rcases exists_lt_locally_constant_of_pullEDist_lt hf hr zero_lt_one
    with ⟨γ, γ0, γ1, γ_smooth, hγ, -⟩
  let η : ℝ → ℝ := fun t ↦ -t
  have h_smooth : CMDiff 1 (γ ∘ η) := by
    apply γ_smooth.comp ?_
    simp only [contMDiff_iff_contDiff]
    fun_prop
  have : pullEDist I f y x ≤ pathELength I (f ∘ (γ ∘ η)) (η 1) (η 0) := by
    apply pullEDist_le_pathELength hf h_smooth.contMDiffOn <;> simp [η, γ0, γ1]
  change pullEDist I f y x ≤ pathELength I ((f ∘ γ) ∘ η) (η 1) (η 0) at this
  rw [← pathELength_comp_of_antitoneOn zero_le_one] at this; rotate_left
  · exact monotone_id.neg.antitoneOn _
  · exact differentiableOn_neg _
  · exact (hf.comp_contMDiffOn h_smooth.contMDiffOn).mdifferentiableOn one_ne_zero
  apply this.trans_lt
  convert hγ
  ext t
  simp [η]

theorem pullEDist_triangle (hf : ContMDiff 𝓘(ℝ, F) I 1 f) :
    pullEDist I f x z ≤ pullEDist I f x y + pullEDist I f y z := by
  apply le_of_forall_gt (fun r hr ↦ ?_)
  rcases ENNReal.exists_add_lt_of_add_lt hr with ⟨u, hu, v, hv, huv⟩
  rcases exists_lt_locally_constant_of_pullEDist_lt hf hu zero_lt_one with
    ⟨γ₁, hγ₁0, hγ₁1, hγ₁_smooth, hγ₁, -, hγ₁_const⟩
  rcases exists_lt_locally_constant_of_pullEDist_lt hf hv one_lt_two with
    ⟨γ₂, hγ₂1, hγ₂2, hγ₂_smooth, hγ₂, hγ₂_const, -⟩
  let γ := piecewise (Iic 1) γ₁ γ₂
  have : pullEDist I f x z ≤ pathELength I (f ∘ γ) 0 2 := by
    apply pullEDist_le_pathELength hf
    · apply ContMDiff.contMDiffOn
      exact ContMDiff.piecewise_Iic hγ₁_smooth hγ₂_smooth (hγ₁_const.trans hγ₂_const.symm)
    · simp [γ, hγ₁0]
    · simp [γ, hγ₂2]
    · exact zero_le_two
  apply this.trans_lt (lt_trans ?_ huv)
  rw [← pathELength_add zero_le_one one_le_two]
  gcongr
  · convert hγ₁ using 1
    apply pathELength_congr
    intro t ht
    simp [γ, ht.2]
  · convert hγ₂ using 1
    apply pathELength_congr_Ioo
    intro t ht
    simp [γ, ht.1]

/-- Lengths in `M` dominate the Riemannian distance of `M`. -/
theorem riemannianEDist_le_pullEDist (hf : ContMDiff 𝓘(ℝ, F) I 1 f) (x y : F) :
    riemannianEDist I (f x) (f y) ≤ pullEDist I f x y := by
  rw [pullEDist]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let η : Path (f x) (f y) := γ.map hf.continuous
  have smoothη : CMDiff 1 η := hf.comp hγ
  calc riemannianEDist I (f x) (f y) ≤ ∫⁻ t, ‖mfderiv% η t 1‖ₑ := by
        rw [riemannianEDist]
        exact (iInf_le _ η).trans (iInf_le _ smoothη)
    _ = _ := rfl

/-! ## Comparison with the norm of the parameter space -/

/-- **Upper bound.** If `‖D f‖ ≤ K` on a convex set `s`, then `pullEDist f x y ≤ K ‖y - x‖`
for `x, y ∈ s` (length of the image of the segment). -/
theorem pullEDist_le_of_convex (hf : ContMDiff 𝓘(ℝ, F) I 1 f) {K : ℝ} {s : Set F}
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hK : ∀ p ∈ s, ∀ w : F, ‖mfderiv 𝓘(ℝ, F) I f p w‖ ≤ K * ‖w‖) :
    pullEDist I f x y ≤ ENNReal.ofReal (K * ‖y - x‖) := by
  let γ : ℝ →ᴬ[ℝ] F := ContinuousAffineMap.lineMap x y
  have hγs : CMDiff[Icc 0 1] 1 (γ : ℝ → F) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact γ.contDiff.contDiffOn
  refine (pullEDist_le_pathELength hf hγs (by simp [γ, ContinuousAffineMap.coe_lineMap_eq])
    (by simp [γ, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I (f ∘ γ) t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (K * ‖y - x‖) := by
        refine setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
        have hγt : γ t ∈ s := by
          apply hs.segment_subset hx hy
          rw [segment_eq_image_lineMap]
          exact ⟨t, ht, by simp [γ, ContinuousAffineMap.coe_lineMap_eq]⟩
        have hd : mfderiv 𝓘(ℝ, ℝ) I (f ∘ γ) t =
            (mfderiv 𝓘(ℝ, F) I f (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t) :=
          mfderiv_comp t (hf.mdifferentiableAt one_ne_zero)
            (γ.contDiff.differentiable one_ne_zero t).mdifferentiableAt
        have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t 1 = y - x := by
          rw [mfderiv_eq_fderiv]
          change fderiv ℝ (ContinuousAffineMap.lineMap (R := ℝ) x y : ℝ → F) t 1 = y - x
          simp
        rw [hd, ContinuousLinearMap.comp_apply, h1, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hK _ hγt _)
    _ = ENNReal.ofReal (K * ‖y - x‖) := by simp [Real.volume_Icc]

/-- **Lower bound.** If `k ‖w‖ ≤ ‖D_p f w‖` on the ball `B(c, R)` (`k ≥ 0`), then
`k · min (‖y - x‖, R - d(x, c)) ≤ pullEDist f x y`: a curve from `x` either stays in the ball,
and then has length `≥ k ‖y - x‖`, or leaves it, and then has length `≥ k (R - d(x,c))`. -/
theorem le_pullEDist_of_ball (hf : ContMDiff 𝓘(ℝ, F) I 1 f) {k R : ℝ} (hk : 0 ≤ k) {c : F}
    (hk' : ∀ p ∈ Metric.ball c R, ∀ w : F, k * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, F) I f p w‖) (x y : F) :
    ENNReal.ofReal (k * min ‖y - x‖ (R - dist x c)) ≤ pullEDist I f x y := by
  rw [pullEDist]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let e : ℝ → F := γ ∘ projIcc 0 1 zero_le_one
  have D : ContDiffOn ℝ 1 e (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (hγ.comp_contMDiffOn contMDiffOn_projIcc)
  have he0 : e 0 = x := by simp [e]
  have he1 : e 1 = y := by simp [e]
  rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  change _ ≤ pathELength I (f ∘ e) 0 1
  have P : ∀ s ∈ Icc (0 : ℝ) 1, (∀ t ∈ Ioo 0 s, e t ∈ Metric.ball c R) →
      ENNReal.ofReal k * ‖e s - e 0‖ₑ ≤ pathELength I (f ∘ e) 0 1 := by
    intro s hs hin
    have Ds : ContDiffOn ℝ 1 e (Icc 0 s) := D.mono (Icc_subset_Icc le_rfl hs.2)
    calc ENNReal.ofReal k * ‖e s - e 0‖ₑ
        ≤ ENNReal.ofReal k * ∫⁻ t in Icc 0 s, ‖derivWithin e (Icc 0 s) t‖ₑ := by
          gcongr
          exact eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc Ds hs.1
      _ = ∫⁻ t in Ioo 0 s, ENNReal.ofReal k * ‖derivWithin e (Icc 0 s) t‖ₑ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_Ioo_eq_restrict_Icc]
      _ ≤ ∫⁻ t in Ioo 0 s, ‖mfderiv 𝓘(ℝ, ℝ) I (f ∘ e) t 1‖ₑ := by
          refine setLIntegral_mono' measurableSet_Ioo (fun t ht => ?_)
          have hn : Icc 0 s ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
          have hn1 : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.trans_le hs.2)
          have hdiff : DifferentiableAt ℝ e t :=
            (D.differentiableOn one_ne_zero t (mem_of_mem_nhds hn1)).differentiableAt hn1
          rw [derivWithin_of_mem_nhds hn]
          have hd : mfderiv 𝓘(ℝ, ℝ) I (f ∘ e) t =
              (mfderiv 𝓘(ℝ, F) I f (e t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) e t) :=
            mfderiv_comp t (hf.mdifferentiableAt one_ne_zero) hdiff.mdifferentiableAt
          have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) e t 1 = deriv e t := by
            rw [mfderiv_eq_fderiv]; rfl
          rw [hd, ContinuousLinearMap.comp_apply, h1, ← ofReal_norm,
            ← ofReal_norm, ← ENNReal.ofReal_mul hk]
          exact ENNReal.ofReal_le_ofReal (hk' _ (hin t ht) _)
      _ = pathELength I (f ∘ e) 0 s := pathELength_eq_lintegral_mfderiv_Ioo.symm
      _ ≤ pathELength I (f ∘ e) 0 1 := pathELength_mono le_rfl hs.2
  have fin : ∀ s : ℝ, min ‖y - x‖ (R - dist x c) ≤ ‖e s - e 0‖ →
      ENNReal.ofReal k * ‖e s - e 0‖ₑ ≤ pathELength I (f ∘ e) 0 1 →
      ENNReal.ofReal (k * min ‖y - x‖ (R - dist x c)) ≤ pathELength I (f ∘ e) 0 1 := by
    intro s hle h
    refine le_trans ?_ h
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hk]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle hk)
  by_cases hS : ∃ t ∈ Icc (0 : ℝ) 1, R ≤ dist (e t) c
  · let S : Set ℝ := Icc 0 1 ∩ e ⁻¹' {p | R ≤ dist p c}
    have hSc : IsClosed S := D.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have hne : S.Nonempty := by
      obtain ⟨t, ht, ht'⟩ := hS
      exact ⟨t, ht, ht'⟩
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    have hs : sInf S ∈ S := hSc.csInf_mem hne hbdd
    have hin : ∀ t ∈ Ioo 0 (sInf S), e t ∈ Metric.ball c R := by
      intro t ht
      by_contra h
      have : t ∈ S := ⟨⟨ht.1.le, ht.2.le.trans hs.1.2⟩, by
        simpa [Metric.mem_ball, not_lt] using h⟩
      exact (csInf_le hbdd this).not_gt ht.2
    refine fin _ ?_ (P _ hs.1 hin)
    refine (min_le_right _ _).trans ?_
    have h2 : R ≤ dist (e (sInf S)) c := hs.2
    have h3 := dist_triangle (e (sInf S)) x c
    rw [he0, ← dist_eq_norm]
    linarith
  · push Not at hS
    refine fin 1 ?_ (P 1 ⟨zero_le_one, le_rfl⟩
      (fun t ht => Metric.mem_ball.2 (hS t ⟨ht.1.le, ht.2.le⟩)))
    rw [he0, he1]
    exact min_le_left _ _

end Pull

/-! ## Immersed leaves -/

namespace ImmersedLeaf

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  {β : ℝ} (L : ImmersedLeaf I M β)

theorem edist_eq_pullEDist (a b : EuclideanSpace ℝ (Fin L.dim)) :
    L.edist a b = pullEDist I L.param a b := rfl

omit [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
theorem contMDiff_param : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I 1 L.param :=
  L.holder.1

theorem edist_self (a : EuclideanSpace ℝ (Fin L.dim)) : L.edist a a = 0 :=
  pullEDist_self L.contMDiff_param

theorem edist_comm (a b : EuclideanSpace ℝ (Fin L.dim)) : L.edist a b = L.edist b a :=
  pullEDist_comm L.contMDiff_param

theorem edist_triangle (a b c : EuclideanSpace ℝ (Fin L.dim)) :
    L.edist a c ≤ L.edist a b + L.edist b c :=
  pullEDist_triangle L.contMDiff_param

/-- The intrinsic extended pseudo-distance of the leaf, as a `PseudoEMetricSpace` structure on the
parameter space (not an instance: the parameter space already carries its Euclidean metric). -/
@[reducible] def pseudoEMetricSpace : PseudoEMetricSpace (EuclideanSpace ℝ (Fin L.dim)) where
  edist := L.edist
  edist_self := L.edist_self
  edist_comm := L.edist_comm
  edist_triangle := L.edist_triangle

/-- Lengths in `M` dominate the Riemannian distance: `d_M(param a, param b) ≤ d_L(a, b)`. -/
theorem riemannianEDist_param_le (a b : EuclideanSpace ℝ (Fin L.dim)) :
    riemannianEDist I (L.param a) (L.param b) ≤ L.edist a b :=
  riemannianEDist_le_pullEDist L.contMDiff_param a b

theorem edist_param_le [IsRiemannianManifold I M] (a b : EuclideanSpace ℝ (Fin L.dim)) :
    EDist.edist (L.param a) (L.param b) ≤ L.edist a b := by
  rw [IsRiemannianManifold.out (I := I)]
  exact L.riemannianEDist_param_le a b

theorem ofReal_dist_param_le [IsRiemannianManifold I M] (a b : EuclideanSpace ℝ (Fin L.dim)) :
    ENNReal.ofReal (dist (L.param a) (L.param b)) ≤ L.edist a b := by
  rw [← edist_dist]; exact L.edist_param_le a b

theorem dist_param_le [IsRiemannianManifold I M] {a b : EuclideanSpace ℝ (Fin L.dim)}
    (h : L.edist a b ≠ ⊤) : dist (L.param a) (L.param b) ≤ (L.edist a b).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).1 (L.ofReal_dist_param_le a b)

/-- Upper comparison with the parameter norm, on a convex set where `‖D param‖ ≤ K`. -/
theorem edist_le_of_convex {K : ℝ} {s : Set (EuclideanSpace ℝ (Fin L.dim))} (hs : Convex ℝ s)
    (hK : ∀ p ∈ s, ∀ w : EuclideanSpace ℝ (Fin L.dim), ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖ ≤ K * ‖w‖)
    {a b : EuclideanSpace ℝ (Fin L.dim)} (ha : a ∈ s) (hb : b ∈ s) :
    L.edist a b ≤ ENNReal.ofReal (K * ‖b - a‖) :=
  pullEDist_le_of_convex L.contMDiff_param hs ha hb hK

/-- Lower comparison with the parameter norm: if the induced metric is `≥ k ‖·‖` on `B(c, R)`,
then `k · min (‖b - a‖, R - ‖a - c‖) ≤ d_L(a, b)`. -/
theorem le_edist_of_ball {k R : ℝ} (hk : 0 ≤ k) {c : EuclideanSpace ℝ (Fin L.dim)}
    (hk' : ∀ p ∈ Metric.ball c R, ∀ w : EuclideanSpace ℝ (Fin L.dim),
      k * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖)
    (a b : EuclideanSpace ℝ (Fin L.dim)) :
    ENNReal.ofReal (k * min ‖b - a‖ (R - dist a c)) ≤ L.edist a b :=
  le_pullEDist_of_ball L.contMDiff_param hk hk' a b

section Lower

variable {k R : ℝ} {c : EuclideanSpace ℝ (Fin L.dim)}

theorem norm_sub_lt_of_edist_lt (hk : 0 < k)
    (hk' : ∀ p ∈ Metric.ball c R, ∀ w : EuclideanSpace ℝ (Fin L.dim),
      k * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖)
    {a b : EuclideanSpace ℝ (Fin L.dim)} {r : ℝ} (hr : r ≤ k * (R - dist a c))
    (hab : L.edist a b < ENNReal.ofReal r) : ‖b - a‖ < r / k := by
  have h := (L.le_edist_of_ball hk.le hk' a b).trans_lt hab
  have h' := ((ENNReal.ofReal_lt_ofReal_iff').1 h).1
  rw [lt_div_iff₀ hk]
  by_contra hcon
  push Not at hcon
  rw [mul_min_of_nonneg _ _ hk.le] at h'
  have := le_min (by linarith : r ≤ k * ‖b - a‖) hr
  linarith

theorem norm_sub_le_of_edist_le (hk : 0 < k)
    (hk' : ∀ p ∈ Metric.ball c R, ∀ w : EuclideanSpace ℝ (Fin L.dim),
      k * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖)
    {a b : EuclideanSpace ℝ (Fin L.dim)} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < k * (R - dist a c))
    (hab : L.edist a b ≤ ENNReal.ofReal r) : ‖b - a‖ ≤ r / k := by
  have h := (L.le_edist_of_ball hk.le hk' a b).trans hab
  have h' := (ENNReal.ofReal_le_ofReal_iff hr0).1 h
  rw [le_div_iff₀ hk]
  by_contra hcon
  push Not at hcon
  rw [mul_min_of_nonneg _ _ hk.le] at h'
  have := lt_min (by linarith : r < k * ‖b - a‖) hr
  linarith

/-- Small intrinsic balls lie in the image of parameter balls: `W^u_r(x) ⊆ param (B(0, r/k))`
when the induced metric is `≥ k ‖·‖` on `B(0, R)` and `r ≤ k R`. -/
theorem ball_subset_image_ball (hk : 0 < k)
    (hk' : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin L.dim)) R, ∀ w : EuclideanSpace ℝ (Fin L.dim),
      k * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖)
    {r : ℝ} (hr : r ≤ k * R) :
    L.ball r ⊆ L.param '' Metric.ball 0 (r / k) := by
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have := L.norm_sub_lt_of_edist_lt hk hk' (a := 0) (by simpa using hr) hb
  simpa using this

theorem closedBallParam_subset (hk : 0 < k)
    (hk' : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin L.dim)) R, ∀ w : EuclideanSpace ℝ (Fin L.dim),
      k * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < k * R) :
    L.closedBallParam r ⊆ Metric.closedBall 0 (r / k) := by
  intro b hb
  rw [Metric.mem_closedBall, dist_eq_norm]
  have := L.norm_sub_le_of_edist_le hk hk' (a := 0) hr0 (by simpa using hr) hb
  simpa using this

/-- **Small closed intrinsic balls are compact.** -/
theorem isCompact_closedBallParam (hk : 0 < k) {K : ℝ}
    (hk' : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin L.dim)) R, ∀ w : EuclideanSpace ℝ (Fin L.dim),
      k * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖)
    (hK : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin L.dim)) R, ∀ w : EuclideanSpace ℝ (Fin L.dim),
      ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖ ≤ K * ‖w‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < k * R) :
    IsCompact (L.closedBallParam r) := by
  set B := Metric.ball (0 : EuclideanSpace ℝ (Fin L.dim)) R
  have hfin : ∀ b ∈ B, L.edist 0 b ≠ ⊤ := fun b hb =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (L.edist_le_of_convex (convex_ball _ _) hK (Metric.mem_ball_self ((Metric.nonempty_ball.1
        ⟨b, hb⟩))) hb)
  let g : EuclideanSpace ℝ (Fin L.dim) → ℝ := fun b => (L.edist 0 b).toReal
  have hlip : LipschitzOnWith (Real.toNNReal K) g B := by
    refine LipschitzOnWith.of_le_add_mul' K fun b hb b' hb' => ?_
    have h1 : L.edist 0 b ≤ L.edist 0 b' + ENNReal.ofReal (K * ‖b - b'‖) :=
      (L.edist_triangle 0 b' b).trans (add_le_add le_rfl
        (L.edist_le_of_convex (convex_ball _ _) hK hb' hb))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin b' hb', ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (hfin b' hb') ENNReal.ofReal_ne_top] at h2
    have hK0 : 0 ≤ K * ‖b - b'‖ ∨ K * ‖b - b'‖ < 0 := le_or_gt _ _
    rcases hK0 with h | h
    · rw [ENNReal.toReal_ofReal h] at h2
      simpa [g, dist_eq_norm] using h2
    · exact absurd ((norm_nonneg _).trans (hK b hb (b - b'))) (not_le.2 h)
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin L.dim)) (r / k) ⊆ B := by
    apply Metric.closedBall_subset_ball
    rw [div_lt_iff₀ hk]; linarith
  have heq : L.closedBallParam r =
      Metric.closedBall 0 (r / k) ∩ g ⁻¹' Iic r := by
    ext b
    constructor
    · intro hb
      exact ⟨L.closedBallParam_subset hk hk' hr0 hr hb, ENNReal.toReal_le_of_le_ofReal hr0 hb⟩
    · rintro ⟨hb, hb'⟩
      change L.edist 0 b ≤ ENNReal.ofReal r
      rw [← ENNReal.ofReal_toReal (hfin b (hsub hb))]
      exact ENNReal.ofReal_le_ofReal hb'
  rw [heq]
  refine (isCompact_closedBall _ _).of_isClosed_subset ?_ inter_subset_left
  exact (hlip.continuousOn.mono hsub).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
    isClosed_Iic

/-- **`W^u_r(x)` is an embedded disc** (`IsEmbeddedDisc`, Theorem 5.4 (ii)) as soon as on some
parameter ball `B(0, R)` the induced metric is comparable to the Euclidean one,
`k ‖w‖ ≤ ‖D param w‖ ≤ K ‖w‖`, and `0 ≤ r < k R`. -/
theorem isEmbeddedDisc_of_bounds (hk : 0 < k) {K : ℝ}
    (hk' : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin L.dim)) R, ∀ w : EuclideanSpace ℝ (Fin L.dim),
      k * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖)
    (hK : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin L.dim)) R, ∀ w : EuclideanSpace ℝ (Fin L.dim),
      ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L.dim)) I L.param p w‖ ≤ K * ‖w‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < k * R) :
    L.IsEmbeddedDisc r := by
  have hc := L.isCompact_closedBallParam hk hk' hK hr0 hr
  refine ⟨hc, ?_⟩
  have := isCompact_iff_compactSpace.mp hc
  have hcont : Continuous ((L.closedBallParam r).domRestrict L.param) :=
    L.contMDiff_param.continuous.comp continuous_subtype_val
  exact (hcont.isClosedEmbedding (L.injective.comp Subtype.val_injective)).isEmbedding

end Lower

end ImmersedLeaf

end RenormalisationCLT.Pesin
