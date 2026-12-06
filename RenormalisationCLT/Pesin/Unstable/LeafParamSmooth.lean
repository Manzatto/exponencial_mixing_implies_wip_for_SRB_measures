import RenormalisationCLT.Pesin.Unstable.TemperedLeafAssembly
import RenormalisationCLT.Pesin.Unstable.AffineChartSmooth
import RenormalisationCLT.Pesin.Defs.Regularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Differentiability of the backward maps in unstable coordinates. -/

open Set Filter Topology Metric Manifold
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.PesinUnstable

open PesinCore DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [FiniteDimensional ℝ U]
  {sys : DominatedSystem U S}

/-- One backward step in unstable coordinates is C¹ with invertible derivative. -/
theorem smooth_pre (r : sys.Rate) (hC : ∀ n, ContDiff ℝ 1 (sys.h n))
    (hθ : sys.theta < 1) (n : ℤ) (u : U) :
    ∃ e : U ≃L[ℝ] U, HasFDerivAt (pre r n) (e : U →L[ℝ] U) u ∧
      ContDiffAt ℝ 1 (pre r n) u := by
  let f (w : U) := (sys.F n (gpt r n w)).1
  have hRight (w : U) : f (pre r n w) = w := congrArg Prod.fst (F_gpt_pre r n w)
  have hLeft (w : U) : pre r n (f w) = w := by
    obtain ⟨v, rfl⟩ := pre_surjective r n w
    rw [hRight v]
  let v := pre r n u
  have hv : f v = u := hRight u
  let L := fderiv ℝ (graphMap r n) v
  let D := fderiv ℝ (sys.h n) (gpt r n v)
  have huC : ContDiff ℝ 1 (graphMap r n) := contDiff_graphMap r hC hθ n
  have hg : ContDiff ℝ 1 (gpt r n) := contDiff_id.prodMk huC
  have hf : ContDiffAt ℝ 1 f v := by
    have hF : ContDiff ℝ 1 (sys.F n) := by
      rw [F_eq]
      exact (sys.J n).contDiff.add (hC n)
    exact (hF.contDiffAt.comp v hg.contDiffAt).fst
  have hD : HasFDerivAt f (sys.blockM n D L) v := by
    have hGraph : HasFDerivAt (gpt r n) ((ContinuousLinearMap.id ℝ U).prod L) v :=
      (hasFDerivAt_id v).prodMk ((huC.differentiable one_ne_zero v).hasFDerivAt)
    have hF := hasFDerivAt_F ((hC n).differentiable one_ne_zero (gpt r n v))
    exact (ContinuousLinearMap.fst ℝ U S).hasFDerivAt.comp v (hF.comp v hGraph)
  obtain ⟨e, he⟩ := exists_equiv_blockM r (norm_fderiv_h_le n _) (norm_fderiv_graphMap_le r n v)
  have hDe : HasFDerivAt f (e : U →L[ℝ] U) v := he ▸ hD
  have hStrict := hf.hasStrictFDerivAt hDe one_ne_zero
  have hEq := hStrict.localInverse_unique (Filter.Eventually.of_forall hLeft)
  have hInv := hf.to_localInverse hDe one_ne_zero
  have hInv' : ContDiffAt ℝ 1 (pre r n) (f v) := hInv.congr_of_eventuallyEq hEq
  have hFD := (hStrict.to_local_left_inverse (Filter.Eventually.of_forall hLeft)).hasFDerivAt
  exact ⟨e.symm, hv ▸ hFD, hv ▸ hInv'⟩

/-- Finite backward segments are C¹ local diffeomorphisms in the unstable coordinates. -/
theorem smooth_preIter (r : sys.Rate) (hC : ∀ n, ContDiff ℝ 1 (sys.h n))
    (hθ : sys.theta < 1) (n : ℕ) (u : U) :
    ∃ e : U ≃L[ℝ] U, HasFDerivAt (preIter r n) (e : U →L[ℝ] U) u ∧
      ContDiffAt ℝ 1 (preIter r n) u := by
  induction n with
  | zero => exact ⟨ContinuousLinearEquiv.refl ℝ U, hasFDerivAt_id u, contDiff_id.contDiffAt⟩
  | succ n ih =>
    obtain ⟨e, he, hC₁⟩ := ih
    obtain ⟨e', he', hC₂⟩ := smooth_pre r hC hθ (-((n : ℤ) + 1)) (preIter r n u)
    exact ⟨e.trans e', he'.comp u he, hC₂.comp u hC₁⟩

/-- The graph-coordinate map along a finite backward segment is an immersion. -/
theorem smooth_graph_preIter (r : sys.Rate) (hC : ∀ n, ContDiff ℝ 1 (sys.h n))
    (hθ : sys.theta < 1) (k : ℕ) (u : U) :
    let g := gpt r (-(k : ℤ)) ∘ preIter r k
    ContDiffAt ℝ 1 g u ∧ Function.Injective (fderiv ℝ g u) := by
  dsimp only
  obtain ⟨e, he, hpre⟩ := smooth_preIter r hC hθ k u
  have h := contDiff_graphMap r hC hθ (-(k : ℤ))
  have hg : ContDiff ℝ 1 (gpt r (-(k : ℤ))) := contDiff_id.prodMk h
  have hG := (hasFDerivAt_id (preIter r k u)).prodMk
    ((h.differentiable one_ne_zero (preIter r k u)).hasFDerivAt)
  refine ⟨hg.contDiffAt.comp u hpre, ?_⟩
  change Function.Injective (fderiv ℝ ((fun w => (id w, graphMap r (-(k : ℤ)) w)) ∘ preIter r k) u)
  rw [(hG.comp u he).fderiv]
  exact fun _ _ hEq => e.injective (congrArg Prod.fst hEq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem injective_mfderiv_iterate (F : M ≃ₘ^1⟮I, I⟯ M) (k : ℕ) (x : M) :
    Function.Injective (mfderiv I I (⇑F)^[k] x) := by
  have hLeft : (⇑F.symm)^[k] ∘ (⇑F)^[k] = (id : M → M) :=
    funext (F.left_inv.iterate k)
  have h := mfderiv_comp x ((F.symm.contMDiff.iterate k).mdifferentiableAt one_ne_zero)
    ((F.contMDiff.iterate k).mdifferentiableAt one_ne_zero)
  rw [hLeft, mfderiv_id] at h
  have hi : Function.LeftInverse (mfderiv I I (⇑F.symm)^[k] ((⇑F)^[k] x))
      (mfderiv I I (⇑F)^[k] x) :=
    fun z => congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x => A z) h.symm
  exact hi.injective

/-- An unstable leaf assembled in affine charts is a C¹ immersion. -/
theorem leafParamOnRadii_contMDiff_immersion (r : sys.Rate)
    (hC : ∀ n, ContDiff ℝ 1 (sys.h n)) (hθ : sys.theta < 1)
    (F : M ≃ₘ^1⟮I, I⟯ M) {Φ : ℤ → U × S → M} {ρ : ℕ → ℝ} {η : ℝ}
    (hs : ∀ k, Real.exp (-η) * ρ k ≤ ρ (k + 1))
    (hR : RealizesOnBackwardRadii r F.toEquiv Φ ρ)
    (hη : η < r.γ) (hρ : 0 < ρ 0)
    (hΦ : ∀ k : ℕ, ∃ (c x : M) (L : (U × S) ≃L[ℝ] E),
      Φ (-(k : ℤ)) = Charts.affineChart I c x L ∧
      ball 0 (ρ k) ⊆ (Charts.affineChart I c x L).source) :
    ContMDiff 𝓘(ℝ, U) I 1 (leafParamOnRadii r F.toEquiv Φ ρ) ∧
      ∀ u, Function.Injective (mfderiv 𝓘(ℝ, U) I (leafParamOnRadii r F.toEquiv Φ ρ) u) := by
  have hLocal (u : U) :
      ContMDiffAt 𝓘(ℝ, U) I 1 (leafParamOnRadii r F.toEquiv Φ ρ) u ∧
        Function.Injective (mfderiv 𝓘(ℝ, U) I (leafParamOnRadii r F.toEquiv Φ ρ) u) := by
    obtain ⟨k, _, hk⟩ := exists_preIter_lt_radius_from hs hη hρ u 0
    obtain ⟨c, x, L, hEq, hSource⟩ := hΦ k
    let g := gpt r (-(k : ℤ)) ∘ preIter r k
    let φ := Charts.affineChart I c x L
    have hφ : g u ∈ φ.source := hSource (by
      rw [mem_ball_zero_iff]
      change ‖gpt r (-(k : ℤ)) (preIter r k u)‖ < ρ k
      rwa [norm_gpt])
    obtain ⟨hg, hgi⟩ := smooth_graph_preIter r hC hθ k u
    have hgM : ContMDiffAt 𝓘(ℝ, U) 𝓘(ℝ, U × S) 1 g u := contMDiffAt_iff_contDiffAt.mpr hg
    have hgiM : Function.Injective (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, U × S) g u) := by
      rw [mfderiv_eq_fderiv]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g u)).symm.injective.comp
        (hgi.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).injective)
    have hφM := (Charts.contMDiffAt_affineChart hφ).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    have hφg := hφM.comp u hgM
    have hF := (F.contMDiff.iterate k).contMDiffAt (x := φ (g u))
    have hnear := leafParamOnRadii_eventuallyEq_term hs hR hη.le hk
    have hterm : term r F.toEquiv Φ k = (⇑F)^[k] ∘ (φ ∘ g) := by
      funext v
      change F.toEquiv^[k] (Φ (-(k : ℤ)) (g v)) = F.toEquiv^[k] (φ (g v))
      rw [hEq]
    rw [hterm] at hnear
    refine ⟨(hF.comp u hφg).congr_of_eventuallyEq hnear, ?_⟩
    rw [hnear.mfderiv_eq, mfderiv_comp u (hF.mdifferentiableAt one_ne_zero)
      (hφg.mdifferentiableAt one_ne_zero),
      mfderiv_comp u (hφM.mdifferentiableAt one_ne_zero) (hgM.mdifferentiableAt one_ne_zero)]
    exact (injective_mfderiv_iterate F k _).comp
      ((Charts.injective_mfderiv_affineChart hφ).comp hgiM)
  exact ⟨fun u => (hLocal u).1, fun u => (hLocal u).2⟩

end RenormalisationCLT.PesinUnstable
