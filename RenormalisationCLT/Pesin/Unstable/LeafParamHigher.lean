import RenormalisationCLT.Pesin.Unstable.LeafParamSmooth

/-! Higher differentiability of the existing assembled unstable parametrization. -/

open Set Filter Topology Metric Manifold
open scoped ContDiff Manifold

namespace RenormalisationCLT.PesinUnstable

open PesinCore DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [FiniteDimensional ℝ U]
  {sys : DominatedSystem U S}

/-- Higher derivatives of the backward graph-coordinate step follow from
the same local inverse as in the first-order argument. -/
theorem contDiff_pre_of_contDiff_graph {k : ℕ} (hk : 1 ≤ k) (r : sys.Rate) (n : ℤ)
    (hC : ContDiff ℝ k (sys.h n)) (hG : ContDiff ℝ k (graphMap r n)) :
    ContDiff ℝ k (pre r n) := by
  refine contDiff_iff_contDiffAt.mpr fun u => ?_
  let f (w : U) := (sys.F n (gpt r n w)).1
  have hRight (w : U) : f (pre r n w) = w := congrArg Prod.fst (F_gpt_pre r n w)
  have hLeft (w : U) : pre r n (f w) = w := by
    obtain ⟨v, rfl⟩ := pre_surjective r n w
    rw [hRight v]
  let v := pre r n u
  have hv : f v = u := hRight u
  let L := fderiv ℝ (graphMap r n) v
  let D := fderiv ℝ (sys.h n) (gpt r n v)
  have hk₀ : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le hk))
  have hg : ContDiff ℝ k (gpt r n) := contDiff_id.prodMk hG
  have hf : ContDiffAt ℝ k f v := by
    have hF : ContDiff ℝ k (sys.F n) := by
      rw [F_eq]
      exact (sys.J n).contDiff.add hC
    exact (hF.contDiffAt.comp v hg.contDiffAt).fst
  have hD : HasFDerivAt f (sys.blockM n D L) v := by
    have hGraph : HasFDerivAt (gpt r n) ((ContinuousLinearMap.id ℝ U).prod L) v :=
      (hasFDerivAt_id v).prodMk ((hG.differentiable hk₀ v).hasFDerivAt)
    have hF := hasFDerivAt_F (hC.differentiable hk₀ (gpt r n v))
    exact (ContinuousLinearMap.fst ℝ U S).hasFDerivAt.comp v (hF.comp v hGraph)
  have hL : ‖L‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ (graphMap_lipschitz r n)
  obtain ⟨e, he⟩ := exists_equiv_blockM r (norm_fderiv_h_le n _) hL
  have hDe : HasFDerivAt f (e : U →L[ℝ] U) v := he ▸ hD
  have hStrict := hf.hasStrictFDerivAt hDe hk₀
  have hEq := hStrict.localInverse_unique (Filter.Eventually.of_forall hLeft)
  exact hv ▸ (hf.to_localInverse hDe hk₀).congr_of_eventuallyEq hEq

/-- Finite backward segments preserve the differentiability order. -/
theorem contDiff_preIter_of_contDiff_graph {k : ℕ} (hk : 1 ≤ k) (r : sys.Rate)
    (hC : ∀ n, ContDiff ℝ k (sys.h n)) (hG : ∀ n, ContDiff ℝ k (graphMap r n)) (n : ℕ) :
    ContDiff ℝ k (preIter r n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih =>
    exact (contDiff_pre_of_contDiff_graph hk r (-((n : ℤ) + 1)) (hC _) (hG _)).comp ih

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The global parametrization assembled from affine charts has the
differentiability order of the chart graphs and of the ambient dynamics. -/
theorem leafParamOnRadii_contMDiff_of_contDiff_graph {k : ℕ} (hk : 1 ≤ k) (r : sys.Rate)
    (hC : ∀ n, ContDiff ℝ k (sys.h n)) (hG : ∀ n, ContDiff ℝ k (graphMap r n))
    (F : M ≃ₘ^k⟮I, I⟯ M) {Φ : ℤ → U × S → M} {ρ : ℕ → ℝ} {η : ℝ}
    (hs : ∀ n, Real.exp (-η) * ρ n ≤ ρ (n + 1))
    (hR : RealizesOnBackwardRadii r F.toEquiv Φ ρ) (hη : η < r.γ) (hρ : 0 < ρ 0)
    (hΦ : ∀ n : ℕ, ∃ (c x : M) (L : (U × S) ≃L[ℝ] E),
      Φ (-(n : ℤ)) = Charts.affineChart I c x L ∧
      ball 0 (ρ n) ⊆ (Charts.affineChart I c x L).source) :
    ContMDiff 𝓘(ℝ, U) I k (leafParamOnRadii r F.toEquiv Φ ρ) := by
  intro u
  obtain ⟨n, _, hn⟩ := exists_preIter_lt_radius_from hs hη hρ u 0
  obtain ⟨c, x, L, hEq, hSource⟩ := hΦ n
  let g := gpt r (-(n : ℤ)) ∘ preIter r n
  let φ := Charts.affineChart I c x L
  have hφ : g u ∈ φ.source := hSource (by
    rw [mem_ball_zero_iff]
    change ‖gpt r (-(n : ℤ)) (preIter r n u)‖ < ρ n
    rwa [norm_gpt])
  have hg : ContDiff ℝ k g :=
    (contDiff_id.prodMk (hG (-(n : ℤ)))).comp (contDiff_preIter_of_contDiff_graph hk r hC hG n)
  have hgM : ContMDiffAt 𝓘(ℝ, U) 𝓘(ℝ, U × S) k g u :=
    contMDiffAt_iff_contDiffAt.mpr hg.contDiffAt
  have hφM := (Charts.contMDiffAt_affineChart hφ).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
  have hF := (F.contMDiff.iterate n).contMDiffAt (x := φ (g u))
  have hnear := leafParamOnRadii_eventuallyEq_term hs hR hη.le hn
  have hterm : term r F.toEquiv Φ n = (⇑F)^[n] ∘ (φ ∘ g) := by
    funext v
    change F.toEquiv^[n] (Φ (-(n : ℤ)) (g v)) = F.toEquiv^[n] (φ (g v))
    rw [hEq]
  rw [hterm] at hnear
  exact (hF.comp u (hφM.comp u hgM)).congr_of_eventuallyEq hnear

end RenormalisationCLT.PesinUnstable
