import RenormalisationCLT.Pesin.Unstable.HigherManifoldHolder
import RenormalisationCLT.Pesin.Unstable.LeafParamHigher
import RenormalisationCLT.Pesin.Regularity.HigherHolderInverse

/-! Higher Hölder regularity of the global chart-assembled unstable leaf. -/

open Set Filter Topology Metric Manifold
open scoped ContDiff Manifold

namespace RenormalisationCLT.PesinUnstable

open PesinCore DominatedSystem Charts Pesin

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [FiniteDimensional ℝ U]
  {sys : DominatedSystem U S}
  {k : ℕ} {α : ℝ}

private theorem contDiffLocHolderAt_pre_of_graph (hk : 1 ≤ k) (hα : α ∈ Icc (0 : ℝ) 1)
    (r : sys.Rate) (n : ℤ) (hC : ∀ p, ContDiffLocHolderAt k α (sys.h n) p)
    (hG : ∀ w, ContDiffLocHolderAt k α (graphMap r n) w) (u : U) :
    ContDiffLocHolderAt k α (pre r n) u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let f (w : U) := (sys.F n (gpt r n w)).1
  have hRight (w : U) : f (pre r n w) = w := congrArg Prod.fst (F_gpt_pre r n w)
  have hLeft (w : U) : pre r n (f w) = w := by
    obtain ⟨v, rfl⟩ := pre_surjective r n w
    rw [hRight v]
  have hOne : (1 : ℕ∞ω) ≤ (↑(m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos m
  have hf (w : U) : ContDiffLocHolderAt (m + 1) α f w := by
    have hg := (ContDiffLocHolderAt.from_contDiffAt_succ (a := w) hα.2 contDiffAt_id).prodMk (hG w)
    have hF : ContDiffLocHolderAt (m + 1) α (sys.F n) (gpt r n w) := by
      rw [F_eq]
      exact (ContDiffLocHolderAt.from_contDiffAt_succ hα.2 (sys.J n).contDiff.contDiffAt).add (hC _)
    have hcomp := hF.comp hα hg (Or.inl (hF.contDiffAt.of_le hOne))
    have hfst : ContDiffLocHolderAt (m + 1) α (ContinuousLinearMap.fst ℝ U S) (sys.F n (gpt r n w)) :=
      ContDiffLocHolderAt.from_contDiffAt_succ hα.2
        (ContinuousLinearMap.fst ℝ U S).contDiff.contDiffAt
    exact hfst.comp hα hcomp (Or.inl (hfst.contDiffAt.of_le hOne))
  let e : U ≃ₜ U :=
    { toFun := f
      invFun := pre r n
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := continuous_iff_continuousAt.mpr (fun w => (hf w).contDiffAt.continuousAt)
      continuous_invFun := continuous_pre r n }
  let v := pre r n u
  let L := fderiv ℝ (graphMap r n) v
  let D := fderiv ℝ (sys.h n) (gpt r n v)
  have hD : HasFDerivAt f (sys.blockM n D L) v := by
    have hGraph : HasFDerivAt (gpt r n) ((ContinuousLinearMap.id ℝ U).prod L) v :=
      (hasFDerivAt_id v).prodMk ((hG v).contDiffAt.of_le hOne).differentiableAt_one.hasFDerivAt
    have hF := hasFDerivAt_F (((hC (gpt r n v)).contDiffAt.of_le hOne).differentiableAt_one)
    exact (ContinuousLinearMap.fst ℝ U S).hasFDerivAt.comp v (hF.comp v hGraph)
  obtain ⟨A, hA⟩ := exists_equiv_blockM r (norm_fderiv_h_le n (gpt r n v))
    (norm_fderiv_le_of_lipschitz ℝ (graphMap_lipschitz r n) (x₀ := v))
  have hInv := ContDiffLocHolderAt.symm e hα (hf v) (D := A) (hA ▸ hD)
  change ContDiffLocHolderAt (m + 1) α (pre r n) (f v) at hInv
  rwa [hRight u] at hInv

private theorem contDiffLocHolderAt_preIter (hk : 1 ≤ k) (hα : α ∈ Icc (0 : ℝ) 1) (r : sys.Rate)
    (hC : ∀ n p, ContDiffLocHolderAt k α (sys.h n) p) (hG : ∀ n u, ContDiffLocHolderAt k α (graphMap r n) u)
    (n : ℕ) (u : U) : ContDiffLocHolderAt k α (preIter r n) u := by
  induction n with
  | zero => exact ContDiffLocHolderAt.from_contDiffAt_succ hα.2 contDiffAt_id
  | succ n ih =>
    have hf := contDiffLocHolderAt_pre_of_graph hk hα r (-((n : ℤ) + 1)) (hC _) (hG _) (preIter r n u)
    exact hf.comp hα ih (Or.inl (hf.contDiffAt.of_le (by exact_mod_cast hk)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The finite segment used near any parameter preserves `C^{k,α}` from
the chart graphs, the nonlinear remainders and the ambient dynamics. -/
theorem leafParamOnRadii_isContMDiffHolder_of_graph (hk : 1 ≤ k) (hα : α ∈ Ioc (0 : ℝ) 1)
    (r : sys.Rate) (hC : ∀ n p, ContDiffLocHolderAt k α (sys.h n) p)
    (hG : ∀ n u, ContDiffLocHolderAt k α (graphMap r n) u)
    (F : M ≃ₜ M) (hF : IsContMDiffHolder I I k α F)
    {Φ : ℤ → U × S → M} {ρ : ℕ → ℝ} {η : ℝ}
    (hs : ∀ n, Real.exp (-η) * ρ n ≤ ρ (n + 1))
    (hR : RealizesOnBackwardRadii r F.toEquiv Φ ρ) (hη : η < r.γ) (hρ : 0 < ρ 0)
    (hΦ : ∀ n : ℕ, ∃ (c x : M) (L : (U × S) ≃L[ℝ] E),
      Φ (-(n : ℤ)) = Charts.affineChart I c x L ∧
      ball 0 (ρ n) ⊆ (Charts.affineChart I c x L).source) :
    IsContMDiffHolder 𝓘(ℝ, U) I k α (leafParamOnRadii r F.toEquiv Φ ρ) := by
  have hα' : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  rw [isContMDiffHolder_iff_contMDiffLocHolderAt hα.1]
  intro u
  obtain ⟨n, _, hn⟩ := exists_preIter_lt_radius_from hs hη hρ u 0
  obtain ⟨c, x, L, hEq, hSource⟩ := hΦ n
  let g := gpt r (-(n : ℤ)) ∘ preIter r n
  let φ := Charts.affineChart I c x L
  have hφ : g u ∈ φ.source := hSource (by
    rw [mem_ball_zero_iff]
    change ‖gpt r (-(n : ℤ)) (preIter r n u)‖ < ρ n
    rwa [norm_gpt])
  have hP := contDiffLocHolderAt_preIter hk hα' r hC hG n u
  have hGpt := (ContDiffLocHolderAt.from_contDiffAt_succ hα.2
    (contDiffAt_id (x := preIter r n u))).prodMk (hG (-(n : ℤ)) (preIter r n u))
  have hg : ContDiffLocHolderAt k α g u :=
    hGpt.comp hα' hP (Or.inr (hP.contDiffAt.of_le (by exact_mod_cast hk)))
  have hgM : ContMDiffLocHolderAt 𝓘(ℝ, U) 𝓘(ℝ, U × S) k α g u := by
    refine ⟨contMDiffAt_iff_contDiffAt.mpr hg.contDiffAt, ?_⟩
    simpa only [writtenInExtChartAt_model_space, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq] using hg
  have hφM : ContMDiffLocHolderAt 𝓘(ℝ, U × S) I k α φ (g u) :=
    ContMDiffLocHolderAt.from_contMDiffAt_succ hα.2
    ((Charts.contMDiffAt_affineChart hφ).of_le (show (↑(k + 1 : ℕ) : ℕ∞ω) ≤ ∞ by simp))
  have hIter := (isContMDiffHolder_iff_contMDiffLocHolderAt hα.1).mp (hF.iterate hk hα n) (φ (g u))
  have hnear := leafParamOnRadii_eventuallyEq_term hs hR hη.le hn
  have hterm : term r F.toEquiv Φ n = (⇑F)^[n] ∘ (φ ∘ g) := by
    funext v
    change F.toEquiv^[n] (Φ (-(n : ℤ)) (g v)) = F.toEquiv^[n] (φ (g v))
    rw [hEq]
  rw [hterm] at hnear
  have hφg : ContMDiffLocHolderAt 𝓘(ℝ, U) I k α (⇑φ ∘ g) u := hφM.comp hk hα' hgM
  have hTerm : ContMDiffLocHolderAt 𝓘(ℝ, U) I k α ((⇑F)^[n] ∘ (⇑φ ∘ g)) u := hIter.comp hk hα' hφg
  exact hTerm.congr_of_eventuallyEq hnear

end RenormalisationCLT.PesinUnstable
