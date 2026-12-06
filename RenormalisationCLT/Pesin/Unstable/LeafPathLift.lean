import RenormalisationCLT.Pesin.Unstable.LeafParamSmooth

/-! Lifting smooth paths that enter a common backward unstable plaque. -/

open Set Filter Topology Metric Manifold
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.PesinUnstable

open PesinCore DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [FiniteDimensional ℝ U]
  {sys : DominatedSystem U S}

/-- The horizontal coordinate map from time `-k` to time zero. -/
def postIter (r : sys.Rate) : ℕ → U → U
  | 0 => id
  | k + 1 => postIter r k ∘ fun u => (sys.F (-((k : ℤ) + 1)) (gpt r (-((k : ℤ) + 1)) u)).1

theorem postIter_preIter (r : sys.Rate) (k : ℕ) (u : U) : postIter r k (preIter r k u) = u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change postIter r k (sys.F (-((k : ℤ) + 1)) (gpt r (-((k : ℤ) + 1)) (preIter r (k + 1) u))).1 = _
    rw [preIter_succ, F_gpt_pre]
    exact ih

theorem preIter_postIter (r : sys.Rate) (k : ℕ) (u : U) : preIter r k (postIter r k u) = u := by
  obtain ⟨v, rfl⟩ := preIter_surjective r k u
  rw [postIter_preIter]

theorem contDiff_postIter (r : sys.Rate) (hC : ∀ n, ContDiff ℝ 1 (sys.h n))
    (hθ : sys.theta < 1) (k : ℕ) : ContDiff ℝ 1 (postIter r k) := by
  have hF (n : ℤ) : ContDiff ℝ 1 (sys.F n) := by rw [F_eq]; exact (sys.J n).contDiff.add (hC n)
  have hG (n : ℤ) : ContDiff ℝ 1 (gpt r n) := contDiff_id.prodMk (contDiff_graphMap r hC hθ n)
  induction k with
  | zero => exact contDiff_id
  | succ k ih => exact ih.comp (((hF _).comp (hG _)).fst)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The parameterization lifts paths whose backward orbits approach the base
orbit at a common rate. The uniform condition is stable under restriction
and is available for a path contained in a local unstable disk. -/
def UniformUnstablePathLift {N W : Type*} [MetricSpace N] [ChartedSpace H N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (I : ModelWithCorners ℝ E H) (T : N ≃ₜ N) (x : N) (c : ℝ) (P : W → N) : Prop :=
  ∀ {a b : ℝ} {γ : ℝ → N}, ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b) →
    (∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc a b,
      dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] (γ t)) ≤ Real.exp (-(c * n))) →
    ∃ lf : ℝ → W, ContDiffOn ℝ 1 lf (Icc a b) ∧ EqOn (P ∘ lf) γ (Icc a b)

/-- A path which fits inside one backward chart plaque lifts smoothly
to the parameter space of the assembled leaf. -/
theorem exists_pathLift_of_single_plaque (r : sys.Rate)
    (hC : ∀ n, ContDiff ℝ 1 (sys.h n)) (hθ : sys.theta < 1)
    (F : M ≃ₘ^1⟮I, I⟯ M) {Φ : ℤ → U × S → M} {ρ : ℕ → ℝ} {η : ℝ}
    (hs : ∀ k, Real.exp (-η) * ρ k ≤ ρ (k + 1))
    (hR : RealizesOnBackwardRadii r F.toEquiv Φ ρ)
    (hη : η ≤ r.γ) {a b : ℝ} {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (k : ℕ) {c x : M} {L : (U × S) ≃L[ℝ] E}
    (hΦ : Φ (-(k : ℤ)) = Charts.affineChart I c x L)
    (hDom : ball 0 (ρ k) ⊆ (Charts.affineChart I c x L).source)
    (hPlaque : ∀ t ∈ Icc a b, ∃ p ∈ ball 0 (ρ k), p ∈ sys.unstableSet r.γ (-(k : ℤ)) ∧
      Φ (-(k : ℤ)) p = (⇑F.symm)^[k] (γ t)) :
    ∃ lf : ℝ → U, ContDiffOn ℝ 1 lf (Icc a b) ∧
      EqOn (leafParamOnRadii r F.toEquiv Φ ρ ∘ lf) γ (Icc a b) := by
  let φ := Charts.affineChart I c x L
  let G := (⇑F.symm)^[k] ∘ γ
  let lf := postIter r k ∘ Prod.fst ∘ φ.symm ∘ G
  have hG : ContMDiffOn 𝓘(ℝ) I 1 G (Icc a b) :=
    (F.symm.contMDiff.iterate k).comp_contMDiffOn hγ
  have hLift (t : ℝ) (ht : t ∈ Icc a b) :
      φ.symm (G t) ∈ ball 0 (ρ k) ∧ φ.symm (G t) ∈ sys.unstableSet r.γ (-(k : ℤ)) ∧
        G t ∈ φ.target := by
    obtain ⟨p, hp, hpu, he⟩ := hPlaque t ht
    rw [hΦ] at he
    change φ p = G t at he
    rw [← he, φ.left_inv (hDom hp)]
    exact ⟨hp, hpu, φ.map_source (hDom hp)⟩
  have hInv : ContMDiffOn I 𝓘(ℝ, U × S) 1 φ.symm φ.target :=
    fun y hy => ((Charts.contMDiffAt_symm_affineChart hy).of_le (by simp)).contMDiffWithinAt
  have hInvG := hInv.comp hG (fun t ht => (hLift t ht).2.2)
  have hproj : ContMDiff 𝓘(ℝ, U × S) 𝓘(ℝ, U) 1 Prod.fst :=
    contMDiff_iff_contDiff.mpr (ContinuousLinearMap.fst ℝ U S).contDiff
  refine ⟨lf, contMDiffOn_iff_contDiffOn.mp
    ((contMDiff_iff_contDiff.mpr (contDiff_postIter r hC hθ k)).comp_contMDiffOn
      (hproj.comp_contMDiffOn hInvG)), fun t ht => ?_⟩
  let p := φ.symm (G t)
  obtain ⟨hp, hpu, hpt⟩ := hLift t ht
  have hComm : preIter r k (lf t) = p.1 := preIter_postIter r k p.1
  have hEq : gpt r (-(k : ℤ)) p.1 = p := Prod.ext rfl ((sys.mem_unstableSet_iff r _ _).mp hpu).symm
  have hadm : ‖preIter r k (lf t)‖ < ρ k := by
    rw [hComm, ← norm_gpt r (-(k : ℤ)), hEq]
    exact mem_ball_zero_iff.mp hp
  change leafParamOnRadii r F.toEquiv Φ ρ (lf t) = γ t
  rw [leafParamOnRadii_eq_term hs hR hη hadm, term, hComm, hEq, hΦ]
  change (⇑F)^[k] (φ (φ.symm (G t))) = γ t
  rw [φ.right_inv hpt]
  exact F.right_inv.iterate k (γ t)

end RenormalisationCLT.PesinUnstable
