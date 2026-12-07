import RenormalisationCLT.Pesin.Unstable.HigherPesinTheorem
import RenormalisationCLT.Pesin.Maldonado.Proofs.HigherUnstableHolderAssembly

/-! The unstable manifold theorem at the manuscript's full real regularity. -/

open Set Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

open Maldonado PesinUnstable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

theorem HasPesinUnstableLeavesWith.mono {T : M ≃ₜ M} {μ : Measure M} {lam β : ℝ}
    {R R' : ∀ d : ℕ, (Eu d → M) → Prop} (h : HasPesinUnstableLeavesWith I T μ lam β R)
    (hImp : ∀ d p, R d p → R' d p) : HasPesinUnstableLeavesWith I T μ lam β R' := by
  obtain ⟨L, hL, τ₀, hτ₀, P, ξ, C, hComp, hMono, hLim, hDisc, hDecay⟩ := h
  refine ⟨L, hL.mono (fun _ hx => ⟨hx.1, hImp _ _ hx.2⟩), τ₀, hτ₀, P, ξ, C,
    hComp, hMono, hLim, ?_, hDecay⟩
  intro τ hτ x hx
  obtain ⟨hU, hR, hD⟩ := hDisc τ hτ x hx
  exact ⟨hU, hImp _ _ hR, hD⟩

set_option maxHeartbeats 1300000 in
/-- The higher-order unstable leaves retain the Hölder exponent of the
highest derivative of the diffeomorphism. -/
theorem pesin_unstable_of_contMDiffHolder {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (F : M ≃ₘ^1⟮I, I⟯ M) (hF : IsContMDiffHolder I I k σ F) (hInv : IsContMDiffHolder I I k σ F.symm)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving F μ μ)
    (herg : Ergodic F μ) (lam : ℝ) (hlam : IsSmallestPositiveExponent I F μ lam) :
    HasPesinUnstableLeavesWith I F.toHomeomorph μ lam 1
      (fun d (p : Eu d → M) => IsContMDiffHolder 𝓘(ℝ, Eu d) I k σ p) := by
  let F₂ : M ≃ₘ^2⟮I, I⟯ M := ⟨F.toEquiv, hF.1.of_le (by exact_mod_cast hk),
    hInv.1.of_le (by exact_mod_cast hk)⟩
  let T := C1PlusHolderDiffeo.ofContMDiffTwo F₂
  apply pesin_unstable_with_higher_chart_assembly k T μ hμ herg lam hlam
    (fun d (p : Eu d → M) => IsContMDiffHolder 𝓘(ℝ, Eu d) I k σ p)
    (fun _ _ hp => isC1PlusHolder_one_of_contMDiff_two (hp.1.of_le (by exact_mod_cast hk)))
  · intro x
    exact (isContMDiffHolder_iff_contMDiffLocHolderAt hσ.1).mpr
      (fun _ => ContMDiffLocHolderAt.from_contMDiffAt_succ hσ.2 contMDiffAt_const)
  · intro du ds δ A hA hCollar hδ hdSmall hTemp
    dsimp only
    intro hs hu hgap hfast
    obtain ⟨a, ha, B, hB, hBounds, hCut, hScaled⟩ :=
      exists_higher_cutoff_parameters (T := T.toDiffeomorph) hk hF hσ hδ A hCollar
    exact ⟨a, ha, fun x hx hRate =>
      exists_globalUnstable_of_higherHolderAffineCharts hk T.toDiffeomorph hF hσ A hA ha hB
        hBounds hCut (fun z hz n => hScaled z hz n (3 * lam / 4) (by have := hlam.1; positivity)
          (by linarith [hlam.1])) hx hlam.1 hδ hdSmall hTemp hs hu hgap hfast hRate⟩

set_option maxHeartbeats 1200000 in
/-- **Theorem 5.4 at real order `s > 1`.** The global unstable leaves and the
uniform embedded intrinsic disks have the full regularity of the dynamics. -/
theorem pesin_unstable_of_contMDiffReal {s : ℝ} (hs : 1 < s) (F : M ≃ₘ^1⟮I, I⟯ M)
    (hF : IsContMDiffReal I I s F) (hInv : IsContMDiffReal I I s F.symm)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving F μ μ)
    (herg : Ergodic F μ) (lam : ℝ) (hlam : IsSmallestPositiveExponent I F μ lam) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HasPesinUnstableLeavesWith I F.toHomeomorph μ lam β
      (fun d (p : Eu d → M) => IsContMDiffReal 𝓘(ℝ, Eu d) I s p) := by
  have hs₀ : 0 ≤ s := hF.1
  by_cases h₂ : 2 ≤ s
  · let k := ⌊s⌋₊
    have hk : 2 ≤ k := Nat.le_floor h₂
    let σ := s - (k : ℝ)
    have hσ₀ : 0 ≤ σ := sub_nonneg.mpr (Nat.floor_le hs₀)
    by_cases hσ : σ = 0
    · let Fk : M ≃ₘ^k⟮I, I⟯ M := ⟨F.toEquiv, hF.2.1, hInv.2.1⟩
      have hLeaves : HasPesinUnstableLeavesWith I F.toHomeomorph μ lam 1
          (fun d (p : Eu d → M) => ContMDiff 𝓘(ℝ, Eu d) I k p) :=
        pesin_unstable_of_contMDiffNat hk Fk μ hμ herg lam hlam
      refine ⟨1, ⟨zero_lt_one, le_rfl⟩, hLeaves.mono (fun d p hp => ⟨hs₀, ?_⟩)⟩
      change IsContMDiffHolder 𝓘(ℝ, Eu d) I k σ p
      rwa [hσ, isContMDiffHolder_zero_iff]
    · have hσ₁ : σ ≤ 1 := by dsimp [σ, k]; linarith [Nat.lt_floor_add_one s]
      have hσ' : σ ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hσ₀ (Ne.symm hσ), hσ₁⟩
      have hLeaves := pesin_unstable_of_contMDiffHolder hk hσ' F hF.2 hInv.2 μ hμ herg lam hlam
      exact ⟨1, ⟨zero_lt_one, le_rfl⟩, hLeaves.mono (fun _ _ hp => ⟨hs₀, hp⟩)⟩
  · have hfloor : ⌊s⌋₊ = 1 := (Nat.floor_eq_iff hs₀).mpr (by
      norm_num
      exact ⟨hs.le, lt_of_not_ge h₂⟩)
    let β := s - 1
    have hβ : β ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hs, by dsimp [β]; linarith⟩
    have hT : IsC1PlusHolder I I β F :=
      (isContMDiffHolder_one_iff I I hβ.1).mp (by simpa only [hfloor, Nat.cast_one] using hF.2)
    have hTi : IsC1PlusHolder I I β F.symm :=
      (isContMDiffHolder_one_iff I I hβ.1).mp (by simpa only [hfloor, Nat.cast_one] using hInv.2)
    let T : C1PlusHolderDiffeo I M β := ⟨F, hβ.1, hβ.2, hT, hTi⟩
    obtain ⟨L, hL, τ₀, hτ₀, P, ξ, C, hComp, hMono, hLim, hDisc, hDecay⟩ :=
      pesin_unstable T μ hμ herg lam hlam
    have hReg (x : M) : IsContMDiffReal 𝓘(ℝ, Eu (L x).dim) I s (L x).param := by
      refine ⟨hs₀, ?_⟩
      simpa only [hfloor, Nat.cast_one] using
        (isContMDiffHolder_one_iff 𝓘(ℝ, Eu (L x).dim) I hβ.1).mpr (L x).holder
    refine ⟨β, hβ, L, hL.mono (fun x hx => ⟨hx, hReg x⟩), τ₀, hτ₀, P, ξ, C,
      hComp, hMono, hLim, ?_, hDecay⟩
    exact fun τ hτ x hx => ⟨(hDisc τ hτ x hx).1, hReg x, (hDisc τ hτ x hx).2⟩

end RenormalisationCLT.Pesin
