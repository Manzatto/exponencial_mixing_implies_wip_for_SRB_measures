import RenormalisationCLT.Manifold.RiemannianModel
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Norm bounds for higher-order Hölder observables on a finite chart cover. -/

open Bundle Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M]

/-- Closed balls contained in ordinary coordinate ranges, with the preimages
of their interiors covering the manifold. -/
structure CompactChartCover where
  count : ℕ
  center : Fin count → M
  radius : Fin count → ℝ
  radius_pos : ∀ i, 0 < radius i
  subset_target : ∀ i, closedBall (extChartAt I (center i) (center i)) (radius i) ⊆
    (extChartAt I (center i)).target
  covers : ∀ x : M, ∃ i, x ∈ (extChartAt I (center i)).source ∧
    extChartAt I (center i) x ∈ ball (extChartAt I (center i) (center i)) (radius i)

variable {I M}

namespace CompactChartCover

def chart (C : CompactChartCover I M) (i : Fin C.count) :=
  extChartAt I (C.center i)

def closedDomain (C : CompactChartCover I M) (i : Fin C.count) : Set E :=
  closedBall (C.chart i (C.center i)) (C.radius i)

/-- A bound shared by the supremum norm, the derivatives through order `k`
and the seminorm of the top derivative for `θ > 0`. At `θ = 0` this is a
`C^k` bound. For `0 < θ < 1` it is a `C^(k+θ)` bound. -/
def normLE (C : CompactChartCover I M) (k : ℕ) (θ : ℝ) (u : M → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ContMDiff I 𝓘(ℝ) k u ∧ (∀ x, ‖u x‖ ≤ B) ∧
    (∀ i j, j ≤ k → ∀ p ∈ C.closedDomain i,
      ‖iteratedFDeriv ℝ j (u ∘ (C.chart i).symm) p‖ ≤ B) ∧
    (0 < θ → ∀ i, ∀ p ∈ C.closedDomain i, ∀ q ∈ C.closedDomain i,
      ‖iteratedFDeriv ℝ k (u ∘ (C.chart i).symm) p -
        iteratedFDeriv ℝ k (u ∘ (C.chart i).symm) q‖ ≤ B * dist p q ^ θ)

end CompactChartCover

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A compact manifold has a finite cover by closed coordinate balls with
uniform bounds for the differentials of their coordinate maps. -/
theorem exists_compactChartCover_with_chartDerivativeBound :
    ∃ (C : CompactChartCover I M) (K : ℝ), 1 ≤ K ∧
      ∀ i, ∀ x ∈ (C.chart i).source, C.chart i x ∈ C.closedDomain i →
        ‖mfderiv I 𝓘(ℝ, E) (C.chart i) x‖ ≤ K := by
  classical
  choose A s hGood using fun c : M => exists_goodChart (I := I) c
  let U (c : M) := (extChartAt I c).source ∩
    extChartAt I c ⁻¹' ball (extChartAt I c c) (s c / 2)
  have hU (c : M) : IsOpen (U c) :=
    (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) isOpen_ball
  have hc (c : M) : c ∈ U c :=
    ⟨mem_extChartAt_source c, mem_ball_self (half_pos (hGood c).pos)⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hc x⟩)
  let e : Fin F.card ≃ F := F.equivFin.symm
  let C : CompactChartCover I M := {
    count := F.card
    center := fun i => e i
    radius := fun i => s (e i) / 2
    radius_pos := fun i => half_pos (hGood (e i)).pos
    subset_target := fun i =>
      (closedBall_subset_ball (half_lt_self (hGood (e i)).pos)).trans (hGood (e i)).ball_subset
    covers := fun x => by
      obtain ⟨c, hcf, hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
      refine ⟨e.symm ⟨c, hcf⟩, ?_⟩
      have heq : (e (e.symm ⟨c, hcf⟩) : M) = c := congrArg Subtype.val (e.apply_symm_apply _)
      simpa only [heq, U, mem_inter_iff, mem_preimage] using hx }
  let K := 1 + ∑ i : Fin C.count, lam * ‖((A (C.center i)).symm : E →L[ℝ] E)‖
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by
    have := lam_pos
    positivity)
  refine ⟨C, K, hK, fun i x hx hp => ?_⟩
  have hKi : lam * ‖((A (C.center i)).symm : E →L[ℝ] E)‖ ≤ K :=
    (Finset.single_le_sum (f := fun j : Fin C.count =>
      lam * ‖((A (C.center j)).symm : E →L[ℝ] E)‖)
      (fun _ _ => mul_nonneg lam_pos.le (norm_nonneg _))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hK)
  intro v
  let w := mfderiv I 𝓘(ℝ, E) (C.chart i) x v
  let c := C.center i
  have hAx : ‖A c w‖ ≤ lam * ‖v‖ :=
    (hGood c).fwd x hx (closedBall_subset_ball (half_lt_self (hGood c).pos) hp) v
  calc
    _ = ‖(A c).symm (A c w)‖ := (norm_tangentSpace_vectorSpace (F := E)).trans
      (congrArg (fun z : E => ‖z‖) ((A c).symm_apply_apply w).symm)
    _ ≤ ‖((A c).symm : E →L[ℝ] E)‖ * ‖A c w‖ :=
      ((A c).symm : E →L[ℝ] E).le_opNorm _
    _ ≤ ‖((A c).symm : E →L[ℝ] E)‖ * (lam * ‖v‖) :=
      mul_le_mul_of_nonneg_left hAx (norm_nonneg _)
    _ ≤ _ := by rw [← mul_assoc, mul_comm _ lam]; exact mul_le_mul_of_nonneg_right hKi (norm_nonneg _)

/-- A compact manifold has a finite cover by closed coordinate balls. -/
theorem exists_compactChartCover : Nonempty (CompactChartCover I M) := by
  obtain ⟨C, _, _, _⟩ := exists_compactChartCover_with_chartDerivativeBound (I := I) (M := M)
  exact ⟨C⟩

end RenormalisationCLT.Manifold
