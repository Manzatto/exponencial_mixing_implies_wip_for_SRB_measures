import RenormalisationCLT.Pesin.Regularity.SmoothSeriesOn
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Linear assembly of bounded sequences and regularity of coordinatewise maps. -/

open Filter Function Set Metric BoundedContinuousFunction
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace RenormalisationCLT.PesinCore

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uniformly bounded coordinate maps determine a continuous linear map
into the space of bounded sequences. -/
def boundedSequenceCLM (L : ℕ → X →L[ℝ] Y) (C : ℝ) (hL : ∀ n, ‖L n‖ ≤ C) :
    X →L[ℝ] (ℕ →ᵇ Y) :=
  LinearMap.mkContinuous
    { toFun := fun x => ofNormedAddCommGroupDiscrete (fun n => L n x) (C * ‖x‖)
        (fun n => (L n).le_of_opNorm_le (hL n) x)
      map_add' := fun x y => by ext n; exact (L n).map_add x y
      map_smul' := fun c x => by ext n; exact (L n).map_smul c x }
    C (fun x => (norm_le (mul_nonneg ((norm_nonneg (L 0)).trans (hL 0))
      (norm_nonneg x))).mpr (fun n => (L n).le_of_opNorm_le (hL n) x))

@[simp] theorem boundedSequenceCLM_apply (L : ℕ → X →L[ℝ] Y) (C : ℝ)
    (hL : ∀ n, ‖L n‖ ≤ C) (x : X) (n : ℕ) :
    boundedSequenceCLM L C hL x n = L n x := rfl

theorem norm_boundedSequenceCLM_le (L : ℕ → X →L[ℝ] Y) (C : ℝ)
    (hL : ∀ n, ‖L n‖ ≤ C) : ‖boundedSequenceCLM L C hL‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hL 0)) fun x =>
    (norm_le (mul_nonneg ((norm_nonneg (L 0)).trans (hL 0)) (norm_nonneg x))).mpr
      (fun n => (L n).le_of_opNorm_le (hL n) x)

private def singleCoordinate (i : ℕ) : Y →L[ℝ] (ℕ →ᵇ Y) :=
  boundedSequenceCLM (fun j => if j = i then ContinuousLinearMap.id ℝ Y else 0) 1
    (fun j => by split <;> simp [ContinuousLinearMap.norm_id_le])

private theorem norm_singleCoordinate_le (i : ℕ) :
    ‖singleCoordinate (Y := Y) i‖ ≤ 1 :=
  norm_boundedSequenceCLM_le _ _ _

private theorem singleCoordinate_apply (i : ℕ) (v : Y) (j : ℕ) :
    singleCoordinate i v j = if j = i then v else 0 := by
  unfold singleCoordinate
  rw [boundedSequenceCLM_apply]
  split <;> simp_all

variable [CompleteSpace Y]

set_option maxHeartbeats 1800000 in
/-- If the successive derivatives of the coordinate maps have summable
uniform bounds on each bounded ball, their superposition is a `C^k` map on
bounded sequences. -/
theorem exists_contDiff_coordinatewise {k : ℕ} (f : ℕ → X → Y)
    (hf : ∀ i, ContDiff ℝ k (f i))
    (h : ∀ R > 0, ∃ b : ℕ → ℕ → ℝ, (∀ j ≤ k, Summable (b j)) ∧
      ∀ j ≤ k, ∀ i, ∀ x : X, ‖x‖ < R → ‖iteratedFDeriv ℝ j (f i) x‖ ≤ b j i) :
    ∃ F : (ℕ →ᵇ X) → (ℕ →ᵇ Y), ContDiff ℝ k F ∧ ∀ z i, F z i = f i (z i) := by
  let eval (i : ℕ) := evalCLM (β := X) ℝ i
  let term (i : ℕ) := (singleCoordinate i : Y → ℕ →ᵇ Y) ∘ f i ∘ eval i
  let F (z : ℕ →ᵇ X) := ∑' i, term i z
  have hTerm (i : ℕ) : ContDiff ℝ k (term i) :=
    (singleCoordinate i).contDiff.comp ((hf i).comp (eval i).contDiff)
  have hDeriv (j : ℕ) (hj : j ≤ k) (i : ℕ) (z : ℕ →ᵇ X) :
      ‖iteratedFDeriv ℝ j (term i) z‖ ≤ ‖iteratedFDeriv ℝ j (f i) (z i)‖ := by
    have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
    have he : ‖eval i‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => by
        change ‖w i‖ ≤ 1 * ‖w‖
        rw [one_mul]
        exact norm_coe_le_norm w i)
    have hp : ∏ _ : Fin j, ‖eval i‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => he)
    calc
      _ ≤ ‖singleCoordinate (Y := Y) i‖ *
          ‖iteratedFDeriv ℝ j (f i ∘ eval i) z‖ :=
        ContinuousLinearMap.norm_iteratedFDeriv_comp_left (singleCoordinate (Y := Y) i)
          (f := f i ∘ eval i) (x := z) (((hf i).comp (eval i).contDiff).contDiffAt) hj'
      _ ≤ ‖iteratedFDeriv ℝ j (f i ∘ eval i) z‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (norm_singleCoordinate_le i)
      _ ≤ ‖iteratedFDeriv ℝ j (f i) (z i)‖ := by
        rw [(eval i).iteratedFDeriv_comp_right (hf i) z hj']
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hp)
  have hBall (R : ℝ) (hR : 0 < R) :
      ∃ b : ℕ → ℕ → ℝ, (∀ j ≤ k, Summable (b j)) ∧
        ∀ j ≤ k, ∀ i, ∀ z ∈ ball (0 : ℕ →ᵇ X) R,
          ‖iteratedFDeriv ℝ j (term i) z‖ ≤ b j i := by
    obtain ⟨b, hb, hB⟩ := h R hR
    refine ⟨b, hb, fun j hj i z hz => (hDeriv j hj i z).trans (hB j hj i _ ?_)⟩
    exact (norm_coe_le_norm z i).trans_lt (mem_ball_zero_iff.mp hz)
  refine ⟨F, contDiff_iff_contDiffAt.mpr (fun z => ?_), fun z i => ?_⟩
  · let R := ‖z‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hz : z ∈ ball (0 : ℕ →ᵇ X) R := mem_ball_zero_iff.mpr (lt_add_one _)
    obtain ⟨b, hb, hB⟩ := hBall R hR
    exact (hasFTaylorSeriesUpToOn_tsum isOpen_ball (convex_ball _ _).isPreconnected
      hTerm b hb hB).contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)
  · let R := ‖z‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hz : z ∈ ball (0 : ℕ →ᵇ X) R := mem_ball_zero_iff.mpr (lt_add_one _)
    obtain ⟨b, hb, hB⟩ := hBall R hR
    have hsum : Summable (term · z) :=
      Summable.of_norm_bounded (hb 0 (Nat.zero_le _)) fun j => by
        simpa only [norm_iteratedFDeriv_zero] using hB 0 (Nat.zero_le _) j z hz
    change evalCLM ℝ i (∑' j, term j z) = _
    rw [ContinuousLinearMap.map_tsum _ hsum]
    rw [tsum_eq_single i]
    · simp [term, Function.comp_apply, singleCoordinate_apply, eval]
    · intro j hj
      simp [term, Function.comp_apply, singleCoordinate_apply, eval, Ne.symm hj]

end RenormalisationCLT.PesinCore
