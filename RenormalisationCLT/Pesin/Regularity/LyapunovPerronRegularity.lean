import RenormalisationCLT.Pesin.Core.LeanShared.HyperbolicBackwardGraph
import RenormalisationCLT.Pesin.Regularity.BoundedSequenceRegularity
import RenormalisationCLT.Pesin.Regularity.InverseContraction
import Mathlib.Analysis.Normed.Operator.Prod

/-! Higher differentiability of the existing Lyapunov–Perron graph. -/

open Function BoundedContinuousFunction
open scoped BoundedContinuousFunction ContDiff NNReal

noncomputable section

namespace RenormalisationCLT.PesinCore.HyperbolicBackwardGraph.Data

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]

local notation "Z" => ℕ →ᵇ (U × S)

/-- The parameter and all terms other than the coordinatewise nonlinear
operator enter the Lyapunov–Perron transformation by continuous linear maps. -/
theorem exists_transform_CLM_decomposition (d : Data U S) {N : Z → Z}
    (hNeval : ∀ z n, N z n = d.nonlinear n (z n)) :
    ∃ (P : U →L[ℝ] Z) (L M R : Z →L[ℝ] Z), ∀ u z,
      d.transform u z = P u + (L z + M (N (R z))) := by
  let A (n : ℕ) := ((d.expanding n).symm : U →L[ℝ] U)
  let B := d.contracting
  let E (n : ℕ) := evalCLM (β := U × S) ℝ n
  let X (n : ℕ) := (ContinuousLinearMap.fst ℝ U S).comp (E n)
  let Y (n : ℕ) := (ContinuousLinearMap.snd ℝ U S).comp (E n)
  have hA (n : ℕ) : ‖A n‖ ≤ (d.k : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ d.k.coe_nonneg fun x => by
      simpa [A] using (d.inverse_bound n).dist_le_mul x 0
  have hB (n : ℕ) : ‖B n‖ ≤ (d.k : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ d.k.coe_nonneg fun y => by
      simpa [B] using (d.stable_bound n).dist_le_mul y 0
  have hE (n : ℕ) : ‖E n‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      change ‖z n‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact norm_coe_le_norm z n
  have hProd {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hb₀ : 0 ≤ b) : a * b ≤ 1 :=
    (mul_le_mul ha hb hb₀ zero_le_one).trans_eq (one_mul 1)
  have hX (n : ℕ) : ‖X n‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (hProd (ContinuousLinearMap.norm_fst_le ℝ U S) (hE n) (norm_nonneg _))
  have hY (n : ℕ) : ‖Y n‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (hProd (ContinuousLinearMap.norm_snd_le ℝ U S) (hE n) (norm_nonneg _))
  let linearAt : ℕ → Z →L[ℝ] U × S
    | 0 => (0 : Z →L[ℝ] U).prod ((B 0).comp (Y 1))
    | n + 1 => ((A n).comp (X n)).prod ((B (n + 1)).comp (Y (n + 2)))
  have hLinear (n : ℕ) : ‖linearAt n‖ ≤ 1 := by
    have ha (i j : ℕ) : ‖(A i).comp (X j)‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (hProd ((hA i).trans d.k_le_one) (hX j) (norm_nonneg _))
    have hb (i j : ℕ) : ‖(B i).comp (Y j)‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (hProd ((hB i).trans d.k_le_one) (hY j) (norm_nonneg _))
    cases n with
    | zero =>
      change ‖(0 : Z →L[ℝ] U).prod ((B 0).comp (Y 1))‖ ≤ 1
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff, norm_zero]
      exact ⟨zero_le_one, hb _ _⟩
    | succ n =>
      change ‖((A n).comp (X n)).prod ((B (n + 1)).comp (Y (n + 2)))‖ ≤ 1
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff]
      exact ⟨ha _ _, hb _ _⟩
  let nonlinearAt : ℕ → Z →L[ℝ] U × S
    | 0 => (0 : Z →L[ℝ] U).prod (Y 0)
    | n + 1 => (-((A n).comp (X n))).prod (Y (n + 1))
  have hNonlinear (n : ℕ) : ‖nonlinearAt n‖ ≤ 1 := by
    cases n with
    | zero =>
      change ‖(0 : Z →L[ℝ] U).prod (Y 0)‖ ≤ 1
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff, norm_zero]
      exact ⟨zero_le_one, hY 0⟩
    | succ n =>
      change ‖(-((A n).comp (X n))).prod (Y (n + 1))‖ ≤ 1
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff, norm_neg]
      exact ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans
        (hProd ((hA n).trans d.k_le_one) (hX n) (norm_nonneg _)), hY _⟩
  let firstAt : ℕ → U →L[ℝ] U × S
    | 0 => (ContinuousLinearMap.id ℝ U).prod 0
    | _ + 1 => 0
  have hFirst (n : ℕ) : ‖firstAt n‖ ≤ 1 := by
    cases n with
    | zero =>
      change ‖(ContinuousLinearMap.id ℝ U).prod (0 : U →L[ℝ] S)‖ ≤ 1
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff, norm_zero]
      exact ⟨ContinuousLinearMap.norm_id_le, zero_le_one⟩
    | succ n => simp [firstAt]
  let L := boundedSequenceCLM linearAt 1 hLinear
  let M := boundedSequenceCLM nonlinearAt 1 hNonlinear
  let P := boundedSequenceCLM firstAt 1 hFirst
  let R := boundedSequenceCLM (fun n => E (n + 1)) 1 (fun n => hE (n + 1))
  let K (z : Z) := L z + M (N (R z))
  have hTransform (u : U) (z : Z) : d.transform u z = P u + K z := by
    apply BoundedContinuousFunction.ext
    intro n
    change HyperbolicBackwardTransform.raw (fun n => (d.expanding n).symm)
      (fun n => d.contracting n) d.nonlinear u z n = _
    cases n <;>
      simp [HyperbolicBackwardTransform.raw, P, K, L, M, R, firstAt, linearAt, nonlinearAt,
        hNeval, X, Y, A, B, E, sub_eq_add_neg, add_assoc]
  exact ⟨P, L, M, R, hTransform⟩

/-- The initial unstable coordinate enters the Lyapunov–Perron transformation
linearly. If the superposition by the nonlinear terms is differentiable
through order `k`, the bounded backward orbit has the same regularity. -/
theorem contDiff_orbit {k : ℕ} (d : Data U S) (hk : 1 ≤ k)
    {N : Z → Z} (hN : ContDiff ℝ k N) (hNeval : ∀ z n, N z n = d.nonlinear n (z n)) :
    ContDiff ℝ k d.orbit := by
  obtain ⟨P, L, M, R, hTransform⟩ := d.exists_transform_CLM_decomposition hNeval
  let K (z : Z) := L z + M (N (R z))
  have hK : ContDiff ℝ k K := L.contDiff.add (M.contDiff.comp (hN.comp R.contDiff))
  have hKzero : d.transform 0 = K := by
    funext z
    simpa only [map_zero, zero_add] using hTransform 0 z
  have hLip : LipschitzWith (d.k + d.δ) K := hKzero ▸ (d.transform_contracting 0).2
  obtain ⟨e, he, hInv⟩ := exists_contDiff_inverse_id_sub hLip d.small
    (by exact_mod_cast hk) hK
  have hOrb (u : U) : d.orbit u = e.symm (P u) := by
    have hFixed := (d.transform_contracting u).fixedPoint_isFixedPt
    change d.transform u (d.orbit u) = d.orbit u at hFixed
    rw [hTransform] at hFixed
    have hEq : e (d.orbit u) = P u := by
      rw [he]
      exact (eq_sub_of_add_eq hFixed).symm
    rw [← hEq, e.symm_apply_apply]
  rw [show d.orbit = ⇑e.symm ∘ ⇑P from funext hOrb]
  exact hInv.comp P.contDiff

/-- The Lyapunov–Perron graph gains the integer regularity of its
coordinate maps when their successive derivatives admit summable local bounds. -/
theorem contDiff_graph_of_summable_derivatives {k : ℕ} (d : Data U S) (hk : 1 ≤ k)
    (hf : ∀ i, ContDiff ℝ k (d.nonlinear i))
    (h : ∀ R > 0, ∃ b : ℕ → ℕ → ℝ, (∀ j ≤ k, Summable (b j)) ∧
      ∀ j ≤ k, ∀ i, ∀ x : U × S, ‖x‖ < R →
        ‖iteratedFDeriv ℝ j (d.nonlinear i) x‖ ≤ b j i) :
    ContDiff ℝ k d.graph := by
  obtain ⟨N, hN, he⟩ := exists_contDiff_coordinatewise d.nonlinear hf h
  have hOrbit := d.contDiff_orbit hk hN he
  have hEval : ContDiff ℝ k (fun u => d.orbit u 0) :=
    (evalCLM (β := U × S) ℝ 0).contDiff.comp hOrbit
  exact hEval.snd

end RenormalisationCLT.PesinCore.HyperbolicBackwardGraph.Data
