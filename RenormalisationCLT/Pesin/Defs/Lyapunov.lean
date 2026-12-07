import RenormalisationCLT.Pesin.Defs.Regularity
import RenormalisationCLT.Pesin.Oseledets.DerivativeCocycle
import ErgodicTheory.TwoSided.Splitting
import RenormalisationCLT.Pesin.Oseledets.Splitting

/-!
# Lyapunov exponents of the derivative cocycle (Theorem 5.1, Definition 5.2)

The derivative cocycle of `T` is `n ↦ D_x T^n = mfderiv I I T^[n] x`, a continuous linear map
`T_xM → T_{T^n x}M`; tangent spaces carry the norms of the Riemannian metric
(the scoped instances of `Bundle` coming from `[RiemannianBundle (fun x : M ↦ TangentSpace I x)]`,
*not* the norm of the model space `E`).

* `HasLyapunovExp I T x v χ` : the limit (4.1) `lim (1/n) log ‖D_x T^n v‖` exists and equals `χ`.
* `lyapunovExponent I T x v` : that limit (as `limUnder`; junk if it does not exist).
* `exponentsAt I T x` : the set `{χ(x,v) ; v ∈ T_xM ∖ {0}, the limit exists}`.
* `oseledets_lyapunov` : Theorem 5.1 as stated in the paper (any invariant probability).
* `oseledets_splitting_manifold` : the ergodic Oseledets splitting of `T_xM`, the form in which the
  theorem is proved from `ErgodicTheory.oseledets_splitting` (via a measurable trivialisation of
  the tangent bundle) and the form needed for unstable subspaces.
* `HasPositiveExponent`, `IsSmallestPositiveExponent` : Definition 5.2 and the `λ` of Theorem 5.4.

Note `Real.log 0 = 0`, so `v = 0` has exponent `0`; the definitions below never rely on `v = 0`
being excluded except where the paper excludes it.
-/

open Set Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Matrix.Norms.L2Operator ErgodicTheory

noncomputable section

namespace RenormalisationCLT.Pesin

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

/-- The finite-time exponent `(1/n) log ‖D_x T^n v‖`. -/
def finiteTimeExp (T : M → M) (x : M) (v : TangentSpace I x) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * Real.log ‖mfderiv I I (T^[n]) x v‖

/-- The limit (4.1) exists and equals `χ`: `(1/n) log ‖D_x T^n v‖ → χ`. -/
def HasLyapunovExp (T : M → M) (x : M) (v : TangentSpace I x) (χ : ℝ) : Prop :=
  Tendsto (finiteTimeExp I T x v) atTop (𝓝 χ)

/-- The Lyapunov exponent `χ(x,v)` of (4.1) (meaningful when the limit exists). -/
def lyapunovExponent (T : M → M) (x : M) (v : TangentSpace I x) : ℝ :=
  limUnder atTop (finiteTimeExp I T x v)

theorem HasLyapunovExp.lyapunovExponent_eq {T : M → M} {x : M} {v : TangentSpace I x} {χ : ℝ}
    (h : HasLyapunovExp I T x v χ) : lyapunovExponent I T x v = χ :=
  h.limUnder_eq

/-- The set of Lyapunov exponents of `T` at `x`: the values of `χ(x,v)`, `v ≠ 0`, for which the
limit (4.1) exists.  By Theorem 5.1 it is, for a.e. `x`, the finite set
`{χ₁(x) < ⋯ < χ_{k(x)}(x)}` (and the limit exists for every `v ≠ 0`). -/
def exponentsAt (T : M → M) (x : M) : Set ℝ :=
  {χ | ∃ v : TangentSpace I x, v ≠ 0 ∧ HasLyapunovExp I T x v χ}

variable [MeasurableSpace M]

/-- **Definition 5.2** (positive exponent).  `ν` has a positive Lyapunov exponent if, for
`ν`-a.e. `x`, the top exponent `χ_{k(x)}(x)` is positive, i.e. some tangent vector has a
positive exponent (a vector with positive exponent is automatically nonzero). -/
def HasPositiveExponent (T : M → M) (ν : Measure M) : Prop :=
  ∀ᵐ x ∂ν, ∃ χ ∈ exponentsAt I T x, 0 < χ

/-- `lam` is the smallest positive Lyapunov exponent of the (ergodic) measure `ν`: it is
positive, it is an exponent at a.e. point, and it is `≤` every positive exponent at a.e. point.
(For ergodic `ν` the exponents are a.e. constant, Definition 5.2.) -/
def IsSmallestPositiveExponent (T : M → M) (ν : Measure M) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ᵐ x ∂ν, lam ∈ exponentsAt I T x ∧ ∀ χ ∈ exponentsAt I T x, 0 < χ → lam ≤ χ

theorem IsSmallestPositiveExponent.hasPositiveExponent {T : M → M} {ν : Measure M} {lam : ℝ}
    (h : IsSmallestPositiveExponent I T ν lam) : HasPositiveExponent I T ν :=
  h.2.mono fun _ hx => ⟨lam, hx.1, h.1⟩

variable [FiniteDimensional ℝ E] [BorelSpace M]
  [CompactSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Theorem 5.1** (Oseledets), in the form stated in the paper, for the derivative cocycle of a
`C¹` diffeomorphism `T` of the compact Riemannian manifold `M` and any `T`-invariant probability
`ν`.  There are measurable, (a.e.) `T`-invariant functions `k : M → ℕ` and
`χ : M → ℕ → ℝ` (the paper's `χ_{i+1}`) such that for `ν`-a.e. `x`:
`k x ≤ dim M`, `χ x 0 < ⋯ < χ x (k x - 1)`, every `v ≠ 0` has a Lyapunov exponent (the limit
(4.1) exists) equal to some `χ x i`, and every `χ x i`, `i < k x`, is attained.

To be derived from `ErgodicTheory.oseledets_splitting` (applied to the ergodic components, or
from the non-ergodic version) through a measurable trivialisation of `TM`. -/
theorem oseledets_lyapunov (T : M ≃ₘ^1⟮I, I⟯ M) (ν : Measure M) [IsProbabilityMeasure ν]
    (_hν : MeasurePreserving T ν ν) (herg : Ergodic T ν) :
    ∃ (k : M → ℕ) (χ : M → ℕ → ℝ),
      Measurable k ∧ (∀ i, Measurable fun x => χ x i) ∧
      (∀ᵐ x ∂ν, k (T x) = k x ∧ ∀ i, χ (T x) i = χ x i) ∧
      ∀ᵐ x ∂ν, k x ≤ Module.finrank ℝ E ∧ StrictMonoOn (χ x) (Iio (k x)) ∧
        (∀ v : TangentSpace I x, v ≠ 0 → ∃ i < k x, HasLyapunovExp I T x v (χ x i)) ∧
        (∀ i < k x, ∃ v : TangentSpace I x, v ≠ 0 ∧ HasLyapunovExp I T x v (χ x i)) := by
  exact Oseledets.lyapunov_ergodic I T ν herg

/-- A field of subspaces `x ↦ V x ⊆ T_xM` is measurable if its graph
`{(x,v) ∈ TM ; v ∈ V x}` is a Borel subset of the tangent bundle (for closed-valued fields this
is equivalent to Effros measurability, i.e. to measurability in a measurable trivialisation). -/
def MeasurableSubspaceField (V : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  @MeasurableSet (TangentBundle I M) (borel _) {p | p.2 ∈ V p.1}

/-- **Theorem 5.1, ergodic splitting form.**  For an ergodic invariant probability `μ` of the
`C¹` diffeomorphism `T` there are exponents `lam 0 > lam 1 > ⋯ > lam (k-1)` and a measurable
field of subspaces `x ↦ Esp i x ⊆ T_xM` such that for `μ`-a.e. `x`:
`T_xM = ⨁ᵢ Esp i x`, each `Esp i x ≠ 0`, `D_xT (Esp i x) = Esp i (T x)`, and every nonzero
`v ∈ Esp i x` has forward exponent `lam i` and backward exponent `-lam i`
(`(1/n) log ‖D_x T^{-n} v‖ → -lam i`).  This mirrors `ErgodicTheory.oseledets_splitting`
(same ordering convention: `StrictAnti lam`). -/
theorem oseledets_splitting_manifold (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ) :
    ∃ (k : ℕ) (lam : Fin k → ℝ) (Esp : Fin k → (x : M) → Submodule ℝ (TangentSpace I x)),
      StrictAnti lam ∧ (∀ i, MeasurableSubspaceField I (Esp i)) ∧
      ∀ᵐ x ∂μ,
        DirectSum.IsInternal (fun i => Esp i x) ∧ (∀ i, Esp i x ≠ ⊥) ∧
        (∀ i, (Esp i x).map (mfderiv I I T x : TangentSpace I x →ₗ[ℝ] TangentSpace I (T x)) =
          Esp i (T x)) ∧
        ∀ i, ∀ v ∈ Esp i x, v ≠ 0 →
          HasLyapunovExp I T x v (lam i) ∧ HasLyapunovExp I T.symm x v (-lam i) := by
  classical
  have : Nonempty M := nonempty_of_isProbabilityMeasure μ
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := by
    obtain ⟨g, hg, hm⟩ :=
      (inferInstance : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
    exact ⟨g, hg.continuous, hm⟩
  obtain ⟨e⟩ := exists_borelTangentCoordinates I (M := M)
  let d := Module.finrank ℝ E
  let J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let S := T.toHomeomorph.toMeasurableEquiv
  let A := e.matrixDerivative J T
  have hA : Measurable A := by
    rw [BorelSpace.measurable_eq (α := M)]
    exact e.measurable_matrixDerivative J T.contMDiff
  have hiA : ErgodicTheory.IntegrableLogNorm A μ :=
    e.integrableLogNorm_matrixDerivative J μ T.contMDiff
  have hinvA : ErgodicTheory.IntegrableLogNorm (fun x => (A x)⁻¹) μ := by
    change Integrable (fun x => Real.posLog ‖(A x)⁻¹‖) μ
    have hi := hμ.integrable_comp_of_integrable
      (e.integrableLogNorm_matrixDerivative J μ T.symm.contMDiff)
    change Integrable (fun x => Real.posLog ‖e.matrixDerivative J T.symm (T x)‖) μ at hi
    simpa only [A, e.matrixDerivative_inv J] using hi
  obtain ⟨k, lam, F, hlam, hFm, hF⟩ := ErgodicTheory.oseledets_splitting
    (T := S) herg A (e.matrixDerivative_det_ne_zero J T) hA hiA hinvA
  let Q := e.euclideanCoordinates J
  let Esp := fun i x => (F i x).map (Q x).symm.toLinearEquiv.toLinearMap
  have hQmem (i) (x) (v : TangentSpace I x) : v ∈ Esp i x ↔ Q x v ∈ F i x := by
    constructor
    · rintro ⟨w, hw, h⟩
      have heq : (Q x).symm w = v := h
      rw [← heq, ContinuousLinearEquiv.apply_symm_apply]
      exact hw
    · intro h
      exact ⟨Q x v, h, (Q x).symm_apply_apply v⟩
  refine ⟨k, lam, Esp, hlam, ?_, ?_⟩
  · intro i
    unfold MeasurableSubspaceField
    borelize M E (TangentBundle I M) (M × E)
    have hbase : Measurable (fun p : TangentBundle I M => p.proj) :=
      (FiberBundle.continuous_proj E (TangentSpace I)).measurable
    have hcoordinate : Measurable (fun p : TangentBundle I M => Q p.proj p.2) :=
      J.continuous.measurable.comp (continuous_snd.measurable.comp e.measurable_forward)
    have hprojection : Measurable (fun y => ErgodicTheory.orthProjMatrix (F i y)) := hFm i
    have hmatrix : Measurable (fun p : TangentBundle I M =>
        ErgodicTheory.orthProjMatrix (F i p.proj)) := hprojection.comp hbase
    have heval : Measurable (fun p : TangentBundle I M =>
        Matrix.toEuclideanCLM (𝕜 := ℝ) (ErgodicTheory.orthProjMatrix (F i p.proj)) (Q p.proj p.2)) :=
      Continuous.measurable2
        (c := fun (B : Matrix (Fin d) (Fin d) ℝ) v => Matrix.toEuclideanCLM (𝕜 := ℝ) B v)
        Matrix.continuous_uncurry_toEuclideanCLM hmatrix hcoordinate
    have hgraph := measurableSet_eq_fun heval hcoordinate
    convert hgraph using 1
    ext p
    simp [hQmem, ErgodicTheory.orthProjMatrix, Submodule.starProjection_eq_self_iff]
  · filter_upwards [hF] with x hx
    obtain ⟨hsum, hnonzero, hequiv, hlimits⟩ := hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      let L := (Q x).symm.toLinearEquiv
      refine ⟨L.toLinearMap.iSupIndep_map L.injective hsum.submodule_iSupIndep, ?_⟩
      change (⨆ i, (F i x).map L.toLinearMap) = ⊤
      rw [← Submodule.map_iSup, hsum.submodule_iSup_eq_top, Submodule.map_top,
        LinearMap.range_eq_top.mpr L.surjective]
    · intro i hzero
      apply hnonzero i
      have hmap := congrArg (Submodule.map (Q x).toLinearEquiv.toLinearMap) hzero
      change ((F i x).map (Q x).symm.toLinearEquiv.toLinearMap).map
        (Q x).toLinearEquiv.toLinearMap = _ at hmap
      rw [← Submodule.map_comp] at hmap
      have hId : (Q x).toLinearEquiv.toLinearMap.comp (Q x).symm.toLinearEquiv.toLinearMap =
          LinearMap.id := by
        apply LinearMap.ext
        intro w
        exact (Q x).apply_symm_apply w
      simpa [hId] using hmap
    · intro i
      let L := (Q x).symm.toLinearEquiv.toLinearMap
      let L' := (Q (T x)).symm.toLinearEquiv.toLinearMap
      let D := (mfderiv I I T x).toLinearMap
      let B := (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap
      have hlin : D.comp L = L'.comp B := by
        ext v
        apply (Q (T x)).injective
        change Q (T x) (mfderiv I I T x ((Q x).symm v)) = Q (T x) ((Q (T x)).symm (B v))
        rw [ContinuousLinearEquiv.apply_symm_apply]
        simpa [A, B, Q] using (e.matrixDerivative_apply_coordinates J T x ((Q x).symm v)).symm
      change ((F i x).map L).map D = (F i (S x)).map L'
      rw [← Submodule.map_comp, hlin, Submodule.map_comp, hequiv i]
    · intro i v hv hv0
      have hq0 : Q x v ≠ 0 := fun hz => hv0 ((Q x).injective (by simpa using hz))
      obtain ⟨hf, hb⟩ := hlimits i (Q x v) ((hQmem i x v).mp hv) hq0
      have hDeriv (f g : M → M) (hinverse : Function.LeftInverse g f)
          (hf : ContMDiff I I 1 f) (hg : ContMDiff I I 1 g) (n : ℕ) :
          mfderiv I I (f^[n]) x v ≠ 0 := by
        intro hz
        have hcomp := mfderiv_comp_apply x
          ((hg.iterate n).mdifferentiable (by simp) ((f^[n]) x))
          ((hf.iterate n).mdifferentiable (by simp) x) v
        rw [show (g^[n]) ∘ (f^[n]) = id from funext (hinverse.iterate n),
          mfderiv_id, ContinuousLinearMap.id_apply, hz, map_zero] at hcomp
        exact hv0 hcomp
      refine ⟨?_, ?_⟩
      · apply (e.tendsto_log_norm_euclidean_iff J (fun n => (T^[n]) x)
          (fun n => mfderiv I I (T^[n]) x v)
          (hDeriv T T.symm T.symm_apply_apply T.contMDiff T.symm.contMDiff) (lam i)).mp
        refine hf.congr fun n => ?_
        change (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (ErgodicTheory.cocycle (e.matrixDerivative J T) T n x) (Q x v)‖ = _
        rw [e.cocycle_eq_matrixDerivative_iterate J T.contMDiff,
          e.matrixDerivative_apply_coordinates J]
      · apply (e.tendsto_log_norm_euclidean_iff J (fun n => (T.symm^[n]) x)
          (fun n => mfderiv I I (T.symm^[n]) x v)
          (hDeriv T.symm T T.apply_symm_apply T.symm.contMDiff T.contMDiff) (-lam i)).mp
        refine hb.congr fun n => ?_
        change (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (ErgodicTheory.cocycle (e.matrixDerivative J T) T n ((⇑T.symm)^[n] x))⁻¹
          (Q x v)‖ = _
        rw [e.cocycle_inv_eq_matrixDerivative_symm_iterate J,
          e.matrixDerivative_apply_coordinates J]

end RenormalisationCLT.Pesin
