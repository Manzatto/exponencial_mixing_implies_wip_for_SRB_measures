import RenormalisationCLT.Pesin.Charts.ParameterGramSchmidt

/-! Correctness of Gram–Schmidt for a specified positive quadratic form. -/

open Set InnerProductSpace
open scoped InnerProductSpace

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

private def GramCopy (V : Type*) := ULift.{0} V

private instance {S : Type*} [AddCommGroup S] : AddCommGroup (GramCopy S) :=
  inferInstanceAs (AddCommGroup (ULift.{0} S))

private instance {S : Type*} [AddCommGroup S] [Module ℝ S] : Module ℝ (GramCopy S) :=
  inferInstanceAs (Module ℝ (ULift.{0} S))

private def gramCopyDown (v : GramCopy V) : V := ULift.down v

set_option linter.style.haveILetI false in
/-- The parametrized Gram–Schmidt formula is orthonormal for the specified
positive form and preserves the span of the input vectors. -/
theorem gramSchmidtNormedWith_spec (G : V →L[ℝ] V) (f : Fin k → V)
    (hSymm : ∀ u v, gramScalar G u v = gramScalar G v u)
    (hPos : ∀ u ≠ 0, 0 < gramScalar G u u) (hf : LinearIndependent ℝ f) :
    (∀ i, 0 < gramScalar G (gramSchmidtWith G f i) (gramSchmidtWith G f i)) ∧
    (∀ i j, gramScalar G (gramSchmidtNormedWith G f i) (gramSchmidtNormedWith G f j) =
      if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range (gramSchmidtNormedWith G f)) = Submodule.span ℝ (Set.range f) := by
  let W := GramCopy V
  let up : V ≃ₗ[ℝ] W := (ULift.moduleEquiv : W ≃ₗ[ℝ] V).symm
  let c : InnerProductSpace.Core ℝ W :=
    { inner := fun u v => gramScalar G (gramCopyDown u) (gramCopyDown v)
      conj_inner_symm := fun u v => hSymm _ _
      re_inner_nonneg := by
        intro u
        change 0 ≤ gramScalar G (gramCopyDown u) (gramCopyDown u)
        by_cases h : (gramCopyDown u) = 0
        · simp [h, gramScalar]
        · exact (hPos _ h).le
      add_left := fun u v w => by
        change gramScalar G ((gramCopyDown u) + (gramCopyDown v)) (gramCopyDown w) = _
        simp [gramScalar, inner_add_left]
      smul_left := fun u v a => by
        change gramScalar G (a • (gramCopyDown u)) (gramCopyDown v) = a * gramScalar G (gramCopyDown u) (gramCopyDown v)
        simp [gramScalar, real_inner_smul_left]
      definite := by
        intro u hu
        by_contra! h
        have h' : (gramCopyDown u) ≠ 0 := fun hv => h (show (u : ULift.{0} V) = 0 from ULift.ext hv)
        exact (hPos _ h').ne' hu }
  letI : InnerProductSpace.Core ℝ W := c
  letI : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : SeminormedAddCommGroup W := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ W := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ W)
  let e (i : Fin k) := up (f i)
  have he : LinearIndependent ℝ e := hf.map' up.toLinearMap (LinearMap.ker_eq_bot.mpr up.injective)
  have hnorm (v : W) : ‖v‖ ^ 2 = gramScalar G (gramCopyDown v) (gramCopyDown v) := by
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) v
  have hLift (i : Fin k) : gramSchmidt ℝ e i = up (gramSchmidtWith G f i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [eq_sub_of_add_eq (gramSchmidt_def'' ℝ e i).symm, gramSchmidtWith.eq_1, map_sub, map_sum]
      congr 1
      rw [Finset.sum_subtype (p := fun j : Fin k => j ∈ Set.Iio i) (Finset.Iio i)
        (fun j => Finset.mem_Iio)]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hj : (j : Fin k) < i := j.property
      rw [ih j hj, RCLike.ofReal_real_eq_id, id_eq, hnorm, map_smul]
      rfl
  have hLiftNormed (i : Fin k) : gramSchmidtNormed ℝ e i = up (gramSchmidtNormedWith G f i) := by
    rw [gramSchmidtNormed, gramSchmidtNormedWith, hLift, map_smul]
    have h := hnorm (up (gramSchmidtWith G f i))
    change ‖up (gramSchmidtWith G f i)‖ ^ 2 =
      gramScalar G (gramSchmidtWith G f i) (gramSchmidtWith G f i) at h
    rw [← h, Real.sqrt_sq (norm_nonneg _), RCLike.ofReal_real_eq_id, id_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change 0 < gramScalar G (gramCopyDown (up (gramSchmidtWith G f i)))
      (gramCopyDown (up (gramSchmidtWith G f i)))
    rw [← hnorm, ← hLift]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i he))
  · intro i j
    have h := (orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal he)) i j
    rw [hLiftNormed, hLiftNormed] at h
    exact h
  · apply (Submodule.map_injective_of_injective up.injective)
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    have hFun : (fun i => up (gramSchmidtNormedWith G f i)) = gramSchmidtNormed ℝ e :=
      funext fun i => (hLiftNormed i).symm
    change Submodule.span ℝ (Set.range (fun i => up (gramSchmidtNormedWith G f i))) =
      Submodule.span ℝ (Set.range e)
    rw [hFun]
    exact (span_gramSchmidtNormed_range (𝕜 := ℝ) e).trans (span_gramSchmidt ℝ e)

end RenormalisationCLT.PesinCharts
