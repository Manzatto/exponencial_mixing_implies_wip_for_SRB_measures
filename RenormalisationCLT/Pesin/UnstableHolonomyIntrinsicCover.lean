import RenormalisationCLT.Pesin.UnstableHolonomyIntrinsicBalls
import RenormalisationCLT.Pesin.UnstableHolonomyCover

/-! From local approximations on transverse intrinsic balls to measure domination. -/

open Set Metric MeasureTheory MeasureTheory.Measure Manifold Bundle
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- To compare the holonomy with transverse Lebesgue measure, it suffices to
find local model maps at each centre. The intrinsic packing supplies the
bounded-overlap covers uniformly over the chosen backwards time. -/
theorem restrict_absolutelyContinuous_of_intrinsic_model_holonomy
    (ν : Measure F) [IsAddHaarMeasure ν] {A B : Set F}
    (hA : IsCompact A) (hB : IsCompact B) [(ν.restrict B).WeaklyRegular]
    {h : F → F} (hh : Measurable h) (hCont : ContinuousOn h A) (hBA : B ⊆ h '' A) (J : ℝ)
    (hLocal : ∀ {K : Set F}, IsCompact K → K ⊆ A → ∀ r > (0 : ℝ),
      ∃ p : F → M, ∃ ρ > (0 : ℝ), ContMDiff 𝓘(ℝ, F) I 1 p ∧
        (∀ R > (0 : ℝ), ∃ D > (0 : ℝ), ∀ x ∈ closedBall (0 : F) R, ∀ w : F,
          ‖mfderiv 𝓘(ℝ, F) I p x w‖ ≤ D * ‖w‖) ∧
        (∀ c ∈ K, ∃ φ : F → F, ∀ x ∈ K, pullEDist I p c x < ENNReal.ofReal (4 * ρ) →
          ∀ y ∈ K, pullEDist I p c y < ENNReal.ofReal (4 * ρ) →
            ENNReal.ofReal (dist (φ x) (φ y) / 2) ≤ pullEDist I p x y ∧
              pullEDist I p x y ≤ ENNReal.ofReal (2 * dist (φ x) (φ y))) ∧
        ∀ c ∈ K, ∃ (U : Set F) (f : F → F) (D : F → F →L[ℝ] F),
          MeasurableSet U ∧ U ⊆ ball c r ∧
          (∀ x ∈ U, pullEDist I p c x < ENNReal.ofReal (2 * ρ)) ∧
          InjOn f U ∧ (∀ x ∈ U, HasFDerivWithinAt f (D x) U x) ∧
          (∀ x ∈ U, |LinearMap.det (D x : F →ₗ[ℝ] F)| ≤ J) ∧
          ∀ x ∈ K, pullEDist I p c x ≤ ENNReal.ofReal ρ → h x ∈ f '' U) :
    ν.restrict B ≪ (ν.restrict A).map h := by
  classical
  obtain ⟨m, hNets⟩ := exists_multiplicity_bound_of_local_intrinsic_charts (I := I) (F := F) (M := M)
  apply restrict_absolutelyContinuous_of_local_transverse_covers ν hA hB hh hCont J m
  intro W hW r hr
  let K := A ∩ h ⁻¹' W
  have hKclosed : IsClosed K := hCont.preimage_isClosed_of_isClosed hA.isClosed hW
  have hK : IsCompact K := hA.of_isClosed_subset hKclosed inter_subset_left
  obtain ⟨p, ρ, hρ, hp, hDer, hChart, hModel⟩ := hLocal hK inter_subset_left r hr
  obtain ⟨S, hSfin, hSK, hCover, hMult⟩ := hNets p hp hDer hK ρ hρ hChart
  let : Fintype S := hSfin.fintype
  let i := Fintype.equivFin S
  choose U f D hU hIn hClose hInj hD hDet hImg using fun j : Fin (Fintype.card S) =>
    hModel (i.symm j).val (hSK (i.symm j).property)
  refine ⟨Fintype.card S, U, f, D, hU, ?_, hInj, hD, hDet, ?_, ?_⟩
  · intro j x hx
    have hCentre : (i.symm j).val ∈ K := hSK (i.symm j).property
    exact ball_subset_thickening hCentre r (hIn j hx)
  · rintro y ⟨hyW, hyB⟩
    obtain ⟨x, hxA, rfl⟩ := hBA hyB
    have hxK : x ∈ K := ⟨hxA, hyW⟩
    obtain ⟨c, hc, hxc⟩ := hCover x hxK
    let j := i ⟨c, hc⟩
    have hc' : (i.symm j).val = c := congrArg Subtype.val (i.symm_apply_apply _)
    have hxj : pullEDist I p (i.symm j).val x ≤ ENNReal.ofReal ρ := by
      rwa [hc', pullEDist_comm hp]
    exact mem_iUnion.mpr ⟨j, hImg j x hxK hxj⟩
  · intro x
    let Q := {j ∈ (Finset.univ : Finset (Fin (Fintype.card S))) | x ∈ U j}
    let R := S ∩ {z | pullEDist I p z x < ENNReal.ofReal (2 * ρ)}
    have hVal (j : Q) : (i.symm j.val).val ∈ R :=
      ⟨(i.symm j.val).property, hClose j x (Finset.mem_filter.mp j.property).2⟩
    let u (j : Q) : R := ⟨(i.symm j.val).val, hVal j⟩
    have hInjU : Function.Injective u := by
      intro j k he
      have hv := congrArg (fun z : R => z.val) he
      exact Subtype.ext (i.symm.injective (Subtype.ext hv))
    have : Finite R := (hSfin.inter_of_left _).to_subtype
    have h := Nat.card_le_card_of_injective u hInjU
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
    exact h.trans (hMult x)

end RenormalisationCLT.Pesin
