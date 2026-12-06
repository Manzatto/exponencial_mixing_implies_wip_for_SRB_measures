import RenormalisationCLT.Pesin.Maldonado.Lemma52Data
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52TargetRestriction
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52TransportConditionals
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Plaques

/-! Transfer the box product comparison to the complete pulled-back crossings. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds}
  {B : BoxFamily M du ds} {τ ξ r l ε s D γ ρ : ℝ}

set_option maxHeartbeats 500000 in
/-- Each chosen terminal plaque intersects the set of good endpoints. When
such a plaque crosses a source piece completely, its product comparison
passes to the conditional measures on the source pieces. -/
theorem exists_lemma52_crossing_comparison
    (hT : MeasurePreserving T μ μ) (n : ℕ)
    (P : UnstablePieces C τ ε ρ) (hP : Nonempty P.Ξ)
    (q : P.K → P.Ξ) (hq : @Measurable _ _ _ P.mΞ q)
    (hFiber : ∀ w, P.piece w = Subtype.val '' (q ⁻¹' {w}))
    (hB : IsGoodBoxFamily C τ s D γ l r ξ B) (hξ : 0 < ξ)
    (Q : PlaqueDisintegration C B ξ r l τ) (hQ : Nonempty Q.Ξ)
    (j : Fin B.N) {E : Set M} (hE : MeasurableSet E) (hEbox : E ⊆ B.box C ξ r j)
    (hCross : ∀ a, (E ∩ B.plaqueOf C ξ r τ (Q.boxIndex a) (Q.ctr a)).Nonempty →
      ∃ w, (⇑T.symm)^[n] '' B.plaqueOf C ξ r τ (Q.boxIndex a) (Q.ctr a) ⊆ P.piece w)
    {ι : Type*} (Cell : ι → Set M) (hCell : ∀ i, MeasurableSet (Cell i))
    (ratio : ι → ℝ≥0∞) (hFinite : ∀ i, ratio i ≠ ∞) (a : ℝ)
    (hRatio : letI := Q.mΞ; ∀ i, ∀ᵐ w ∂Q.quotient,
      Q.boxIndex w = j → ApproxMul a (Q.kernel w (Cell i)) (ratio i)) :
    ∃ V : Set M, MeasurableSet V ∧ V ⊆ B.box C ξ r j ∧ μ ((E ∩ Q.carrier) \ V) = 0 ∧
      (letI := P.mΞ; ∀ i, ∀ᵐ w ∂P.ζ,
        ApproxMul a (P.cond w ((⇑T)^[n] ⁻¹' (Cell i ∩ V))) (ratio i * P.cond w ((⇑T)^[n] ⁻¹' V))) := by
  let : MeasurableSpace P.Ξ := P.mΞ
  let : MeasurableSpace Q.Ξ := Q.mΞ
  let : IsMarkovKernel P.cond := P.cond_isMarkov
  let : IsMarkovKernel Q.kernel := Q.isMarkovKernel_kernel
  have hζ : P.ζ univ < ∞ := by
    have h := P.disint univ MeasurableSet.univ
    simp only [univ_inter, measure_univ, lintegral_const, one_mul] at h
    rw [← h]
    exact measure_lt_top μ _
  let : IsFiniteMeasure P.ζ := ⟨hζ⟩
  obtain ⟨idx, hIdx, hIdxEq⟩ := (MeasurableEmbedding.subtype_coe P.measurableSet_K).exists_measurable_extend hq
    (fun _ => hP)
  have hIdxW (w : P.Ξ) (x : M) (hx : x ∈ P.piece w) : idx x = w := by
    rw [hFiber w] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (congrFun hIdxEq y).trans (mem_singleton_iff.mp hy)
  obtain ⟨G, V, hG, hV, hVeq, hVnull, hVmeet, hVdisint⟩ := Q.exists_crossing_carrier hQ hE
  let W (w : G) := B.plaqueOf C ξ r τ (Q.boxIndex w) (Q.ctr w)
  let κ : Kernel G M := Q.kernel.comap Subtype.val measurable_subtype_coe
  let ω := Q.quotient.comap (Subtype.val : G → Q.Ξ)
  have hBox (w : G) : Q.boxIndex w = j := by
    obtain ⟨y, hyE, hyW⟩ := hVmeet w w.2
    by_contra hne
    exact (Set.disjoint_left.mp (hB.disjoint hne)) hyW.2 (hEbox hyE)
  have hWV (w : G) : W w ⊆ V := by
    rw [hVeq]
    exact subset_iUnion W w
  have hVBox : V ⊆ B.box C ξ r j := by
    rw [hVeq]
    refine iUnion_subset fun w y hy => ?_
    rw [← hBox w]
    exact hy.2
  have hWk (w : G) : ∃ v, (⇑T.symm)^[n] '' W w ⊆ P.piece v := hCross _ (hVmeet w w.2)
  choose tag hTag using hWk
  have hInv := (show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n
  have hVS : (⇑T)^[n] ⁻¹' V ⊆ P.K := by
    intro x hx
    have hxV : (⇑T)^[n] x ∈ V := hx
    rw [hVeq] at hxV
    obtain ⟨w, hw⟩ := mem_iUnion.mp hxV
    exact P.piece_subset_K (tag w) (hTag w ⟨_, hw, hInv x⟩)
  refine ⟨V, hV, hVBox, hVnull, fun i => ?_⟩
  have hRatio' : ∀ᵐ w : G ∂ω, ApproxMul a (κ w (Cell i ∩ V)) (ratio i * κ w V) := by
    have h' := (ae_restrict_iff_subtype hG).mp ((hRatio i).filter_mono (ae_mono Measure.restrict_le_self))
    refine h'.mono fun w hw => ?_
    change ApproxMul a (Q.kernel w (Cell i ∩ V)) (ratio i * Q.kernel w V)
    have hSupp : ∀ᵐ y ∂Q.kernel w, y ∈ V := (Q.support w).mono fun y hy => hWV w hy
    have hMass : Q.kernel w V = 1 := (mem_ae_iff_prob_eq_one hV).mp hSupp
    have hEq : Cell i ∩ V =ᵐ[Q.kernel w] Cell i :=
      hSupp.mono fun y hy => by simp only [mem_inter_iff, hy, and_true]
    rw [measure_congr hEq, hMass, mul_one]
    exact hw (hBox w)
  exact ae_approxMul_on_pulled_selected_crossings μ hT n P.ζ ω P.cond κ hIdx tag W hV
    ((hCell i).inter hV) hVS inter_subset_right P.disint hVdisint
    (fun w => (P.cond_piece w).mono fun y hy => hIdxW w y hy)
    (fun w => (hB.isPathConnected_measurableSet_plaqueOf hξ (Q.centers w).1.1).2)
    (fun w => Q.support w) (fun w y hy => hIdxW (tag w) _ (hTag w (mem_image_of_mem _ hy)))
    (hFinite i) hRatio'

end RenormalisationCLT.Pesin.Maldonado
