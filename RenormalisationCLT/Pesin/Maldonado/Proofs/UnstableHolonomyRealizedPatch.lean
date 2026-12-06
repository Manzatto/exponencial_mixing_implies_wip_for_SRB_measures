import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyExactPartner
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyPatchCoordinates

/-! From a realized backward tube to a local model that covers the exact holonomy. -/

open Set Metric MeasureTheory Manifold Bundle
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ} (C : LyapunovCharts T μ lam δ du ds)
  [MeasurableSpace (Eu ds)] [BorelSpace (Eu ds)]

include hRiem in
/-- Given a small realized tube of the source, the exact partner can be
read on the opposite backward graph, which fills the image of the model
patch with a margin. -/
theorem exists_realized_model_patch_of_backward_approach
    {p : Eu ds → M} (hp : ContMDiff 𝓘(ℝ, Eu ds) I 1 p)
    (hBound : ∀ R > (0 : ℝ), ∃ D > (0 : ℝ), ∀ x ∈ closedBall (0 : Eu ds) R, ∀ w : Eu ds,
      ‖mfderiv 𝓘(ℝ, Eu ds) I p x w‖ ≤ D * ‖w‖)
    {τ σ D ρ r t m B J G : ℝ} (hτ : 0 < τ) (hD : 0 ≤ D) (hDτ : D < τ ^ 2 / 4)
    (hσ : 2 * δ ≤ σ) (hρ : 0 < ρ) (hm : 0 < m)
    (hSize : 24 * ρ ≤ m * t) (hSmall : G * (t / 3) < r)
    {w z : M} (hw : w ∈ C.pesinSet τ) (n : ℕ) {a₁ a₂ : Eu du}
    {K : Set (Eu ds)} {h : Eu ds → Eu ds} (hSrc : ∀ a ∈ K, (a₂, h a) ∈ (C.chart z).source)
    (hNear : ∀ a ∈ K, ∀ i ≤ n, dist ((⇑T.symm)^[i] (C.chart z (a₂, h a)))
      ((⇑T.symm)^[i] (C.chart z (a₁, a))) ≤ D * Real.exp (-σ * i))
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds)
    (hTransition : ∀ q ∈ (C.chart w).source,
      A q + v ∈ (C.chart z).source ∧ C.chart z (A q + v) = C.chart w q)
    {g₁ g₂ : Eu ds → Eu du} (e₁ e₂ φ : Eu ds ≃ₜ Eu ds) (L : Eu ds ≃L[ℝ] Eu ds)
    {c : Eu ds}
    (hB₀ : 0 ≤ B)
    (hL : ∀ a, m * ‖a‖ ≤ ‖L a‖ ∧ ‖L a‖ ≤ B * ‖a‖)
    (hRead : ∀ a, φ (e₁ a) = L (a - c))
    (he₁ : ContDiff ℝ 1 e₁.symm) (he₂ : ContDiff ℝ 1 e₂)
    (hG : 0 ≤ G) (hLip : ∀ a, dist (e₁ a) (e₁ c) ≤ G * dist a c)
    (hNorm : ∀ a, pullEDist I p (e₁ c) a ≤ ENNReal.ofReal (4 * ρ) → ‖φ a‖ ≤ 8 * ρ)
    (hLower : ∀ a, pullEDist I p (e₁ c) a ≤ ENNReal.ofReal (4 * ρ) →
      ENNReal.ofReal (dist (φ a) 0 / 2) ≤ pullEDist I p (e₁ c) a)
    (hUpper : ∀ a b, φ a ∈ ball 0 (24 * ρ) → φ b ∈ ball 0 (24 * ρ) →
      pullEDist I p a b ≤ ENNReal.ofReal (2 * dist (φ a) (φ b)))
    (hTube : let x := (⇑T.symm)^[n] w
      ∀ a ∈ ball c t, ∀ j ≤ n,
        ‖C.fwd x j (g₁ a, a)‖ ≤ 3 / 4 * C.rad ((⇑T)^[j] x) ∧
        C.chart ((⇑T)^[j] x) (C.fwd x j (g₁ a, a)) = (⇑T)^[j] (C.chart x (g₁ a, a)))
    (hTerminal : let x := (⇑T.symm)^[n] w
      ∀ a ∈ ball c t, C.chart w (C.fwd x n (g₁ a, a)) = C.chart z (a₁, e₁ a))
    (hGraph : let x := (⇑T.symm)^[n] w
      ∀ q : Coord du ds, q.1 = g₂ q.2 ↔ (A (C.fwd x n q) + v).1 = a₂)
    (he : let x := (⇑T.symm)^[n] w
      ∀ b, e₂ b = (A (C.fwd x n (g₂ b, b)) + v).2)
    (hShift : B * ((τ⁻¹ * D) * Real.exp (-(σ - δ) * n)) ≤ ρ / 4)
    (hDet : ∀ a, pullEDist I p (e₁ c) a < ENNReal.ofReal (2 * ρ) →
      |LinearMap.det (fderiv ℝ (e₁.symm.trans e₂) a : Eu ds →ₗ[ℝ] Eu ds)| ≤ J) :
    ∃ (U : Set (Eu ds)) (f : Eu ds → Eu ds) (D : Eu ds → Eu ds →L[ℝ] Eu ds),
      MeasurableSet U ∧ U ⊆ ball (e₁ c) r ∧
      (∀ a ∈ U, pullEDist I p (e₁ c) a < ENNReal.ofReal (2 * ρ)) ∧
      InjOn f U ∧ (∀ a ∈ U, HasFDerivWithinAt f (D a) U a) ∧
      (∀ a ∈ U, |LinearMap.det (D a : Eu ds →ₗ[ℝ] Eu ds)| ≤ J) ∧
      ∀ a ∈ K, pullEDist I p (e₁ c) a ≤ ENNReal.ofReal ρ → h a ∈ f '' U := by
  have hB : 0 < t := pos_of_mul_pos_right ((mul_pos (by norm_num : (0 : ℝ) < 24) hρ).trans_le hSize) hm.le
  have hReadBound {a : Eu ds} (ha : pullEDist I p (e₁ c) a ≤ ENNReal.ofReal (4 * ρ)) :
      ‖e₁.symm a - c‖ ≤ t / 3 :=
    norm_model_parameter_sub_le_of_intrinsic_close hm hSize hRead (fun x => (hL x).1) hNorm ha
  refine local_model_patch_of_intrinsic_comparison hp hBound hρ e₁ e₂ φ hLower hUpper
    ?_ he₁ he₂ hDet ?_
  · intro a ha
    have h2 : pullEDist I p (e₁ c) a ≤ ENNReal.ofReal (4 * ρ) := ha.le.trans
      (ENNReal.ofReal_le_ofReal (by linarith only [hρ]))
    have h := hLip (e₁.symm a)
    rw [e₁.apply_symm_apply, dist_eq_norm (e₁.symm a)] at h
    exact mem_ball.mpr (h.trans_lt ((mul_le_mul_of_nonneg_left (hReadBound h2) hG).trans_lt hSmall))
  · intro a ha hAa
    have h4 : pullEDist I p (e₁ c) a ≤ ENNReal.ofReal (4 * ρ) := hAa.trans
      (ENNReal.ofReal_le_ofReal (by linarith only [hρ]))
    have hb : e₁.symm a ∈ ball c t := mem_ball.mpr (by
      rw [dist_eq_norm]
      exact (hReadBound h4).trans_lt (by linarith only [hB]))
    have hTerminal' := hTerminal (e₁.symm a) hb
    rw [e₁.apply_symm_apply] at hTerminal'
    obtain ⟨b', hb', hDiff⟩ := exists_exact_partner_stable_read (I := I) C hτ hD hDτ hσ hw n
      (g₁ (e₁.symm a), e₁.symm a) (hTube _ hb)
      (fun i hi => by rw [hTerminal']; exact hNear a ha i hi)
      A v hTransition (hSrc a ha) rfl hGraph e₂ he
    refine ⟨b', hb', ?_⟩
    exact (dist_normalized_source_le_of_stable_error hRead (fun x => (hL x).2)).trans
      ((mul_le_mul_of_nonneg_left hDiff hB₀).trans hShift)

end RenormalisationCLT.Pesin.Maldonado
