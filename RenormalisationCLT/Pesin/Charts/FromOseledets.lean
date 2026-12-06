import RenormalisationCLT.Pesin.Charts.PesinSets

/-!
# From the Oseledets splitting to Lyapunov norms and Pesin sets

* `obliqueProj U W = π_U (π_U + π_W)⁻¹` : the (matrix of the) projection onto `U` along `W`,
  built from the orthogonal projections, hence measurable for measurable subspace families
  (`measurable_obliqueProj`).  For complementary `U, W`: `obliqueProj_mem`,
  `sub_obliqueProj_mem`, `obliqueProj_of_mem_left/right`, `obliqueProj_add`.
* `exists_bound_of_tendsto_log` : `(1/n) log ‖fₙ‖ → c` gives `‖fₙ‖ ≤ C e^{(c+δ)n}`.
* `lyapunov_pesin_of_oseledets` : **main bridge** — for the matrix cocycle of
  `ErgodicTheory.oseledets_splitting_angle`, with `E^u = ⊕_{λᵢ > 0} Eᵢ`, `E^{cs} = ⊕_{λᵢ ≤ 0} Eᵢ`
  and any `0 < λ ≤ min_{λᵢ>0} λᵢ`, the projection `P = obliqueProj E^u E^{cs}` satisfies all
  hypotheses of `exists_lyapunov_norm`, so we get the tempered Lyapunov norms and the compact
  Pesin sets.
-/

open MeasureTheory Filter Topology Matrix ErgodicTheory Set
open scoped ENNReal Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace RenormalisationCLT.PesinCharts

variable {d : ℕ}

theorem act_orthProjMatrix (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (v : (EuclideanSpace ℝ (Fin d))) :
    act (orthProjMatrix K) v = K.starProjection v := by simp [act, orthProjMatrix]

/-- The projection onto `U` along `W`, as a matrix. -/
def obliqueProj (U W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  orthProjMatrix U * (orthProjMatrix U + orthProjMatrix W)⁻¹

private theorem inner_starProjection_self (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (v : (EuclideanSpace ℝ (Fin d))) :
    ⟪K.starProjection v, v⟫ = ‖K.starProjection v‖ ^ 2 := by
  have h := K.inner_starProjection_left_eq_right (K.starProjection v) v
  rw [Submodule.starProjection_eq_self_iff.2 (K.starProjection_apply_mem v)] at h
  rw [h, real_inner_self_eq_norm_sq]

theorem det_orthProj_add_ne_zero {U W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (h : IsCompl U W) :
    (orthProjMatrix U + orthProjMatrix W).det ≠ 0 := by
  set G := orthProjMatrix U + orthProjMatrix W
  have hker : ∀ v : (EuclideanSpace ℝ (Fin d)), act G v = 0 → v = 0 := by
    intro v hv
    have hGv : act G v = U.starProjection v + W.starProjection v := by
      simp only [G, act, map_add, _root_.add_apply]
      rw [← act, ← act, act_orthProjMatrix, act_orthProjMatrix]
    have h0 : ⟪act G v, v⟫ = ‖U.starProjection v‖ ^ 2 + ‖W.starProjection v‖ ^ 2 := by
      rw [hGv, inner_add_left, inner_starProjection_self, inner_starProjection_self]
    rw [hv, inner_zero_left] at h0
    have hu2 : ‖U.starProjection v‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖U.starProjection v‖, sq_nonneg ‖W.starProjection v‖]
    have hw2 : ‖W.starProjection v‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖U.starProjection v‖, sq_nonneg ‖W.starProjection v‖]
    have hU : U.starProjection v = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hu2)
    have hW : W.starProjection v = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hw2)
    have hvU : v ∈ Uᗮ := by
      simpa [hU] using U.sub_starProjection_mem_orthogonal v
    have hvW : v ∈ Wᗮ := by
      simpa [hW] using W.sub_starProjection_mem_orthogonal v
    have : v ∈ (U ⊔ W)ᗮ := by rw [← Submodule.inf_orthogonal]; exact ⟨hvU, hvW⟩
    rw [h.sup_eq_top, Submodule.top_orthogonal_eq_bot] at this
    exact (Submodule.mem_bot ℝ).1 this
  have hinj : Function.Injective G.mulVec := by
    intro y₁ y₂ hy
    have h1 : act G (WithLp.toLp 2 (y₁ - y₂)) = 0 := by
      change WithLp.toLp 2 (G *ᵥ (y₁ - y₂)) = 0
      rw [Matrix.mulVec_sub, hy, sub_self]; rfl
    have h2 := hker _ h1
    have : y₁ - y₂ = 0 := by
      have := congrArg WithLp.ofLp h2; simpa using this
    exact sub_eq_zero.1 this
  exact ((Matrix.isUnit_iff_isUnit_det G).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero

section Oblique

variable {U W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (h : IsCompl U W)
include h

private theorem decomp (v : (EuclideanSpace ℝ (Fin d))) :
    v = act (obliqueProj U W) v +
      W.starProjection (act (orthProjMatrix U + orthProjMatrix W)⁻¹ v) := by
  set G := orthProjMatrix U + orthProjMatrix W
  have hG := det_orthProj_add_ne_zero h
  conv_lhs => rw [← act_act_inv hG v]
  rw [obliqueProj, act_mul]
  simp only [G, act, map_add, _root_.add_apply]
  rw [← act, ← act, ← act, act_orthProjMatrix, act_orthProjMatrix]

theorem obliqueProj_mem (v : (EuclideanSpace ℝ (Fin d))) : act (obliqueProj U W) v ∈ U := by
  rw [obliqueProj, act_mul, act_orthProjMatrix]; exact U.starProjection_apply_mem _

theorem sub_obliqueProj_mem (v : (EuclideanSpace ℝ (Fin d))) : v - act (obliqueProj U W) v ∈ W := by
  have := decomp h v
  have e : v - act (obliqueProj U W) v =
      W.starProjection (act (orthProjMatrix U + orthProjMatrix W)⁻¹ v) :=
    sub_eq_of_eq_add' this
  rw [e]
  exact W.starProjection_apply_mem _

/-- If `v = u + w` with `u ∈ U`, `w ∈ W`, then the oblique projection of `v` is `u`. -/
theorem obliqueProj_eq_of_add {v u w : (EuclideanSpace ℝ (Fin d))} (hu : u ∈ U) (hw : w ∈ W) (hv : v = u + w) :
    act (obliqueProj U W) v = u := by
  have h1 := obliqueProj_mem h v
  have h2 := sub_obliqueProj_mem h v
  have hU : act (obliqueProj U W) v - u ∈ U := U.sub_mem h1 hu
  have hW : act (obliqueProj U W) v - u ∈ W := by
    have : act (obliqueProj U W) v - u = w - (v - act (obliqueProj U W) v) := by
      rw [hv]; abel
    rw [this]; exact W.sub_mem hw h2
  have := h.disjoint.le_bot ⟨hU, hW⟩
  exact sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 this)

theorem obliqueProj_of_mem_left {u : (EuclideanSpace ℝ (Fin d))} (hu : u ∈ U) : act (obliqueProj U W) u = u :=
  obliqueProj_eq_of_add h hu W.zero_mem (add_zero u).symm

theorem obliqueProj_of_mem_right {w : (EuclideanSpace ℝ (Fin d))} (hw : w ∈ W) : act (obliqueProj U W) w = 0 :=
  obliqueProj_eq_of_add h U.zero_mem hw (zero_add w).symm

theorem obliqueProj_eq_self_iff (v : (EuclideanSpace ℝ (Fin d))) : act (obliqueProj U W) v = v ↔ v ∈ U :=
  ⟨fun e => e ▸ obliqueProj_mem h v, obliqueProj_of_mem_left h⟩

theorem obliqueProj_eq_zero_iff (v : (EuclideanSpace ℝ (Fin d))) : act (obliqueProj U W) v = 0 ↔ v ∈ W := by
  refine ⟨fun e => ?_, obliqueProj_of_mem_right h⟩
  simpa [e] using sub_obliqueProj_mem h v

theorem obliqueProj_idem : obliqueProj U W * obliqueProj U W = obliqueProj U W := by
  apply Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) |>.injective
  ext1 v
  change act _ v = act _ v
  rw [act_mul, obliqueProj_of_mem_left h (obliqueProj_mem h v)]

end Oblique

/-- Equivariance of oblique projections under a linear map preserving both summands. -/
theorem obliqueProj_comm {U W U' W' : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (h : IsCompl U W) (h' : IsCompl U' W')
    (B : Matrix (Fin d) (Fin d) ℝ) (hU : ∀ u ∈ U, act B u ∈ U') (hW : ∀ w ∈ W, act B w ∈ W') :
    B * obliqueProj U W = obliqueProj U' W' * B := by
  apply Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) |>.injective
  ext1 v
  change act _ v = act _ v
  rw [act_mul, act_mul]
  symm
  refine obliqueProj_eq_of_add h' (hU _ (obliqueProj_mem h v))
    (hW _ (sub_obliqueProj_mem h v)) ?_
  rw [← map_add]; congr 1; abel

variable {X : Type*} [MeasurableSpace X]

theorem measurable_obliqueProj {U W : X → Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSubspace U)
    (hW : MeasurableSubspace W) : Measurable fun x => obliqueProj (U x) (W x) :=
  hU.mul (measurable_inv_matrix.comp (hU.add hW))

/-! ### Growth bounds from limits of exponents -/

theorem exists_bound_of_eventually {g h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hev : ∀ᶠ n in atTop, g n ≤ h n) : ∃ C, 0 ≤ C ∧ ∀ n, g n ≤ C * h n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set C := 1 + ∑ n ∈ Finset.range N, |g n| / h n
  have hs : 0 ≤ ∑ n ∈ Finset.range N, |g n| / h n :=
    Finset.sum_nonneg fun n _ => div_nonneg (abs_nonneg _) (hh n).le
  refine ⟨C, by positivity, fun n => ?_⟩
  by_cases hn : n < N
  · have h1 : |g n| / h n ≤ C :=
      (Finset.single_le_sum (f := fun n => |g n| / h n)
        (fun n _ => div_nonneg (abs_nonneg _) (hh n).le) (Finset.mem_range.2 hn)).trans
        (le_add_of_nonneg_left zero_le_one)
    calc g n ≤ |g n| := le_abs_self _
      _ = |g n| / h n * h n := by field_simp [(hh n).ne']
      _ ≤ C * h n := mul_le_mul_of_nonneg_right h1 (hh n).le
  · calc g n ≤ h n := hN n (not_lt.1 hn)
      _ ≤ C * h n := le_mul_of_one_le_left (hh n).le (le_add_of_nonneg_right hs)

/-- `(1/n) log ‖fₙ‖ → c` gives `‖fₙ‖ ≤ C e^{(c+δ)n}` for all `n`, with `C ≥ 0`. -/
theorem exists_bound_of_tendsto_log {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (f n)) atTop (𝓝 c)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ C * Real.exp ((c + δ) * n) := by
  refine exists_bound_of_eventually (fun n => Real.exp_pos _) ?_
  filter_upwards [(tendsto_order.1 hf).2 (c + δ) (by linarith), eventually_ge_atTop 1]
    with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [inv_mul_lt_iff₀ hn0] at hn
  exact (le_exp_log _).trans (Real.exp_le_exp.2 (by linarith))

/-! ### The bridge -/

variable {μ : Measure X} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}

private theorem iSup_bound {k : ℕ} {E : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin d))} (I : Finset (Fin k))
    (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (r : ℝ)
    (hE : ∀ i ∈ I, ∀ v ∈ E i, ∀ δ > 0, ∃ C, 0 ≤ C ∧ ∀ n : ℕ,
      ‖act (F n) v‖ ≤ C * Real.exp ((r + δ) * n))
    {v : (EuclideanSpace ℝ (Fin d))} (hv : v ∈ ⨆ i ∈ I, E i) :
    ∀ δ > 0, ∃ C, ∀ n : ℕ, ‖act (F n) v‖ ≤ C * Real.exp ((r + δ) * n) := by
  let motive : (EuclideanSpace ℝ (Fin d)) → Prop := fun v =>
    ∀ δ > 0, ∃ C, ∀ n : ℕ, ‖act (F n) v‖ ≤ C * Real.exp ((r + δ) * n)
  have h0 : motive 0 := fun δ _ => ⟨0, fun n => by simp⟩
  have hadd : ∀ x y, motive x → motive y → motive (x + y) := by
    intro x y hx hy δ hδ
    obtain ⟨C, hC⟩ := hx δ hδ
    obtain ⟨C', hC'⟩ := hy δ hδ
    refine ⟨C + C', fun n => ?_⟩
    rw [show act (F n) (x + y) = act (F n) x + act (F n) y from map_add _ _ _]
    calc ‖act (F n) x + act (F n) y‖ ≤ ‖act (F n) x‖ + ‖act (F n) y‖ := norm_add_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add (hC n) (hC' n)
  refine Submodule.iSup_induction (fun i => ⨆ (_ : i ∈ I), E i) (motive := motive) hv ?_ h0 hadd
  intro i w hw
  refine Submodule.iSup_induction (fun _ : i ∈ I => E i) (motive := motive) hw ?_ h0 hadd
  intro hi u hu δ hδ
  obtain ⟨C, -, hC⟩ := hE i hi u hu δ hδ
  exact ⟨C, hC⟩

/-- **From Oseledets to tempered Lyapunov norms and Pesin sets.**  For the matrix cocycle of
`ErgodicTheory.oseledets_splitting_angle` (ergodic invertible `T`, measurable invertible `A`,
`log⁺‖A^{±1}‖ ∈ L¹`), there are the Oseledets data `k, lam, E` such that, with
`E^u = ⊕_{lam i > 0} E i` and `E^{cs} = ⊕_{lam i ≤ 0} E i` and `P = obliqueProj E^u E^{cs}`:
`P` is measurable, a.e. idempotent, equivariant, with range `E^u` and kernel `E^{cs}`; and for
every `0 < ε` and every `λ` below all positive exponents, the conclusions of
`exists_lyapunov_norm` and `exists_lyapunov_pesin_sets` hold. -/
theorem lyapunov_pesin_of_oseledets {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : Ergodic T μ) (A : X → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∃ (k : ℕ) (lam : Fin k → ℝ) (E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      StrictAnti lam ∧ (∀ i, MeasurableSubspace fun x => E i x) ∧
      let I : Finset (Fin k) := Finset.univ.filter fun i => 0 < lam i
      let P : X → Matrix (Fin d) (Fin d) ℝ :=
        fun x => obliqueProj (⨆ i ∈ I, E i x) (⨆ j ∈ Iᶜ, E j x)
      Measurable P ∧
      (∀ᵐ x ∂μ, ∀ i, ∃ v ∈ E i x, v ≠ 0 ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖act (fwdIt A T n x) v‖)
          atTop (𝓝 (lam i))) ∧
      (∀ᵐ x ∂μ, ∀ v c, 0 < c →
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖act (fwdIt A T n x) v‖) atTop (𝓝 c) →
        I.Nonempty) ∧
      (∃ du, (I.Nonempty → 0 < du) ∧ ∀ᵐ x ∂μ, Module.finrank ℝ (↥(⨆ i ∈ I, E i x)) = du) ∧
      (∀ᵐ x ∂μ, P x * P x = P x ∧ A x * P x = P (T x) * A x ∧
        ∀ v, (act (P x) v = v ↔ v ∈ ⨆ i ∈ I, E i x) ∧ (act (P x) v = 0 ↔ v ∈ ⨆ j ∈ Iᶜ, E j x)) ∧
      ∀ lamU : ℝ, (∀ i, 0 < lam i → lamU ≤ lam i) → ∀ ε : ℝ, 0 < ε →
        (∃ K : X → ℝ, Measurable K ∧ (∀ x, 1 ≤ K x) ∧
          (∀ x, K (T x) ≤ Real.exp ε * K x) ∧ (∀ x, K (T.symm x) ≤ Real.exp ε * K x) ∧
          ∀ᵐ x ∂μ, LyapEstimates A P T lamU ε x (K x)) ∧
        ∀ [TopologicalSpace X] [μ.InnerRegularCompactLTTop],
          ∃ Λ : ℕ → Set X, (∀ ℓ, IsCompact (Λ ℓ)) ∧ Monotone Λ ∧
            Tendsto (fun ℓ => μ (Λ ℓ)) atTop (𝓝 1) ∧
            ∀ ℓ, ∀ x ∈ Λ ℓ, ∀ n : ℕ,
              LyapEstimates A P T lamU ε ((⇑T)^[n] x) (ℓ * Real.exp (ε * n)) ∧
              LyapEstimates A P T lamU ε ((⇑T.symm)^[n] x) (ℓ * Real.exp (ε * n)) := by
  obtain ⟨k, lam, E, hlam, hmeas, hae, -⟩ := oseledets_splitting_angle hT A hA hAm hint hint'
  refine ⟨k, lam, E, hlam, hmeas, ?_⟩
  intro I P
  set Eu : X → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun x => ⨆ i ∈ I, E i x
  set Ecs : X → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun x => ⨆ j ∈ Iᶜ, E j x
  have hPm : Measurable P :=
    measurable_obliqueProj (U := Eu) (W := Ecs) (MeasurableSubspace.biSup hmeas I)
      (MeasurableSubspace.biSup hmeas Iᶜ)
  -- complementarity
  have hcompl : ∀ x, DirectSum.IsInternal (fun i => E i x) → IsCompl (Eu x) (Ecs x) := by
    intro x hint
    refine ⟨disjoint_biSup_biSup_compl hint I, ?_⟩
    rw [codisjoint_iff, ← hint.submodule_iSup_eq_top]
    refine le_antisymm (sup_le (iSup₂_le fun i _ => le_iSup (fun i => E i x) i)
      (iSup₂_le fun i _ => le_iSup (fun i => E i x) i)) (iSup_le fun i => ?_)
    by_cases hi : i ∈ I
    · exact le_sup_of_le_left (le_iSup₂ (f := fun i (_ : i ∈ I) => E i x) i hi)
    · exact le_sup_of_le_right
        (le_iSup₂ (f := fun i (_ : i ∈ Iᶜ) => E i x) i (Finset.mem_compl.2 hi))
  have hmapsto : ∀ x, (∀ i, Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap
      (E i x) = E i (T x)) → ∀ (J : Finset (Fin k)), ∀ v ∈ ⨆ i ∈ J, E i x,
      act (A x) v ∈ ⨆ i ∈ J, E i (T x) := by
    intro x hmap J v hv
    have : (⨆ i ∈ J, E i x).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap =
        ⨆ i ∈ J, E i (T x) := by simp only [Submodule.map_iSup, hmap]
    rw [← this]; exact Submodule.mem_map_of_mem hv
  have hstruct : ∀ᵐ x ∂μ, P x * P x = P x ∧ A x * P x = P (T x) * A x ∧
      ∀ v, (act (P x) v = v ↔ v ∈ Eu x) ∧ (act (P x) v = 0 ↔ v ∈ Ecs x) := by
    filter_upwards [hae, hT.toMeasurePreserving.quasiMeasurePreserving.ae hae] with x hx hTx
    have hc := hcompl x hx.1
    have hcT := hcompl (T x) hTx.1
    exact ⟨obliqueProj_idem hc,
      obliqueProj_comm hc hcT (A x) (hmapsto x hx.2.2.1 I) (hmapsto x hx.2.2.1 Iᶜ),
      fun v => ⟨obliqueProj_eq_self_iff hc v, obliqueProj_eq_zero_iff hc v⟩⟩
  have hrealized : ∀ᵐ x ∂μ, ∀ i, ∃ v ∈ E i x, v ≠ 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖act (fwdIt A T n x) v‖)
        atTop (𝓝 (lam i)) := by
    filter_upwards [hae] with x hx
    intro i
    obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx.2.1 i)
    exact ⟨v, hv, hv₀, (hx.2.2.2 i v hv hv₀).1⟩
  have hpositive : ∀ᵐ x ∂μ, ∀ v c, 0 < c →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖act (fwdIt A T n x) v‖) atTop (𝓝 c) →
      I.Nonempty := by
    filter_upwards [hae] with x hx
    intro v c hc hlim
    by_contra hEmpty
    have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hneg (i : Fin k) : lam i ≤ 0 := by
      by_contra! h
      exact hEmpty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hmem : v ∈ ⨆ i ∈ Iᶜ, E i x := by
      have hEq : (⨆ i ∈ (Finset.univ : Finset (Fin k)), E i x) = ⨆ i, E i x := by simp
      rw [he, Finset.compl_empty, hEq, hx.1.submodule_iSup_eq_top]
      exact Submodule.mem_top
    obtain ⟨B, hbound⟩ := iSup_bound Iᶜ (fun n => fwdIt A T n x) 0
      (fun i _ u hu δ hδ => by
        by_cases hu₀ : u = 0
        · exact ⟨0, le_rfl, fun n => by simp [hu₀]⟩
        obtain ⟨C, hC, hC'⟩ := exists_bound_of_tendsto_log ((hx.2.2.2 i u hu hu₀).1) hδ
        refine ⟨C, hC, fun n => (hC' n).trans ?_⟩
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith [hneg i]) (Nat.cast_nonneg n))) hC)
      hmem (c / 4) (by positivity)
    have hExp : Tendsto (fun n : ℕ => Real.exp (c / 4 * n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    obtain ⟨n, hn, hln, hnB⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      ((hlim.eventually_const_lt (show c / 2 < c by linarith)).and
        (hExp.eventually_gt_atTop B))).exists
    have hnPos : 0 < (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
    have hvn : 0 < ‖act (fwdIt A T n x) v‖ := by
      by_contra! hvn
      have hz := hvn.antisymm (norm_nonneg (act (fwdIt A T n x) v))
      rw [hz, Real.log_zero, mul_zero] at hln
      linarith
    have hln' : c / 2 * n < Real.log ‖act (fwdIt A T n x) v‖ := by
      rw [inv_mul_eq_div] at hln
      exact (lt_div_iff₀ hnPos).mp hln
    have hlow : Real.exp (c / 2 * n) < ‖act (fwdIt A T n x) v‖ := by
      simpa only [Real.exp_log hvn] using Real.exp_lt_exp.mpr hln'
    have hup : ‖act (fwdIt A T n x) v‖ < Real.exp (c / 2 * n) := by
      refine (hbound n).trans_lt ?_
      rw [zero_add, show c / 2 * (n : ℝ) = c / 4 * n + c / 4 * n by ring, Real.exp_add]
      exact mul_lt_mul_of_pos_right hnB (Real.exp_pos _)
    exact (not_lt_of_gt hlow) hup
  have hrank : ∃ du, (I.Nonempty → 0 < du) ∧ ∀ᵐ x ∂μ, Module.finrank ℝ (Eu x) = du := by
    have hEu : MeasurableSubspace Eu := MeasurableSubspace.biSup hmeas I
    have hInv : (fun x => Module.finrank ℝ (Eu x)) ∘ T =ᵐ[μ]
        fun x => Module.finrank ℝ (Eu x) := by
      filter_upwards [hae] with x hx
      have hmap : (Eu x).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap = Eu (T x) := by
        simp only [Eu, Submodule.map_iSup, hx.2.2.1]
      have hInj : Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap := by
        intro v w h
        have hh := congrArg (act (A x)⁻¹) h
        simpa only [ContinuousLinearMap.coe_coe, act_inv_act (hA x)] using hh
      change Module.finrank ℝ (Eu (T x)) = Module.finrank ℝ (Eu x)
      rw [← hmap]
      exact (Submodule.equivMapOfInjective _ hInj (Eu x)).finrank_eq.symm
    obtain ⟨du, hdu⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hEu.measurable_finrank.nullMeasurable hInv
    refine ⟨du, fun hI => ?_, hdu⟩
    obtain ⟨i, hi⟩ := hI
    obtain ⟨x, hx, hdim⟩ := (hae.and hdu).exists
    have hle : E i x ≤ Eu x := le_iSup₂ (f := fun j (_ : j ∈ I) => E j x) i hi
    obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx.2.1 i)
    have hpos : 0 < Module.finrank ℝ (E i x) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, fun hz => hv₀ (congrArg Subtype.val hz)⟩
    exact (hpos.trans_le (Submodule.finrank_mono hle)).trans_le hdim.le
  refine ⟨hPm, hrealized, hpositive, hrank, hstruct, fun lamU hlamU ε hε => ?_⟩
  have hcomm : ∀ᵐ x ∂μ, A x * P x = P (T x) * A x := hstruct.mono fun x hx => hx.2.1
  -- growth bounds
  have hu : ∀ᵐ x ∂μ, ∀ v, ∀ δ > 0, ∃ C, ∀ n : ℕ,
      ‖act (bwdIt A T n x) (act (P x) v)‖ ≤ C * Real.exp (-((lamU - δ) * n)) := by
    filter_upwards [hae, hstruct] with x hx hsx
    intro v δ hδ
    have hmem : act (P x) v ∈ Eu x := (hsx.2.2 _).1.1 (by
      rw [← act_mul, hsx.1])
    obtain ⟨C, hC⟩ := iSup_bound I (fun n => bwdIt A T n x) (-lamU) (fun i hi u hu δ hδ => by
        by_cases hu0 : u = 0
        · exact ⟨0, le_rfl, fun n => by simp [hu0]⟩
        obtain ⟨C, hC0, hC⟩ := exists_bound_of_tendsto_log ((hx.2.2.2 i u hu hu0).2) hδ
        refine ⟨C, hC0, fun n => (hC n).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))) hC0)⟩
        have := hlamU i (Finset.mem_filter.1 hi).2
        linarith) hmem δ hδ
    exact ⟨C, fun n => (hC n).trans_eq (by ring_nf)⟩
  have hcs : ∀ᵐ x ∂μ, ∀ v, ∀ δ > 0, ∃ C, ∀ n : ℕ,
      ‖act (fwdIt A T n x) (v - act (P x) v)‖ ≤ C * Real.exp (δ * n) := by
    filter_upwards [hae, hstruct] with x hx hsx
    intro v δ hδ
    have hmem : v - act (P x) v ∈ Ecs x := (hsx.2.2 _).2.1 (by
      rw [act_sub, ← act_mul, hsx.1, sub_self])
    obtain ⟨C, hC⟩ := iSup_bound Iᶜ (fun n => fwdIt A T n x) 0 (fun i hi u hu δ hδ => by
        by_cases hu0 : u = 0
        · exact ⟨0, le_rfl, fun n => by simp [hu0]⟩
        obtain ⟨C, hC0, hC⟩ := exists_bound_of_tendsto_log ((hx.2.2.2 i u hu hu0).1) hδ
        refine ⟨C, hC0, fun n => (hC n).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))) hC0)⟩
        have : ¬ 0 < lam i := fun h =>
          (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        linarith) hmem δ hδ
    exact ⟨C, fun n => (hC n).trans_eq (by ring_nf)⟩
  exact ⟨exists_lyapunov_norm hT hA hAm hPm hint hint' hε hcomm hu hcs,
    fun {_ _} => exists_lyapunov_pesin_sets hT hA hAm hPm hint hint' hε hcomm hu hcs⟩

end RenormalisationCLT.PesinCharts
