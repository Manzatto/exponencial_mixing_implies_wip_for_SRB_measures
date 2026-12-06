import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityBackwardDistortion
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityChartTransport
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityGraphRegularity

/-! The summable log-Jacobian bound on Pesin blocks. -/

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsProbabilityMeasure μ] {T : M ≃ₘ^1⟮I, I⟯ M} {lam β : ℝ} {du ds : ℕ}

/-- The log unstable Jacobian has uniformly summable backward distortion
on any fixed Pesin block. The logarithm is required to agree with the
geometric one on the indicated invariant set. -/
theorem exists_backwardLogJac_holder_on_pesinSets
    (hlam : 0 < lam) (hβ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ du ds : ℕ, ∀ C : LyapunovCharts T.toHomeomorph μ lam δ du ds,
      HasAffineCharts (I := I) C → HasFullHolderCharts C.toLocalLyapunovCharts β →
      HasCollaredAffineCharts (I := I) C →
      ∀ (φ : M → ℝ) (Z : Set M), (∀ x, T x ∈ Z ↔ x ∈ Z) →
      (∀ x ∈ C.reg, ∀ η : Eu du → Eu ds, ContDiff ℝ 1 η →
        C.chartUnstable x = {p | p.2 = η p.1} →
        ∀ a, (a, η a) ∈ ball 0 (C.rad x) → C.chart x (a, η a) ∈ Z →
          φ (C.chart x (a, η a)) =
            Real.log (plaqueTransportJacobian I I (fun u : Eu du => C.chart x (u, η u)) T a)) →
      ∃ ζ > 0, ∀ τ > 0, ∃ K ≥ (0 : ℝ), ∀ x ∈ C.pesinSet τ,
        ∀ y ∈ C.localUnstable x (C.rad x) ∩ Z, ∀ z ∈ C.localUnstable x (C.rad x) ∩ Z, ∀ n : ℕ,
          |φ ((⇑T.toHomeomorph.symm)^[n + 1] y) - φ ((⇑T.toHomeomorph.symm)^[n + 1] z)| ≤
            K * Real.exp (-ζ * n) * dist y z ^ β := by
  classical
  obtain ⟨δ₁, hδ₁, hBack⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  let s (t : ℝ) := Real.exp t + t
  let u (t : ℝ) := Real.exp (lam / 2 - (lam - t)) + t * Real.exp (-(lam / 2))
  let a (t : ℝ) := Real.exp (lam - t)
  let g (t : ℝ) := Real.exp t + 3 * t
  let b (t : ℝ) := Real.exp t * (Real.exp t + 2 * t)
  let γ (t : ℝ) := lam - Real.sqrt t
  let ζ (t : ℝ) := β * γ t - 2 * t
  have hs : ContinuousAt s 0 := by dsimp [s]; fun_prop
  have hu : ContinuousAt u 0 := by dsimp [u]; fun_prop
  have ha : ContinuousAt a 0 := by dsimp [a]; fun_prop
  have hg : ContinuousAt g 0 := by dsimp [g]; fun_prop
  have hb : ContinuousAt b 0 := by dsimp [b]; fun_prop
  have hγ : ContinuousAt γ 0 := by dsimp [γ]; fun_prop
  have hζ : ContinuousAt ζ 0 := by dsimp [ζ]; fun_prop
  have hA : ContinuousAt (fun t : ℝ => a t - t) 0 := ha.sub continuousAt_id
  have hv : ∀ᶠ t : ℝ in 𝓝 0, s t < Real.exp (lam / 2) ∧ u t < 1 ∧
      g t < a t ∧ b t < a t - t ∧ t < γ t ∧ 0 < ζ t :=
    (hs.eventually_lt_const (by simpa [s] using Real.one_lt_exp_iff.mpr (half_pos hlam))).and
      ((hu.eventually_lt_const (by simp [u, Real.exp_lt_one_iff]; linarith)).and
        ((hg.eventually_lt ha (by simpa [g, a] using Real.one_lt_exp_iff.mpr hlam)).and
          ((hb.eventually_lt hA (by simpa [b, a] using Real.one_lt_exp_iff.mpr hlam)).and
            (((continuousAt_id : ContinuousAt (id : ℝ → ℝ) 0).eventually_lt hγ
              (by simpa [γ] using hlam)).and
              (hζ.eventually_const_lt (by simpa [ζ, γ] using mul_pos hβ hlam))))))
  obtain ⟨δ₂, hδ₂, hScales⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ du ds C hAffine hFull hCollar φ Z hZ hRead
  have hδ₁' : δ ∈ Ioo 0 δ₁ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hδ₂' : δ ∈ ball (0 : ℝ) δ₂ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact hδ.2.trans_le (min_le_right _ _)
  obtain ⟨hsδ, huδ, hgδ, hbδ, hRate, hζδ⟩ := hScales hδ₂'
  have hgap : Real.exp δ + δ ≤ Real.exp (lam - δ) - δ := by
    dsimp [g, a] at hgδ
    linarith only [hgδ, hδ.1]
  obtain ⟨_, _, _, hContraction⟩ := hBack δ hδ₁' T.toHomeomorph μ du ds C
  obtain ⟨H₀, hH₀, hGraphs⟩ :=
    exists_temperedHolder_chartUnstable C hFull hβ.le hδ.1.le hsδ huδ hgδ hbδ
  let η (x : M) : Eu du → Eu ds := if hx : x ∈ C.reg then (hGraphs x hx).choose else 0
  have hData (x : M) (hx : x ∈ C.reg) :=
    (show η x = (hGraphs x hx).choose from dite_eq_left hx).symm ▸ (hGraphs x hx).choose_spec
  obtain ⟨K, hK, hStep⟩ := exists_chartGraphLogJac_holder hCollar hFull hδ.1.le hβ.le hβ₁ hgap hH₀
  refine ⟨ζ δ, hζδ, fun τ hτ => ⟨K * (τ⁻¹ ^ 2 * τ⁻¹ ^ β), ?_, ?_⟩⟩
  · exact mul_nonneg hK (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (inv_nonneg.mpr hτ.le) _))
  · intro x hx y hy z hz n
    exact backwardLogJac_le_of_chartGraphLogJac (γ := γ δ) hK hβ hRate.le hζδ η
      (fun x hx => (hData x hx).1) (fun x hx => (hData x hx).2.1)
      (fun x hx => (hData x hx).2.2.2.1)
      (fun x hx p hp q hq j => by
        have hExp : -γ δ = -lam + Real.sqrt δ := by dsimp [γ]; ring
        simpa only [hExp] using
          (hContraction x hx).choose_spec.2.2.2.2.2 p hp q hq j)
      (fun x hx => hStep x hx (η x) (hData x hx).2.2.1 (hData x hx).2.2.2.1 (hData x hx).2.2.2.2)
      φ Z hZ (fun x hx a ha hb hz => by
        rw [hRead x hx (η x) (hData x hx).2.2.1 (hData x hx).1 a ha hz]
        exact (chartGraphLogJac_eq_log_plaqueTransportJacobian hAffine hx
          (((hData x hx).2.2.1).differentiable one_ne_zero a) ha hb).symm)
      hτ hx hy.1 hy.2 hz.1 hz.2 n

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
