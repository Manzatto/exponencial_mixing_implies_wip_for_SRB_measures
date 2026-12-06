import RenormalisationCLT.Pesin.Defs.All
import RenormalisationCLT.Pesin.Maldonado.ChartLemmas
import RenormalisationCLT.Pesin.Maldonado.Proofs.ManifoldCharts
import RenormalisationCLT.Pesin.Maldonado.Proofs.IntrinsicPlaques

/-!
# (a) Manifold-level preliminaries: existence of Lyapunov charts, SRB densities, leaves

Statements that need the manifold structure of `M` (the setting of `Pesin/Defs`):

* `exists_lyapunovCharts` — Theorem 2.2 of [ExpMix] + Lemma `LyapCharts` + `(SlowExp)` +
  Lemma `changecoordinates`;
* `localUnstable_subset_leafBall` — local unstable manifolds of Lyapunov charts are intrinsic
  balls of the unstable leaves of `Pesin/Defs` (the link between the two descriptions, used in
  the proof of Proposition 4.7 of the paper: "intrinsic diameter `≤ Θ_q ξ_{n'}`");
* `ae_dim_pos_of_unstableLeaf` — unstable leaves have positive dimension (for non-atomicity);
* `emBound_one_of_emBound` — (EM) for `C^α` gives (EM) for Lipschitz observables (rate
  unchanged), **proved**.
-/

open Set Filter Topology Manifold MeasureTheory ProbabilityTheory Bundle Metric
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

universe v

/-! ## (EM) for Lipschitz observables (proved) -/

/-- On a compact metric space, (EM) for `C^α` observables implies (EM) for Lipschitz observables
(`HolderNormLE 1`), with the same rate: `‖g‖_{C^α} ≤ max(1, diam M)^{1-α} ‖g‖_{Lip}`. -/
theorem emBound_one_of_emBound {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {α : ℝ} (hα1 : α ≤ 1) {T : X → X} {μ : Measure X} {C₀ c : ℝ}
    (h : EMBound α T μ C₀ c) : ∃ C₁, EMBound 1 T μ C₁ c := by
  set D := max 1 (Metric.diam (univ : Set X))
  set D' := D ^ (1 - α)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD' : 1 ≤ D' := Real.one_le_rpow hD1 (by linarith)
  have key : ∀ (g : X → ℝ) A, HolderNormLE 1 g A → HolderNormLE α g (A * D') := by
    rintro g A ⟨a, k, ha, hk, hak, hga, hgk⟩
    refine ⟨a, k * D', ha, by positivity, ?_, hga, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hak (by linarith : (0:ℝ) ≤ D'),
        mul_le_mul_of_nonneg_left hD' ha]
    · intro x y
      have hd0 : 0 ≤ dist x y := dist_nonneg
      have hdD : dist x y ≤ D :=
        (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)).trans
          (le_max_right _ _)
      have hsplit : dist x y ^ α * dist x y ^ (1 - α) = dist x y := by
        rw [← Real.rpow_add' hd0 (by norm_num : α + (1 - α) ≠ 0)]; norm_num
      have h1 : dist x y ^ (1 - α) ≤ D' := Real.rpow_le_rpow hd0 hdD (by linarith)
      calc |g x - g y| ≤ k * dist x y ^ (1 : ℝ) := hgk x y
        _ = k * (dist x y ^ α * dist x y ^ (1 - α)) := by rw [Real.rpow_one, hsplit]
        _ ≤ k * (dist x y ^ α * D') := by gcongr
        _ = k * D' * dist x y ^ α := by ring
  refine ⟨C₀ * D' ^ 2, fun g k A B hg hk n hn => ?_⟩
  calc _ ≤ C₀ * Real.exp (-c * n) * (A * D') * (B * D') :=
        h g k (A * D') (B * D') (key g A hg) (key k B hk) n hn
    _ = C₀ * D' ^ 2 * Real.exp (-c * n) * A * B := by ring

/-! ## Manifold-level statements -/

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Lyapunov charts exist** (Theorem 2.2 of [ExpMix] + Lemma `LyapCharts` + `(SlowExp)` +
Lemma `changecoordinates`).  For an ergodic invariant probability of a `C^{1+β}`
diffeomorphism with smallest positive exponent `lam`, there are `du ≥ 1`, `ds` with
`du + ds = dim M` and, for every small `δ`, Lyapunov charts at precision `δ`. -/
theorem exists_lyapunovCharts {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ) (lam : ℝ)
    (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = Module.finrank ℝ E ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      Nonempty (LyapunovCharts T.toHomeomorph μ lam δ du ds) := by
  obtain ⟨g, hg, hInner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
    (IB := I) (n := ∞) (F := E) (E := fun x : M => TangentSpace I x)
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g, hg.continuous, hInner⟩
  exact exists_lyapunovCharts_of_smallestPositiveExponent T μ hμ herg lam hlam

alias localUnstable_subset_leafBall := localUnstable_subset_leafBall_of_pathLift

omit [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- In a regular chart, a sufficiently small unstable disc lies in the global unstable set. -/
theorem localUnstable_subset_globalUnstable {T₀ : M ≃ₜ M} {μ : Measure M}
    {lam δ : ℝ} {du ds : ℕ} (C : LyapunovCharts T₀ μ lam δ du ds) (hlam : 0 < lam)
    {x : M} {R : ℝ}
    (hback : ∀ y ∈ C.localUnstable x R, ∀ n : ℕ,
      dist ((⇑T₀.symm)^[n] x) ((⇑T₀.symm)^[n] y) ≤
        (C.rad x)⁻¹ ^ 2 * Real.exp (-(lam / 2) * n) * dist x y) :
    C.localUnstable x R ⊆ globalUnstable T₀ x := by
  intro y hy
  let K := (C.rad x)⁻¹ ^ 2 * dist x y
  refine ⟨(lam / 2) / 2, by positivity, ?_⟩
  have hev := PesinUnstable.eventually_mul_exp_le (C := K) (half_pos hlam)
  filter_upwards [hev] with n hn
  have h := hback y hy n
  have h' : dist ((⇑T₀.symm)^[n] x) ((⇑T₀.symm)^[n] y) ≤
      K * Real.exp (-((lam / 2) * n)) := by
    rw [show K * Real.exp (-((lam / 2) * n)) =
        (C.rad x)⁻¹ ^ 2 * Real.exp (-(lam / 2) * n) * dist x y by
      dsimp [K]
      rw [neg_mul]
      ring]
    exact h
  exact h'.trans (by simpa only [neg_mul] using hn)

/-- Unstable leaves of an ergodic probability with a positive exponent have positive
dimension almost everywhere. A nontrivial disc in a regular chart supplies a point of the
global unstable set distinct from its centre. -/
theorem ae_dim_pos_of_unstableLeaf {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hpos : HasPositiveExponent I T μ)
    (L : M → ImmersedLeaf I M β) (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x)) :
    ∀ᵐ x ∂μ, 0 < (L x).dim := by
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
    obtain ⟨g, hg, hmetric⟩ := (inferInstance :
      IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)).exists_contMDiff
    exact ⟨g, hg.continuous, hmetric⟩
  obtain ⟨lam, hlam⟩ := exists_smallestPositiveExponent T.toDiffeomorph μ herg hpos
  obtain ⟨du, ds, hdu, _, δc, hδc, hc⟩ := exists_lyapunovCharts T μ hμ herg lam hlam
  obtain ⟨δu, hδu, hu⟩ := unstable_manifold_theorem (M := M) lam hlam.1
  obtain ⟨δb, hδb, hback⟩ := unstable_contraction (M := M) lam hlam.1
  let δ := min δc (min δu δb) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδC : δ < δc := by
    dsimp [δ]
    linarith [min_le_left δc (min δu δb)]
  have hδU : δ < δu := by
    dsimp [δ]
    linarith [(min_le_right δc (min δu δb)).trans (min_le_left δu δb)]
  have hδB : δ < δb := by
    dsimp [δ]
    linarith [(min_le_right δc (min δu δb)).trans (min_le_right δu δb)]
  obtain ⟨C⟩ := hc δ ⟨hδ, hδC⟩
  obtain ⟨K, α, _, hgr⟩ := hu δ ⟨hδ, hδU⟩ T.toHomeomorph μ du ds C
  have hregular : ∀ᵐ x ∂μ, x ∈ C.reg := ae_iff.2 C.measure_reg_compl
  filter_upwards [hregular, hL] with x hx hLx
  obtain ⟨η, hη, hη0, _, hLip, _, _⟩ := hgr x hx
  let R := Real.exp (-δ) * C.rad x
  have hR : 0 < R := mul_pos (Real.exp_pos _) (C.rad_pos _ hx)
  let e : Eu du := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have he : e ≠ 0 := by
    intro hz
    have h := congrArg (fun v : Eu du => v (⟨0, hdu⟩ : Fin du)) hz
    norm_num [e] at h
  let u := (R / (2 * ‖e‖)) • e
  have hs : 0 < R / (2 * ‖e‖) := div_pos hR (by positivity [norm_pos_iff.mpr he])
  have hu0 : u ≠ 0 := smul_ne_zero hs.ne' he
  have hnormu : ‖u‖ = R / 2 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    field_simp [(norm_pos_iff.mpr he).ne']
  have huR : ‖u‖ < R := by rw [hnormu]; linarith
  let p : Coord du ds := (u, η u)
  have hpU : p ∈ C.chartUnstable x := by rw [hη]; exact rfl
  have hpLocal : C.chart x p ∈ C.localUnstable x R := ⟨p, ⟨hpU, huR⟩, rfl⟩
  have hy : C.chart x p ∈ globalUnstable T.toHomeomorph x :=
    localUnstable_subset_globalUnstable C hlam.1 (hback δ ⟨hδ, hδB⟩ T.toHomeomorph μ du ds C x hx) hpLocal
  have hpB : p ∈ ball (0 : Coord du ds) (C.rad x) := by
    rw [mem_ball, dist_zero_right, ChartA.norm_coord]
    have hηu : ‖η u‖ ≤ ‖u‖ := by simpa [dist_eq_norm, hη0] using hLip.dist_le_mul u 0
    have hpN : ‖p.1‖ < C.rad x := huR.trans_le (mul_le_of_le_one_left (C.rad_pos _ hx).le
      (Real.exp_le_one_iff.2 (neg_nonpos.mpr hδ.le)))
    exact max_lt hpN (hηu.trans_lt hpN)
  have hne : C.chart x p ≠ x := by
    intro heq
    have h01 : (0 : Coord du ds) ∈ (C.chart x).source :=
      C.ball_subset_source x hx (mem_ball_self (C.rad_pos _ hx))
    have hz : C.chart x p = C.chart x 0 := heq.trans (C.chart_zero _ hx).symm
    have hp0 := (C.chart x).injOn (C.ball_subset_source x hx hpB) h01 hz
    exact hu0 (congrArg Prod.fst hp0)
  by_contra! hdim
  have hdim0 : (L x).dim = 0 := Nat.le_zero.mp hdim
  rw [← hLx.2] at hy
  obtain ⟨v, hv⟩ := hy
  have hv0 : v = 0 := by
    ext i
    have hi := i.isLt
    omega
  rw [hv0] at hv
  exact hne (hv.symm.trans hLx.1)

end RenormalisationCLT.Pesin.Maldonado
