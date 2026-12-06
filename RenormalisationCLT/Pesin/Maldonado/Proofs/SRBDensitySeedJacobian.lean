import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityJacobianGlue
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueGerm
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySignedIterate
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityGlobalJacobianBound

/-! Construct a measurable geometric unstable Jacobian on the orbit of a seed box. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold NNReal Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace A]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [hRiem : IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [SecondCountableTopology (TangentBundle I M)]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {du ds : ℕ} {lam δ γ κ : ℝ}

theorem injective_mfderiv_diffeo (S : M ≃ₘ^1⟮I, I⟯ M) (x : M) :
    Injective (mfderiv I I S x) := by
  have h := mfderiv_comp x (S.symm.contMDiff.mdifferentiable one_ne_zero (S x))
    (S.contMDiff.mdifferentiable one_ne_zero x)
  rw [show ⇑S.symm ∘ ⇑S = id from funext S.symm_apply_apply, mfderiv_id] at h
  intro v w hw
  have he := DFunLike.congr_fun h v
  have he' := DFunLike.congr_fun h w
  exact he.trans ((congrArg (mfderiv I I S.symm (S x)) hw).trans he'.symm)

/-- A uniform-rate local unstable parametrization. -/
def HasLocalBackwardBound (T : M ≃ₜ M) (κ : ℝ) (f : Eu du → M) (u : Eu du) : Prop :=
  ∃ U ∈ 𝓝 u, ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
    dist ((⇑T.symm)^[n] (f v)) ((⇑T.symm)^[n] (f u)) ≤ K * Real.exp (-(κ * n))

private theorem signedDiffeoIterate_hasLocalBackwardBound
    {f : Eu du → M} {u : Eu du} (hf : HasLocalBackwardBound T.toHomeomorph κ f u) (j : ℕ) :
    HasLocalBackwardBound T.toHomeomorph κ ((signedDiffeoIterate T j) ∘ f) u ∧
      HasLocalBackwardBound T.toHomeomorph κ ((signedDiffeoIterate T j).symm ∘ f) u := by
  obtain ⟨U, hU, K, hK⟩ := hf
  obtain ⟨h₁, h₂⟩ := exists_locallyUniform_backward_signedDiffeoIterate T hK j
  exact ⟨⟨U, hU, h₁⟩, ⟨U, hU, h₂⟩⟩

include hRiem in
/-- The log Jacobian of every contracting plaque germ on the orbit of the
seed family is a single Borel function. The seed has a jointly Borel graph
description and sits in the interior of regular Lyapunov plaques. -/
theorem exists_measurable_plaqueJacobian_of_seed_graphs
    [CompactSpace M]
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) (hAffine : HasAffineCharts (I := I) C)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hκ : γ - δ < κ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    {g : A → Eu du → Eu ds} {ψ : Coord du ds → M} {W : Set (Coord du ds)} (hW : IsOpen W)
    (hψ : ContMDiffOn 𝓘(ℝ, Coord du ds) I 1 ψ W)
    {D : Set (A × Eu du)}
    (hpos : Measurable (fun z : D => (z.val.2, g z.val.1 z.val.2)))
    (hDiff : ∀ z : D, DifferentiableAt ℝ (g z.val.1) z.val.2)
    (hInside : ∀ z : D, (z.val.2, g z.val.1 z.val.2) ∈ W)
    (hImm : ∀ z : D, Injective (plaqueTangentMap I (fun p => ψ (p, g z.val.1 p)) z.val.2))
    {K α : ℝ≥0} (hα : 0 < α)
    (hSlope : ∀ z z' : D,
      dist (fderiv ℝ (g z.val.1) z.val.2) (fderiv ℝ (g z'.val.1) z'.val.2) ≤
        K * dist (z.val.2, g z.val.1 z.val.2) (z'.val.2, g z'.val.1 z'.val.2) ^ (α : ℝ))
    (hEmb : MeasurableEmbedding (fun z : D => ψ (z.val.2, g z.val.1 z.val.2)))
    (hLocal : ∀ z : D, HasLocalBackwardBound T.toHomeomorph κ
      (fun p => ψ (p, g z.val.1 p)) z.val.2)
    (hSmall : ∀ z : D, ∃ x : M, ∃ τ > 0, x ∈ C.pesinSet τ ∧
      ∃ η : Eu du → Eu ds, ∃ a : Eu du, DifferentiableAt ℝ η a ∧
        (∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1) ∧ ‖(a, η a)‖ ≤ 5 * τ / 7 ∧
        ψ (z.val.2, g z.val.1 z.val.2) = C.chart x (a, η a)) :
    let Z := orbitHull T.toHomeomorph.toMeasurableEquiv
      (range (fun z : D => ψ (z.val.2, g z.val.1 z.val.2)))
    ∃ φ : M → ℝ, Measurable φ ∧
      (∀ (f : Eu du → M) (u : Eu du), f u ∈ Z →
        MDifferentiableAt 𝓘(ℝ, Eu du) I f u → Injective (mfderiv 𝓘(ℝ, Eu du) I f u) →
        HasLocalBackwardBound T.toHomeomorph κ f u →
        φ (f u) = Real.log (plaqueTransportJacobian I I f T u)) ∧
      ∃ L ≥ 0, ∀ x ∈ Z, |φ x| ≤ L := by
  let F := signedDiffeoIterate T
  let f₀ (z : D) (a : Eu du) := ψ (a, g z.val.1 a)
  let f₁ (n : ℕ) (z : D) := (F n) ∘ f₀ z
  let p (n : ℕ) (z : D) := f₁ n z z.val.2
  let J (n : ℕ) (z : D) := Real.log (plaqueTransportJacobian I I (f₁ n z) T z.val.2)
  let Z := orbitHull T.toHomeomorph.toMeasurableEquiv (range (fun z : D => f₀ z z.val.2))
  have hDer₀ (z : D) : MDifferentiableAt 𝓘(ℝ, Eu du) I (f₀ z) z.val.2 := by
    exact ((hψ.contMDiffAt (hW.mem_nhds (hInside z))).mdifferentiableAt one_ne_zero).comp z.val.2
      (differentiableAt_id.prodMk (hDiff z)).mdifferentiableAt
  have hInj₀ (z : D) : Injective (mfderiv 𝓘(ℝ, Eu du) I (f₀ z) z.val.2) := by
    intro a b hab
    let L := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val.2)
    apply L.injective
    apply hImm z
    change mfderiv 𝓘(ℝ, Eu du) I (f₀ z) z.val.2 (L.symm (L a)) =
      mfderiv 𝓘(ℝ, Eu du) I (f₀ z) z.val.2 (L.symm (L b))
    simpa only [L.symm_apply_apply] using hab
  have hRead {f : Eu du → M} {u : Eu du}
      (hf : MDifferentiableAt 𝓘(ℝ, Eu du) I f u) (hfi : Injective (mfderiv 𝓘(ℝ, Eu du) I f u))
      (hb : HasLocalBackwardBound T.toHomeomorph κ f u)
      (n : ℕ) (z : D) (hEq : f u = p n z) :
      Real.log (plaqueTransportJacobian I I f T u) = J n z := by
    obtain ⟨x, τ, hτ, hx, η, a, hη, hGraph, hMem, hAt⟩ := hSmall z
    obtain ⟨U, hU, B, hUniform⟩ := (signedDiffeoIterate_hasLocalBackwardBound hb n).2
    have hEq' : (F n).symm (f u) = C.chart x (a, η a) := by
      rw [hEq]
      change (F n).symm (F n (f₀ z z.val.2)) = _
      rw [(F n).symm_apply_apply]
      exact hAt
    have hJf := plaqueTransportJacobian_eq_of_locally_uniform_backward C hAffine hδ hGap hRate
      hBack hf hfi (F n) hτ hx hGraph hη hMem hEq' hU hκ hUniform T
    have hDf : MDifferentiableAt 𝓘(ℝ, Eu du) I (f₁ n z) z.val.2 :=
      ((F n).contMDiff.mdifferentiable one_ne_zero _).comp _ (hDer₀ z)
    have hIf : Injective (mfderiv 𝓘(ℝ, Eu du) I (f₁ n z) z.val.2) := by
      change Injective (mfderiv 𝓘(ℝ, Eu du) I ((F n) ∘ f₀ z) z.val.2)
      rw [mfderiv_comp z.val.2 ((F n).contMDiff.mdifferentiable one_ne_zero _) (hDer₀ z)]
      exact (injective_mfderiv_diffeo (F n) _).comp (hInj₀ z)
    obtain ⟨V, hV, A, hUnif⟩ := hLocal z
    have hAt' : (F n).symm (f₁ n z z.val.2) = C.chart x (a, η a) := by
      change (F n).symm (F n (f₀ z z.val.2)) = _
      rwa [(F n).symm_apply_apply]
    have hJg := plaqueTransportJacobian_eq_of_locally_uniform_backward C hAffine hδ hGap hRate
      hBack hDf hIf (F n) hτ hx hGraph hη hMem hAt' hV hκ
      (by simpa only [f₁, Function.comp_apply, Diffeomorph.symm_apply_apply] using hUnif) T
    exact congrArg Real.log (hJf.trans hJg.symm)
  obtain ⟨φ, hφ, hφRead⟩ := exists_measurable_transported_graphLogJacobian hW hψ hpos hDiff
    hInside hImm hα hSlope T.contMDiff
    (fun n => (F n).toHomeomorph.toMeasurableEquiv)
    (fun n => (F n).contMDiff) (fun n => injective_mfderiv_diffeo (F n)) hEmb Z (by
      intro n m z z' _ hEq
      have hMD : MDifferentiableAt 𝓘(ℝ, Eu du) I (f₁ n z) z.val.2 :=
        ((F n).contMDiff.mdifferentiable one_ne_zero _).comp _ (hDer₀ z)
      have hInj : Injective (mfderiv 𝓘(ℝ, Eu du) I (f₁ n z) z.val.2) := by
        change Injective (mfderiv 𝓘(ℝ, Eu du) I ((F n) ∘ f₀ z) z.val.2)
        rw [mfderiv_comp z.val.2 ((F n).contMDiff.mdifferentiable one_ne_zero _) (hDer₀ z)]
        exact (injective_mfderiv_diffeo (F n) _).comp (hInj₀ z)
      exact hRead hMD hInj (signedDiffeoIterate_hasLocalBackwardBound (hLocal z) n).1 m z' hEq)
  have hCov (x : M) (hx : x ∈ Z) : ∃ n z, p n z = x := by
    have hUnion : x ∈ ⋃ n, F n '' range (fun z : D => f₀ z z.val.2) := by
      rw [← orbitHull_eq_iUnion_signedDiffeoIterate]
      exact hx
    obtain ⟨n, _, ⟨z, rfl⟩, he⟩ := mem_iUnion.mp hUnion
    exact ⟨n, z, he⟩
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro f u hZu hf hi hl
    obtain ⟨n, z, hRep⟩ := hCov _ hZu
    change f u ∈ Z at hZu
    rw [← hRep] at hZu ⊢
    exact (hφRead n z hZu).trans (hRead hf hi hl n z hRep.symm).symm
  · obtain ⟨L, hL, hBound⟩ := exists_abs_log_tangentPlaneJacobian_le T
    refine ⟨L, hL, fun x hx => ?_⟩
    obtain ⟨n, z, rfl⟩ := hCov x hx
    have hEq : φ (p n z) = J n z := hφRead n z hx
    rw [hEq]
    exact hBound _ (plaqueTangentMap I (f₁ n z) z.val.2).toLinearMap.range

/-- The contracting-germ description reads the geometric log Jacobian on
each genuine Lyapunov graph, as required by the uniform distortion estimate. -/
theorem read_chartGraphLogJacobian_of_contracting_germs
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) (hAffine : HasAffineCharts (I := I) C)
    (hPair : ∀ x ∈ C.reg, ∀ y ∈ C.localUnstable x (C.rad x),
      ∀ z ∈ C.localUnstable x (C.rad x), ∀ n : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] z) ≤
          (C.rad x)⁻¹ ^ 2 * Real.exp (-κ * n) * dist y z)
    (φ : M → ℝ) (Z : Set M)
    (hRead : ∀ (f : Eu du → M) (u : Eu du), f u ∈ Z →
      MDifferentiableAt 𝓘(ℝ, Eu du) I f u → Injective (mfderiv 𝓘(ℝ, Eu du) I f u) →
      HasLocalBackwardBound T.toHomeomorph κ f u →
      φ (f u) = Real.log (plaqueTransportJacobian I I f T u)) :
    ∀ x ∈ C.reg, ∀ η : Eu du → Eu ds, ContDiff ℝ 1 η →
      C.chartUnstable x = {p | p.2 = η p.1} →
      ∀ a, (a, η a) ∈ ball 0 (C.rad x) → C.chart x (a, η a) ∈ Z →
        φ (C.chart x (a, η a)) =
          Real.log (plaqueTransportJacobian I I (fun u : Eu du => C.chart x (u, η u)) T a) := by
  intro x hx η hη hGraph a ha hz
  let G (p : Eu du) : Coord du ds := (p, η p)
  let f := C.chart x ∘ G
  have hC (p : Coord du ds) (hp : p ∈ (C.chart x).source) :
      MDifferentiableAt 𝓘(ℝ, Coord du ds) I (C.chart x) p ∧
        Injective (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) p) := by
    obtain ⟨c, L, hEq⟩ := hAffine x hx
    rw [hEq] at hp ⊢
    exact ⟨(PesinUnstable.Charts.contMDiffAt_affineChart hp).mdifferentiableAt (by simp),
      PesinUnstable.Charts.injective_mfderiv_affineChart hp⟩
  have hGa : HasFDerivAt G ((ContinuousLinearMap.id ℝ (Eu du)).prod (fderiv ℝ η a)) a :=
    (hasFDerivAt_id a).prodMk ((hη.differentiable one_ne_zero a).hasFDerivAt)
  have hSource := C.ball_subset_source x hx ha
  have hDiff : MDifferentiableAt 𝓘(ℝ, Eu du) I f a :=
    (hC _ hSource).1.comp a hGa.hasMFDerivAt.mdifferentiableAt
  have hInj : Injective (mfderiv 𝓘(ℝ, Eu du) I f a) := by
    rw [show f = C.chart x ∘ G from rfl,
      mfderiv_comp a (hC _ hSource).1 hGa.hasMFDerivAt.mdifferentiableAt, hGa.hasMFDerivAt.mfderiv]
    refine (hC _ hSource).2.comp ?_
    intro u v huv
    exact congrArg Prod.fst huv
  have hGcont : Continuous G := continuous_id.prodMk hη.continuous
  have hNear : f ⁻¹' C.localUnstable x (C.rad x) ∈ 𝓝 a := by
    refine mem_of_superset (hGcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ha)) ?_
    intro p hp
    refine ⟨G p, ⟨?_, ?_⟩, rfl⟩
    · rw [hGraph]
      rfl
    · exact (norm_fst_le _).trans_lt (mem_ball_zero_iff.mp hp)
  obtain ⟨U, hU, hAll⟩ := exists_locallyUniform_backward_of_localUnstable C (hPair x hx)
    hDiff.continuousAt hNear
  exact hRead f a hz hDiff hInj
    ⟨U, hU, _, Eventually.of_forall fun n v hv => by simpa only [neg_mul] using hAll n v hv⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
