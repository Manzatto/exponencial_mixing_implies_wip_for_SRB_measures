import Mathlib

/-!
# Basic vocabulary

Definitions shared by the whole formalisation of

  B. Bassols Cornudella and M. M. Castro,
  *Exponentially mixing SRB measures satisfy the central limit theorem:
  a renormalisation proof.*

The names follow the paper.  The compact Riemannian manifold `M` of (H1) is modelled by a compact
metric space (its Riemannian distance); the facts about Riemannian manifolds that the paper uses
are collected in `ManifoldModel`.  The SRB property enters only through `SRBInput`, which records
Theorem 4.4 (iii) and Propositions 4.7–4.8 (see Remark 5.2 of the paper).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

noncomputable section

namespace RenormalisationCLT

/-! ## Hölder functions (notation (N1)) -/

section Holder

variable {X : Type*} [PseudoMetricSpace X]

/-- `HolderNormLE α u A` means `‖u‖_{C^α} = ‖u‖_∞ + |u|_α ≤ A`. -/
def HolderNormLE (α : ℝ) (u : X → ℝ) (A : ℝ) : Prop :=
  ∃ a h : ℝ, 0 ≤ a ∧ 0 ≤ h ∧ a + h ≤ A ∧ (∀ x, |u x| ≤ a) ∧
    ∀ x y, |u x - u y| ≤ h * dist x y ^ α

/-- `u ∈ C^α(X)`: `u` is bounded and `α`-Hölder. -/
def IsHolder (α : ℝ) (u : X → ℝ) : Prop := ∃ A, HolderNormLE α u A

/-- `HolderSemiLE α u h` means `|u|_α ≤ h`. -/
def HolderSemiLE (α : ℝ) (u : X → ℝ) (h : ℝ) : Prop :=
  ∀ x y, |u x - u y| ≤ h * dist x y ^ α

end Holder

/-! ## Exponential mixing (EM) -/

section EM

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

/-- Inequality (EM) with constants `C₀` and `c`, for `C^α` observables. -/
def EMBound (α : ℝ) (T : M → M) (μ : Measure M) (C₀ c : ℝ) : Prop :=
  ∀ (g h : M → ℝ) (A B : ℝ), HolderNormLE α g A → HolderNormLE α h B →
    ∀ n : ℕ, 1 ≤ n →
      |∫ x, g x * h (T^[n] x) ∂μ - (∫ x, g x ∂μ) * (∫ x, h x ∂μ)| ≤
        C₀ * Real.exp (-c * n) * A * B

/-- `(T, μ)` is exponentially mixing for `C^α` observables. -/
def ExpMixing (α : ℝ) (T : M → M) (μ : Measure M) : Prop :=
  ∃ C₀ c : ℝ, 0 < c ∧ EMBound α T μ C₀ c

end EM

/-! ## Laws of random elements -/

section Law

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- `Law_μ(Z)` as a probability measure. -/
def law (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → E) : ProbabilityMeasure E :=
  ⟨μ.map Z, inferInstance⟩

@[simp] theorem law_val (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → E) :
    (law μ Z : Measure E) = μ.map Z := rfl

/-- The centred Gaussian law `𝒩(0, v)` as a probability measure (`v < 0` is read as `0`). -/
def gaussian (v : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 v.toNNReal, inferInstance⟩

end Law

/-! ## The bounded Lipschitz distance (Section 2.2) -/

section BL

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- `BL₁(X)`: functions bounded by `1` and `1`-Lipschitz. -/
def BL1 (X : Type*) [PseudoMetricSpace X] : Set (X → ℝ) :=
  {F | (∀ x, |F x| ≤ 1) ∧ LipschitzWith 1 F}

/-- The bounded Lipschitz distance `d_BL(P, Q) = sup_{F ∈ BL₁} |∫ F dP - ∫ F dQ|`. -/
def dBL (P Q : Measure X) : ℝ :=
  ⨆ F : BL1 X, |∫ x, (F : X → ℝ) x ∂P - ∫ x, (F : X → ℝ) x ∂Q|

end BL

/-! ## The path space (Section 2.3) -/

/-- The path space `𝒞⁰([0,1], ℝ)` with the uniform norm.  The paths of the paper lie in the
closed subspace `𝒞₀ = {w ; w 0 = 0}`; we work in the whole space, which is also complete and
separable. -/
abbrev PathSpace := C(I, ℝ)

/-- Evaluation of a path at a real time, clamped to `[0,1]`. -/
def ev (w : PathSpace) (s : ℝ) : ℝ := w (Set.projIcc (0 : ℝ) 1 zero_le_one s)

theorem continuous_ev_time (w : PathSpace) : Continuous (ev w) :=
  w.continuous.comp continuous_projIcc

/-- The truncation `s ↦ min (max s 0) 1`, slope of the polygonal interpolation. -/
def clamp01 (s : ℝ) : ℝ := max 0 (min s 1)

theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

/-- The polygonal path (1.3): `W_n(t) = (S_{⌊nt⌋} u + (nt - ⌊nt⌋) u ∘ T^{⌊nt⌋}) / √n`, written as
`∑_{i<n} u(T^i x) clamp01(n t - i) / √n`, which agrees with (1.3) on `[0,1]`
(see `polygonal_apply_floor`). -/
def polygonal {M : Type*} (T : M → M) (u : M → ℝ) (n : ℕ) (x : M) : PathSpace :=
  ⟨fun t => (∑ i ∈ Finset.range n, u (T^[i] x) * clamp01 (n * (t : ℝ) - i)) / Real.sqrt n, by
    have := continuous_clamp01
    fun_prop⟩

/-- The concatenation map `Γ : 𝒞₀ × 𝒞₀ → 𝒞₀` of Section 6.1, extended to `𝒞⁰ × 𝒞⁰` by
`Γ(u,v)(t) = 2^{-1/2} (u(min(2t,1)) + v(max(2t-1,0)) - v(0))`, which agrees with the paper's
formula when `v 0 = 0`. -/
def concat (p : PathSpace × PathSpace) : PathSpace :=
  ⟨fun t => (ev p.1 (2 * t) + ev p.2 (2 * t - 1) - p.2 0) / Real.sqrt 2, by
    have h1 := continuous_ev_time p.1
    have h2 := continuous_ev_time p.2
    fun_prop⟩

/-- The renormalisation map on paths `P ↦ Γ_*(P ⊗ P)`. -/
def renormPath (P : Measure PathSpace) : Measure PathSpace := (P.prod P).map concat

/-- Dyadic increments `Δ^r_i(w) = w((i+1) 2^{-r}) - w(i 2^{-r})`, `0 ≤ i < 2^r`
(the paper indexes them by `1 ≤ i ≤ 2^r`). -/
def dyadicIncrements (r : ℕ) (w : PathSpace) : Fin (2 ^ r) → ℝ :=
  fun i => ev w ((i + 1 : ℝ) / 2 ^ r) - ev w ((i : ℝ) / 2 ^ r)

/-- Evaluation at a finite set of times in `ℝ≥0` (clamped to `[0,1]`). -/
def evalFinset (J : Finset ℝ≥0) (w : PathSpace) : J → ℝ := fun t => ev w (t : ℝ)

/-- `P` is the law of `σ B` on `[0,1]`, where `B` is a standard Brownian motion: its
finite-dimensional distributions are those of Mathlib's Brownian motion
(`ProbabilityTheory.projectiveFamily`), scaled by `σ`. -/
def IsBrownianLaw (s : ℝ) (P : Measure PathSpace) : Prop :=
  ∀ J : Finset ℝ≥0, (∀ t ∈ J, t ≤ 1) →
    P.map (evalFinset J) = (BrownianReal.projectiveFamily J).map (fun x => s • x)

/-! ## The renormalisation map on laws and the Fourier-based metric (Section 6.4) -/

/-- `ℛ ν = Law((X + X')/√2)` with `X, X'` independent of law `ν`. -/
def renorm (ν : Measure ℝ) : Measure ℝ := (ν.prod ν).map (fun p => (p.1 + p.2) / Real.sqrt 2)

/-- The set `𝓜_v`: probabilities with finite third moment, mean `0` and variance `v`. -/
def Mset (v : ℝ) : Set (Measure ℝ) :=
  {ν | IsProbabilityMeasure ν ∧ Integrable (fun x => |x| ^ 3) ν ∧ ∫ x, x ∂ν = 0 ∧
    ∫ x, x ^ 2 ∂ν = v}

/-- The Gabetta–Toscani–Wennberg distance `d₃(ν, ν') = sup_{s ≠ 0} |ν̂(s) - ν̂'(s)| / |s|³`. -/
def d3 (ν ν' : Measure ℝ) : ℝ :=
  ⨆ s : {s : ℝ // s ≠ 0}, ‖charFun ν s - charFun ν' s‖ / |(s : ℝ)| ^ 3

/-! ## The Green–Kubo variance -/

/-- The Green–Kubo variance `σ_u² = μ(u²) + 2 ∑_{i ≥ 1} μ(u · u ∘ T^i)` of an observable `u`. -/
def greenKubo {M : Type*} [MeasurableSpace M] (T : M → M) (μ : Measure M) (u : M → ℝ) : ℝ :=
  ∫ x, u x * u x ∂μ + 2 * ∑' i : ℕ, ∫ x, u x * u (T^[i + 1] x) ∂μ

/-! ## Standing hypotheses (Section 2.1) -/

/-- The data `(T, μ)` of (H2)–(H3): a homeomorphism `T` of the compact metric space `M`,
`L`-Lipschitz with `L ≥ 2` (equation (2.1)), preserving a Borel probability `μ` which satisfies
(EM) with constants `0 < α ≤ 1`, `C₀` and `c > 0`. -/
structure EMSystem (M : Type*) [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] where
  T : M ≃ₜ M
  L : ℝ
  two_le_L : 2 ≤ L
  lip : ∀ x y, dist (T x) (T y) ≤ L * dist x y
  μ : Measure M
  isProb : IsProbabilityMeasure μ
  inv : MeasurePreserving T μ μ
  α : ℝ
  α_pos : 0 < α
  α_le_one : α ≤ 1
  C₀ : ℝ
  c : ℝ
  c_pos : 0 < c
  em : EMBound α T μ C₀ c

attribute [instance] EMSystem.isProb

/-- The standing hypotheses (H1)–(H4): an `EMSystem` and a centred observable `f ∈ C^α(M)`. -/
structure Standing (M : Type*) [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] extends EMSystem M where
  f : M → ℝ
  f_holder : IsHolder α f
  f_centred : ∫ x, f x ∂μ = 0

namespace Standing

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
variable (S : Standing M)

/-- Birkhoff sums `S_n f`. -/
def Sn (n : ℕ) (x : M) : ℝ := birkhoffSum S.T S.f n x

/-- The running maximum `max_{0 ≤ k ≤ n} |S_k f|`. -/
def maxS (n : ℕ) (x : M) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => |S.Sn k x|)

/-- The polygonal path `W_n(·, x)` of `f`. -/
def W (n : ℕ) (x : M) : PathSpace := polygonal S.T S.f n x

/-- `ℙ_n = Law_μ(W_n)`. -/
def P (n : ℕ) : ProbabilityMeasure PathSpace := law S.μ (S.W n)

/-- The past path `U_m(x) = W_m(·, T^{-m} x)`. -/
def U (m : ℕ) (x : M) : PathSpace := S.W m (S.T.symm^[m] x)

/-- The future path `V_m(x) = W_m(·, x)`. -/
def V (m : ℕ) (x : M) : PathSpace := S.W m x

/-- The correlations `μ(f · f ∘ T^i)`. -/
def corr (i : ℕ) : ℝ := ∫ x, S.f x * S.f (S.T^[i] x) ∂S.μ

/-- The Green–Kubo variance `σ_f² = μ(f²) + 2 ∑_{i ≥ 1} μ(f · f ∘ T^i)`. -/
def sigmaSq : ℝ := greenKubo S.T S.μ S.f

theorem sigmaSq_eq : S.sigmaSq = S.corr 0 + 2 * ∑' i : ℕ, S.corr (i + 1) := by
  simp [sigmaSq, greenKubo, corr]

end Standing

/-! ## The SRB input (Section 4) -/

section SRB

universe u

variable {M : Type u} [MetricSpace M] [MeasurableSpace M]

/-- The conclusions of Pesin's Theorem 4.4 used in the paper.  `Wu x r` stands for the intrinsic
ball `W^u_r(x)` of the global unstable manifold, `P τ` for the Pesin sets `𝒫_τ`, and `lam` for the
smallest positive Lyapunov exponent `λ`. -/
structure PesinData (T : M ≃ₜ M) (μ : Measure M) where
  Wu : M → ℝ → Set M
  Wu_mono : ∀ x r r', r ≤ r' → Wu x r ⊆ Wu x r'
  P : ℝ → Set M
  P_meas : ∀ τ, MeasurableSet (P τ)
  /-- (i) `𝒫_τ ⊂ 𝒫_τ'` for `τ' < τ` -/
  P_anti : ∀ τ τ', 0 < τ' → τ' < τ → P τ ⊆ P τ'
  /-- (i) `μ(𝒫_τ) → 1` as `τ → 0`. -/
  P_tendsto : Tendsto (fun τ => μ (P τ)) (𝓝[>] 0) (𝓝 1)
  ξ : ℝ → ℝ
  ξ_pos : ∀ τ, 0 < τ → 0 < ξ τ
  C : ℝ → ℝ
  lam : ℝ
  lam_pos : 0 < lam
  /-- (iii) the backward contraction (4.2). -/
  backward : ∀ τ, 0 < τ → ∀ x ∈ P τ, ∀ y ∈ Wu x (ξ τ), ∀ i : ℕ,
    dist (T.symm^[i] x) (T.symm^[i] y) ≤ C τ * Real.exp (-lam * i / 2)

/-- The pieces of Proposition 4.7 for given `q` and `m`, together with the couplings of
Proposition 4.8.  `Ξ` is the set of pieces, `piece w ⊂ M` the piece itself, `ζ` the quotient
measure and `cond w = μ_W` the conditional measures. -/
structure PiecesData (T : M ≃ₜ M) (μ : Measure M) (D : PesinData T μ)
    (ω q r Cq cq : ℝ) (m : ℕ) where
  Ξ : Type u
  mΞ : MeasurableSpace Ξ
  /-- (i) the set `𝒦_{q,m}` -/
  K : Set M
  K_meas : MeasurableSet K
  K_large : μ Kᶜ ≤ ENNReal.ofReal ω
  /-- (ii) the pieces -/
  piece : Ξ → Set M
  piece_disjoint : Pairwise (Function.onFun Disjoint piece)
  /-- (ii) each piece is a connected subset of an unstable manifold of intrinsic diameter
  `≤ r`; hence it lies in the intrinsic ball `W^u_r(x)` about each of its points. -/
  piece_sub : ∀ w, ∀ x ∈ piece w, piece w ⊆ D.Wu x r
  /-- (iii) the quotient measure and the conditional measures -/
  ζ : @Measure Ξ mΞ
  cond : @Kernel Ξ M mΞ _
  cond_isMarkov : @IsMarkovKernel Ξ M mΞ _ cond
  cond_piece : ∀ w, ∀ᵐ y ∂(cond w), y ∈ piece w
  /-- (iii) the disintegration (4.4) -/
  disint : ∀ E, MeasurableSet E → μ (E ∩ K) = @lintegral Ξ mΞ ζ (fun w => cond w E)
  /-- Proposition 4.8: the couplings (4.5). -/
  coupling : ∀ᵐ p ∂(@Measure.prod Ξ Ξ mΞ mΞ ζ ζ), ∃ Q : Measure (M × M),
    IsProbabilityMeasure Q ∧ Q.map Prod.fst = cond p.1 ∧ Q.map Prod.snd = cond p.2 ∧
    Q {z | ∀ i : ℕ, ⌊q * m⌋₊ ≤ i → i ≤ m →
        dist (T^[i] z.1) (T^[i] z.2) ≤ Cq * Real.exp (-cq * m)}ᶜ ≤ ENNReal.ofReal ω

/-- Everything the paper uses of the SRB property (Remark 5.2): Theorem 4.4 and
Propositions 4.7 and 4.8. -/
structure SRBInput (T : M ≃ₜ M) (μ : Measure M) where
  pesin : PesinData T μ
  q₀ : ℝ
  q₀_pos : 0 < q₀
  q₀_lt_one : q₀ < 1
  ω : ℝ → ℝ
  ω_pos : ∀ q, 0 < q → q < q₀ → 0 < ω q
  ω_lt_one : ∀ q, 0 < q → q < q₀ → ω q < 1
  ω_tendsto : Tendsto ω (𝓝[>] 0) (𝓝 0)
  r : ℝ → ℕ → ℝ
  r_pos : ∀ q m, 0 < r q m
  r_tendsto : ∀ q, 0 < q → q < q₀ → Tendsto (r q) atTop (𝓝 0)
  m₀ : ℝ → ℕ
  Cq : ℝ → ℝ
  cq : ℝ → ℝ
  cq_pos : ∀ q, 0 < q → q < q₀ → 0 < cq q
  pieces : ∀ q, 0 < q → q < q₀ → ∀ m, m₀ q ≤ m →
    PiecesData T μ pesin (ω q) q (r q m) (Cq q) (cq q) m

/-- An SRB measure, as used in the paper: the SRB input of Section 4 together with the absence
of atoms, which follows from the absolute continuity of the conditional measures (Section 4.1). -/
structure SRBMeasure (T : M ≃ₜ M) (μ : Measure M) extends SRBInput T μ where
  noAtoms : ∀ x, μ {x} = 0

end SRB

/-! ## The manifold model (H1) -/

/-- The properties of a compact Riemannian manifold `M` of dimension `d_M ≥ 1` used in the paper,
beyond its Riemannian distance:
* `Smooth` is the class `C^∞(M)`; it contains the constants and is closed under subtraction;
* `bump` is Lemma 7.1 (the bound `‖φ‖_{C^α} ≤ 3/ρ` follows from the Lipschitz bound `2/ρ`);
* `packing` is the volume argument in Step 1 of the proof of Proposition 7.3. -/
structure ManifoldModel (M : Type*) [MetricSpace M] where
  dim : ℕ
  one_le_dim : 1 ≤ dim
  Smooth : Set (M → ℝ)
  smooth_const : ∀ a : ℝ, (fun _ => a) ∈ Smooth
  smooth_sub : ∀ φ ψ, φ ∈ Smooth → ψ ∈ Smooth → φ - ψ ∈ Smooth
  ρM : ℝ
  ρM_pos : 0 < ρM
  ρM_le_one : ρM ≤ 1
  bump : ∀ z : M, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρM → ∃ φ ∈ Smooth,
    (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ (∀ y ∈ Metric.ball z ρ, φ y = 1) ∧
    (∀ y ∉ Metric.ball z (2 * ρ), φ y = 0) ∧ ∀ x y, |φ x - φ y| ≤ 2 / ρ * dist x y
  CM : ℝ
  packing : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ F : Finset M,
    (F : Set M).Pairwise (fun x y => r / 2 ≤ dist x y) → (F.card : ℝ) ≤ CM * r ^ (-(dim : ℝ))

end RenormalisationCLT
