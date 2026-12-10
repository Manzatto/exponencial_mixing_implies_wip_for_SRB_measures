# Exponentially mixing SRB measures satisfy the weak invariance principle — Lean formalization

This repository formalizes the main results of M. M. Castro, *Exponentially mixing SRB measures satisfy the weak invariance principle: a renormalisation approach* ([https://arxiv.org/abs/2611.20966](https://arxiv.org/abs/2612.13991)).

The project uses Lean 4.36.0 and Mathlib 4.36.0.

## Main results

Import `RenormalisationCLT` to use the main results in the namespace `RenormalisationCLT`.

| Article | Content | Lean declaration |
| --- | --- | --- |
| Theorem A | A centred regular observable for an exponentially mixing SRB measure satisfies the CLT and the WIP with Green–Kubo variance. Variance zero characterises the `L²` coboundaries, and some smooth centred observable has positive variance. | [`Theorem_A`](RenormalisationCLT/MainResults.lean#L60) |
| Corollary B | An exponentially mixing invariant probability absolutely continuous with respect to Riemannian volume is SRB. The limit laws hold for every centred Hölder observable, and some smooth centred observable has positive variance. | [`Theorem_B`](RenormalisationCLT/MainResults.lean#L84) |
| Theorem C | Under exponential mixing, asymptotic independence of the past and future paths is equivalent to the WIP. Either condition implies the CLT. | [`Theorem_C`](RenormalisationCLT/MainResults.lean#L104) |

## Key steps in the proof

| Article | What the result provides | Where to find it in Lean |
| --- | --- | --- |
| Lemma 2.6 and Proposition 2.8 | The variance of the normalised Birkhoff sums converges to the Green–Kubo variance. This variance vanishes exactly for `L²` coboundaries. | [`Lemma_2_6`](RenormalisationCLT/Section2EM.lean#L341), [`Proposition_2_8`](RenormalisationCLT/Section2EM.lean#L492) |
| Lemma 3.1 and Corollary 3.2 | Exponential mixing of pairs gives the uniform fourth-moment bound $\lVert S_nf\rVert_4 \le C\sqrt n$, an $L^3$ bound for the running maximum, and uniform integrability of $(S_nf)^2/n$. The Lean moment lemma also gives bounds for every $p\ge 2$ and a stretched-exponential tail. | [`Lemma_3_2`](RenormalisationCLT/Section3.lean#L1134), [`Corollary_3_3`](RenormalisationCLT/Section3.lean#L1161). These declarations retain the earlier numbering. |
| Corollary 4.5 and Proposition 4.6 | The increment estimates give tightness. Asymptotic independence gives a concatenation identity for the subsequential limits at successive dyadic scales. | [`Corollary_4_5`](RenormalisationCLT/Section6Tight.lean#L322), [`Proposition_4_6`](RenormalisationCLT/Section6Fixed.lean#L54) |
| Lemmas 4.9, 4.11 and 4.12 | The dyadic renormalisation contracts in the Fourier distance $d_3$. This identifies the endpoint laws as Gaussian. The laws of the dyadic increments then identify the path law as Brownian. | [`Lemma_4_9_b`](RenormalisationCLT/Section6Fourier.lean#L273), [`Lemma_4_11`](RenormalisationCLT/Section6Ident.lean#L320), [`Lemma_4_12`](RenormalisationCLT/Section6Ident.lean#L412) |
| Theorem 5.6, effective form of Maldonado's Lemma 5.2 | The geometric construction partitions a set of measure greater than $1-\varepsilon$ into connected unstable pieces of exponentially small intrinsic diameter. It also gives conditional mass comparisons on common sets $B_j$ whose orbits stay exponentially close for $n$ iterates. | [`Pesin.Maldonado.maldonado_effective_exponential_pieces`](RenormalisationCLT/Pesin/Maldonado/WholePiecesCouplings.lean#L133), with the estimates collected in [`Lemma52Data`](RenormalisationCLT/Pesin/Maldonado/Lemma52Data.lean). |
| Proposition 5.7, coupling of unstable pieces | For any two pieces from the same partition, the coupling has the prescribed conditional measures as marginals. With probability at least $1-224\sqrt\varepsilon$, the coupled orbits stay exponentially close at every time from $\lfloor\varepsilon n\rfloor$ through $n$. The underlying construction in Lean bounds the failure probability by $3\varepsilon$. | [`Pesin.Maldonado.couple_effective_pieces_same_time`](RenormalisationCLT/Pesin/Maldonado/WholePiecesCouplings.lean#L195), [`Pesin.Maldonado.conditional_couplings_of_lemma52_pointwise`](RenormalisationCLT/Pesin/Maldonado/Bridge.lean#L81) |
| Proposition 6.1 | Backward contraction makes the past path nearly constant on each piece. The coupling makes the future path law nearly independent of the piece after the first $\lfloor\varepsilon n\rfloor$ iterates. The maximal inequality controls the contribution of those iterates, giving asymptotic independence of the full paths. | [`Proposition_6_1`](RenormalisationCLT/Section5.lean#L611), [`Proposition_6_1_prodSum`](RenormalisationCLT/Section5ProdSum.lean#L135), and [`Pesin.Maldonado.piecesData_at_effective_time`](RenormalisationCLT/Pesin/Maldonado/Bridge.lean#L188) |
| Proposition 7.4 and Theorem 7.5 | There is a smooth centred observable with positive variance under exponential mixing and non-atomicity. The positive Lyapunov exponent result, together with absolute continuity on unstable leaves, supplies the SRB hypothesis in Corollary B. | [`Proposition_7_4`](RenormalisationCLT/Section7.lean#L696), [`hasPositiveExponent_of_higherOrder_mixing`](RenormalisationCLT/MainTheoremsHigherOrder.lean#L37), and [`Theorem_B`](RenormalisationCLT/MainResults.lean#L84) |

The [Maldonado blueprint](RenormalisationCLT/Pesin/Maldonado/BLUEPRINT.md) follows the geometric construction in Appendix A, from good boxes and fake centre-stable foliations through the conditional mass and orbit estimates.

## Remarks

- **Remark 4.13.** Under exponential mixing, the scalar CLT is equivalent to the bounded Lipschitz distance between the law at length $2m$ and the renormalised law at length $m$ tending to zero. Asymptotic independence of the two adjacent endpoints suffices. [`Remark_4_13`](RenormalisationCLT/MainResults.lean#L124), [proof of the scalar criterion](RenormalisationCLT/Remark413.lean#L53).
- **Remark 4.14.** The path criterion in Theorem C holds without exponential mixing for a centred continuous observable of a measure-preserving homeomorphism of a compact metric space, under a uniform third absolute moment bound for $S_nf/\sqrt n$ and convergence of the normalised variances to $v$. The limit is Brownian motion with variance parameter $v$. [`Remark_4_14`](RenormalisationCLT/TheoremCWithoutMixing.lean#L314), [third-moment convergence lemma](RenormalisationCLT/CitedProofs/ThirdMoment.lean#L78).

[StatementAudit.md](docs/StatementAudit.md) compares the hypotheses and conclusions declaration by declaration. It also locates the use of the coupling estimates discussed in Remark 6.2 and the ingredients of the geometric proof listed in Remark A.8.

## Layout

```text
RenormalisationCLT.lean             Root import
RenormalisationCLT/
  MainResults.lean                 Theorems A and C, Corollary B, and imports for the remarks
  Remark413.lean                   Proof of the scalar criterion (Remark 4.13)
  TheoremCWithoutMixing.lean       Path criterion without exponential mixing (Remark 4.14)
  Basic.lean, Paths.lean           Mixing, Birkhoff sums and polygonal paths
  ZeroStartPaths.lean              Path space of the manuscript
  Section2*.lean, Section3.lean    Variance, covariance and moment estimates
  Section5*.lean, Section6*.lean   Asymptotic independence and renormalisation
  Section7*.lean                   Positive exponent and positive variance
  Manifold/, Pesin/                Riemannian geometry and unstable couplings
  CitedProofs/                     Proofs of results cited in the manuscript
ErgodicTheory/                     Ergodic and cocycle theory
Audit.lean                         Axiom audit
docs/StatementAudit.md             Statement-by-statement comparison
```

## Build

Install Lean through [elan](https://github.com/leanprover/elan). Then run:

```sh
lake exe cache get
lake --wfail build RenormalisationCLT RenormalisationCLT.MainTheoremsRiemannian RenormalisationCLT.Pesin.Maldonado.All
lake --wfail lean Audit.lean
```

[Audit.lean](Audit.lean) reports the axioms of the named results and checks every declaration in the two local libraries, including cited and auxiliary results. It fails if a source module is missing or a declaration depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`.
