# Density frontiers for prime sums

Preprint and Lean 4 formalization by Joseph S. Farland (ORCID [0009-0007-6809-804X](https://orcid.org/0009-0007-6809-804X)).

Three density questions about sums of primes:

1. **Prime-free sumsets.** Let A₁, …, A_r ⊆ [1, N] be sets whose sumset A₁ + ⋯ + A_r contains no prime. The paper finds the exact region of density vectors (|A₁|/N, …, |A_r|/N) that can occur, for every r ≥ 2.
   - For r = 2 the region lies under an explicit singular involution Φ, with Φ(1/2) = 1/2, Φ(1/6) = 2/3 and Φ(7/30) = 8/15.
   - The core result is a Pareto-frontier theorem for cross-intersecting families under product measures. For r ≥ 3 it needs the condition w₃ ≤ 1/2.
2. **Density exactly 1/2.** A set of primes with relative lower density at least 1/2 in every reduced residue class gives almost all even N as a sum of two of its elements. This is the boundary case of Alsetri–Shao.
3. **Ramsey–Goldbach.** Colour the primes in 2 colours. The even N with many monochromatic representations then have lower density at least 1/2 − 0.0032061. The paper also gives bounds for k colours.

## Contents

- `paper/density_frontiers.tex`, `paper/refs.bib`: the preprint (amsart).
- `lean/`: Lean 4 (v4.38.0-rc2) with Mathlib (pinned).
  - `TwoSet`: the two-set frontier theorem in full, for every K and weights in (0, 1/2], covering both domination and attainment.
  - `TripleChain`: the three-set (triple-chain) theorem in full, for every K, with weights from w₃ on at most 1/2. It also has the corner count (3^K − 1)/2, the antichain property, attainment, and the r-chain point count.
  - `Ramsey`: the identities and the exact constants (951/1960, 7/15, θ₃, and the spectral bounds checked by the kernel). The analytic reduction enters as named hypotheses.
  - `HalfDensity`: the finite-group covering lemma and the reduction from a local condition plus transference. The transference is a named hypothesis.

  There is no `sorry` and no `native_decide`. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. Section "Formal verification" of the paper maps each statement to its Lean name. Two parts are not formalized: domination for r ≥ 4, and the transfer to the primes.

Build:

```
cd lean
lake exe cache get
lake build
```

## AI assistance

Joseph S. Farland directed this work and takes responsibility for it. Claude (Anthropic) agents found the results, drafted the proofs and wrote the Lean code. The proofs were checked by independent AI referee passes, and in part by Lean. No human referee has reviewed the work yet.

## License

Apache-2.0.
