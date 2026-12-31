# Bounded prime gaps under the generalized Elliott–Halberstam conjecture, in Lean 4

A Lean 4 proof of Polymath8b Theorem 1.4 (xii): the generalized Elliott–Halberstam conjecture
(`GEH[ϑ]` for all `0 < ϑ < 1`, Claim 2.6) implies

$$\liminf_{n \to \infty} (p_{n+1} - p_n) \le 6 .$$

Reference: D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing
many primes*, Res. Math. Sci. 1:12 (2014), [arXiv:1407.4897](https://arxiv.org/abs/1407.4897).

The result is conditional. The generalized Elliott–Halberstam conjecture is a hypothesis of every
theorem; nothing here proves it.

## Status (31 Dec 2026)

On Lean `v4.38.0-rc2`, `lake build` succeeds, with no `sorry` and no `native_decide`.
`Solution.lean` proves the three theorems of `Challenge.lean`, each from
`GeneralizedElliottHalberstam` alone, with only the axioms `propext`, `Classical.choice`,
`Quot.sound`. `lake comparator --paranoid` (sandboxed) accepts `Solution` against `Challenge`
under Lean's kernel, `leanchecker-paranoid`, `con-leche` and `con-ron`.

Not done: no independent review. In particular no one other than the tools named below has
checked that `GEHAt` in `Challenge.lean` says what Claim 2.6 of the paper says.

| Theorem | Statement |
|---|---|
| `geh_implies_two_primes_in_admissible_three_tuple` | every admissible set of at least three shifts has infinitely many translates with two primes (`DHL[3, 2]`, Theorem 3.2 (xii)) |
| `geh_implies_prime_gap_le_6` | infinitely many primes `p` have another prime `q` with `p < q ≤ p + 6` |
| `geh_implies_nth_prime_gap_le_6` | `p_{n+1} ≤ p_n + 6` for arbitrarily large `n` |

## Layout

| Path | Content |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements, and their proofs |
| `src/GEHPrimeGaps/Statement.lean` | `GEHAt` (Claim 2.6), `GeneralizedElliottHalberstam`, `IsAdmissibleTuple`, `DHL` |
| `src/GEHPrimeGaps/Variational/` | Theorem 3.15: the piecewise polynomial on `(3/2)·R₃` with `ε = 1/4`, and `J(F) > 2 I(F)` |
| `src/GEHPrimeGaps/Arithmetic/` | the `W`-trick, Lemma 3.4, divisor bounds, algebra of `discrepancy` |
| `src/GEHPrimeGaps/Sieve/Interfaces*.lean` | the intermediate statements, as named propositions |
| `src/GEHPrimeGaps/Sieve/Lemma41.lean` | Lemma 4.1 |
| `src/GEHPrimeGaps/Sieve/LevelSieve.lean` | a weight with a level of distribution inside a sieve sum; Theorem 3.5 from `EH` |
| `src/GEHPrimeGaps/Sieve/GEHCutoffProof.lean` | Claim 2.6 cut to a window |
| `src/GEHPrimeGaps/Sieve/ThetaLevelProof.lean` | Proposition 2.7: `GEH[ϑ]` implies `EH[ϑ]` |
| `src/GEHPrimeGaps/Sieve/RoughLevelProof.lean` | (63): level of distribution on integers with no small prime factor |
| `src/GEHPrimeGaps/Sieve/AlmostPrimeMain.lean`, `RoughMeanProof.lean` | (64): the mean on such integers |
| `src/GEHPrimeGaps/Sieve/AlmostPrimalityProof.lean` | Proposition 4.2, in the form used |
| `src/GEHPrimeGaps/Sieve/NonPrimeProof.lean` | Theorem 3.6 (ii) from the above |
| `src/GEHPrimeGaps/Sieve/SiegelWalfiszFromCharacters.lean` | Siegel–Walfisz for `θ` in residue classes, from the character form |
| `src/GEHPrimeGaps/Sieve/AsymptoticsProof.lean` | Theorems 3.5 and 3.6 (ii) from `GEHAt ϑ` |
| `src/GEHPrimeGaps/Reduction/` | §5.4 (the tensor system), Theorem 3.14 in sieve form, and the final assembly |
| `BombieriVinogradov/`, `Robin1984/` | copied code: the Siegel–Walfisz theorem for characters. See `VENDORED.md` |
| `PrimeNumberTheoremAnd/` | copied code: the 82 modules of that library which the Siegel–Walfisz proof uses. See `VENDORED.md` |

`Sieve/SiegelWalfiszProof.lean` derives the same Siegel–Walfisz statement from the
Bombieri–Vinogradov theorem taken as a hypothesis. It is not used by the final theorems.

## Dependencies

Mathlib is the only dependency, pinned in `lake-manifest.json`. The Siegel–Walfisz theorem is
not in Mathlib; its proof is copied into this repository from `kimihiro64/bombieri-vinogradov`,
together with the modules of `AxiomMath/PrimeNumberTheoremAnd` that it uses (all Apache-2.0), as
described in `VENDORED.md`.

## Authorship, AI involvement and review

- Author and maintainer: Siddhartha Mahajan, who directed the work.
- The first version (statements, the variational certificate, the combinatorial lemmas, drafts of
  the analytic files) was written with Google Antigravity (Gemini).
- The proof architecture after that, the reduction to named intermediate statements, the vendoring
  of the Siegel–Walfisz proof and the final assembly were done with Claude Code (Claude Fable 5.2).
  The individual analytic files were written or repaired by Claude Sonnet 5.6 subagents working
  from briefs, each checked by a build and an axiom check before being accepted.
- The moves from Lean `v4.33.0-rc1` to `v4.38.0-rc2` (proof repairs, listed for the copied code
  in `VENDORED.md`) were also made by Claude Sonnet 5.6 subagents and checked the same way.
- `BombieriVinogradov/` and `Robin1984/` are the work of Jonas Whidden, and
  `PrimeNumberTheoremAnd/` of the contributors of the Prime Number Theorem And project; see
  `VENDORED.md`.
- Checking: a full `lake build`, `#print axioms` for the three theorems, a search for `sorry`,
  `axiom` and `native_decide`, module-header and line-limit checks across all 781 Lean files, a
  comparison of the definitions in `Challenge.lean` with those in
  `src/GEHPrimeGaps/Statement.lean`, and `lake comparator --paranoid`.
- No human has reviewed the Lean proofs or checked that `GEHAt` matches Claim 2.6. That match was
  compared only by the tools above during this work.

## Building

```sh
lake exe cache get
lake build
lake comparator
```

`lake exe cache get` fetches prebuilt Mathlib. The other 780 or so modules are compiled from
source.

## License

Apache-2.0. See `LICENSE`, `NOTICE` and `VENDORED.md`.
