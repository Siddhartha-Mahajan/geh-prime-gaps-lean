# Bounded prime gaps under the generalized Elliott–Halberstam conjecture, in Lean 4

A Lean 4 proof of Theorem 1.4 (xii) and Theorem 3.2 (xii) of D. H. J. Polymath, *Variants of the
Selberg sieve, and bounded intervals containing many primes*, Res. Math. Sci. 1:12 (2014)
([arXiv:1407.4897](https://arxiv.org/abs/1407.4897)): assuming the generalized Elliott–Halberstam
conjecture (`GEH[ϑ]` for all `0 < ϑ < 1`, Claim 2.6),

$$\liminf_{n \to \infty} (p_{n+1} - p_n) \le 6 .$$

This improves Maynard's conditional bound `12` under the ordinary Elliott–Halberstam conjecture
(J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383–413,
[doi](https://doi.org/10.4007/annals.2015.181.1.7)) using Polymath8b's enlarged-simplex sieve.
The generalized conjecture originates in E. Bombieri, J. B. Friedlander, and H. Iwaniec, *Primes
in arithmetic progressions to large moduli*, Acta Math. 156 (1986), 203–251, Conjecture 1
([doi](https://doi.org/10.1007/BF02399204)), and is formulated in Polymath8b Claim 2.6 with
uniformity over primitive residue classes and pointwise divisor-log bounds.

The result is conditional. The generalized Elliott–Halberstam conjecture is a hypothesis of every
theorem here; nothing in this repository proves it.

## The statements

[`Challenge.lean`](Challenge.lean) imports only Mathlib and states three theorems, each taking
`hGEH : GeneralizedElliottHalberstam` as its sole unproven hypothesis.

| Theorem | Statement |
|---|---|
| `geh_implies_two_primes_in_admissible_three_tuple` | every admissible set of at least three shifts has infinitely many translates with at least two primes (`DHL[3, 2]`, Theorem 3.2 (xii)) |
| `geh_implies_prime_gap_le_6` | infinitely many primes `p` have another prime `q` with `p < q ≤ p + 6` |
| `geh_implies_nth_prime_gap_le_6` | `p_{n+1} ≤ p_n + 6` for arbitrarily large `n`, where `p_n = Nat.nth Nat.Prime n` |

[`Solution.lean`](Solution.lean) proves the three theorems with zero `sorry` and zero
`native_decide`, using only `[propext, Classical.choice, Quot.sound]`.
[`comparator.json`](comparator.json) configures `lake comparator` to check `Solution` against
`Challenge`.

### Definitions in `Challenge.lean` and correspondence with Polymath8b Claim 2.6

Because no formal statement of GEH currently exists in Mathlib or
`google-deepmind/formal-conjectures`, [`Challenge.lean`](Challenge.lean) transcribes Polymath8b
Definition 2.1 and Claim 2.6 directly into Mathlib-only Lean 4:

- `dirichletConv α β n := ∑ d ∈ n.divisors, α d * β (n / d)`: Dirichlet convolution `(α * β)(n)`,
  vanishing at `n = 0` since `Nat.divisors 0 = ∅`.
- `discrepancy f q a`: `(∑' n, if n % q = a % q then f n else 0) - (1 / φ(q)) * (∑' n, if Nat.Coprime n q then f n else 0)`,
  matching Polymath8b Definition 2.1, eq. (3), for finitely supported sequences `f : ℕ → ℝ`
  (automatically finitely supported here because `α x` and `β x` are supported on `[N x, 2 N x]`
  and `[M x, 2 M x]`, with `N x, M x ≥ x ^ ε` forcing `α x 0 = β x 0 = 0` for large `x`).
- `GEHAt ϑ` (Polymath8b Claim 2.6, eqs. (6)–(8)): universally quantifies over fixed `ε > 0`,
  `A ≥ 1`, scale families `N, M : ℝ → ℝ` with `x ^ ε ≤ N x, M x ≤ x ^ (1 - ε)` and
  `c₁ x ≤ N x * M x ≤ c₂ x`, real sequences `α x, β x` supported on `[N x, 2 N x]` and
  `[M x, 2 M x]` satisfying pointwise bounds `|α x n| ≤ Cα * τ(n)^Kα * (log x)^Lα` and
  `|β x m| ≤ Cβ * τ(m)^Kβ * (log x)^Lβ` (eq. (6), with natural exponents `K, L` representing
  `O(1)`), and `β x` satisfying the Siegel–Walfisz type bound
  `|Δ(β x · 1_{(·, r) = 1}; a(q))| ≤ Csw * τ(q r)^Ksw * M x * (log x)^(-A')` for every fixed
  `A' ≥ 1` uniformly in `q, r ≥ 1` and `(a, q) = 1` (eq. (7)). The conclusion is
  `∑_{1 ≤ q ≤ ⌊x^ϑ⌋₊} sup_{a ∈ (ZMod q)ˣ} |Δ(α x * β x; a(q))| ≤ C * x * (log x)^(-A)` (eq. (8)).
- `GeneralizedElliottHalberstam`: `∀ ϑ, 0 < ϑ → ϑ < 1 → GEHAt ϑ`. Because `ε > 0` and
  `0 < ϑ < 1` are universally quantified, the exact bounds `x ^ ε ≤ N, M ≤ x ^ (1 - ε)` and
  `q ≤ ⌊x ^ ϑ⌋₊` are equivalent to Polymath8b's `≪̃` (`x^{o(1)}`) scale and modulus bounds
  (by shrinking `ε` and slightly increasing `ϑ`). This equivalence is an informal remark; it
  is not proved in Lean.
- `IsAdmissibleTuple H`: for every prime `p`, `(H.image (· % p)).card < p`.

## Proof outline

The proof follows Polymath8b's `k = 3`, `ε = 1 / 4` chain for `DHL[3, 2]`, organized internally
around named intermediate propositions in `src/GEHPrimeGaps/Sieve/Interfaces*.lean`,
`Sieve/Asymptotics.lean` (`PrimeAsymptotic`, `NonPrimeAsymptotic`),
`Reduction/TensorSystem.lean` (`SmoothTensorSystem`) and `Reduction/Main.lean`:

1. **Variational witness — Theorem 3.15 (`src/GEHPrimeGaps/Variational/`):** Defines the
   enlarged 3-simplex `simplex3 = {(x, y, z) ≥ 0 : x + y + z ≤ 3/2}` and Polymath8b's
   `S₃`-symmetric piecewise polynomial `F_witness` (degree `≤ 3` on the 9 active polytopes
   `A, B, C, E, S, T, U, G, H` of the fundamental sector `R_xyz = {0 < y < x < z}`, zero on `D`,
   extended to all 6 sectors via `(mid3, min3, max3)`). Proves all six vanishing-marginal
   identities (eqs. (135)–(140) on `5/4 < x + y < 3/2`) in `Marginal.lean`, evaluates exact
   rational antiderivatives for the 15 pieces of `funcI` (`EvalI1`, `EvalI2`, `IntegralsI`,
   summing on `R_xyz` and multiplying by `6`) and the 8 regions of `funcJ` (`EvalJz`, `EvalJ1`,
   `EvalJ2`, `IntegralsJ`), yielding `funcI F_witness = 62082439864241 / 507343011840`,
   `funcJ F_witness = 9933190664926733 / 40587440947200`, and `2 * funcI < funcJ`.
2. **Regularization and tensor approximation — §5.4 (`src/GEHPrimeGaps/Reduction/`):** Given
   `ϑ = (1 + 2 I / J) / 2 ∈ (0, 1)`, `Regularize.lean` rescales by `ϑ / 2 - η`, translates away
   from the boundary, and convolves with a symmetric product bump to obtain a `C^∞` witness `F₃`
   preserving the vanishing-marginal condition. `TensorApprox.lean` constructs a
   `SmoothTensorSystem ϑ`: `(c, f, S)` approximates the `leftCutoff`-modulated 3D antiderivative
   `H_lc` across all 8 mixed partials (`Bool × Bool × Bool`) via a fixed partition of unity and
   3D Landau polynomial kernel convolution (satisfying eqs. (93)–(94)), while `(d, g, Sg)`
   similarly approximates a smoothly truncated marginal `χ(u + v) M(F₃)(u, v)` to implement the
   pointwise lower bound `x(n)² ≥ x₁(n) (2 x(n) - x₁(n))` with no boundary derivative blowup.
3. **Unconditional Siegel–Walfisz (`BombieriVinogradov/`, `Robin1984/`, `PrimeNumberTheoremAnd/`,
   `Sieve/SiegelWalfiszFromCharacters.lean`, `Sieve/AsymptoticsProof.lean`):**
   `AsymptoticsProof.lean` obtains the character form `CharacterSiegelWalfisz`
   (`Sieve/Interfaces4.lean`) from `BombieriVinogradov.SiegelWalfisz.siegel_walfisz` (vendored
   from `kimihiro64/bombieri-vinogradov`). `SiegelWalfiszFromCharacters.lean` deduces
   `SiegelWalfiszTheta` for all moduli `q ≥ 1` from it, using character orthogonality,
   `ψ(x) - θ(x) = O(√x log x)`, and trivial bounds for `q > (log x)^(A + 2)`.
4. **From `GEHAt ϑ` to a level of distribution for the primes and for rough numbers
   (`GEHCutoffProof.lean`, `ThetaLevelProof.lean`, `RoughLevelProof.lean`):** `GEHCutoffProof`
   proves `GEHCutoff ϑ` (`Sieve/Interfaces2.lean`), a form of Claim 2.6 with the convolution cut
   to an arbitrary window `[X₁, X₂] ⊆ [x, 3x]`, uniformly in the window, for `α` supported on
   `[x^ε, x^(1-ε)]` and `β ≥ 0`, both bounded by a power of `log x`. It splits `α` into blocks
   of ratio `1 + (log x)^(-k)` and applies `GEHAt ϑ` to a worst-case block sequence.
   `ThetaLevelProof` follows the argument of Proposition 2.7: it applies Vaughan's identity at
   `u = v = x ^ ((1 - ϑ) / 4)` to deduce `ThetaLevelU ϑ` from `GEHCutoff ϑ` and
   `SiegelWalfiszTheta`. `ThetaLevelU ϑ` is the level of distribution `ϑ` for the weight
   `θ(n) = log n` on primes, uniformly over windows `[X₁, X₂] ⊆ [x, 3x]`; this is the form of
   `EH[ϑ]` that the rest of the proof uses. The von Mangoldt form of Claim 2.2 (`EHAt` in
   `Statement.lean`) is defined but is not proved or used. `RoughLevelProof` proves Polymath8b
   (63) (`RoughLevel ϑ`) by decomposing `x^ε`-rough integers into logarithmic blocks of width
   `δ = (log x)^(-(A + 3))` and routing the prime, composite, and repeated-block pieces through
   `ThetaLevelU ϑ`, `GEHCutoff ϑ` and `SiegelWalfiszTheta`.
5. **Sieve asymptotics — Theorems 3.5 and 3.6 (ii) for `k = 3` (`FourierRep.lean`, `Lemma41.lean`,
   `LevelSieve.lean`, `PrimePNTBounds.lean`, `ChebyshevWindowProof.lean`, `HilbertSimplex.lean`,
   `HilbertId.lean`, `PrimeSimplexAsymptotic.lean`, `AlmostPrimeMain.lean`, `RoughMeanProof.lean`,
   `AlmostPrimalityProof.lean`, `NonPrimeProof.lean`, `AsymptoticsProof.lean`):**
   - `FourierRep` and `Lemma41` prove Lemma 4.1 uniformly via rescaled Fourier inversion and the
     simple pole of `ζ(s)` at `s = 1`.
   - `LevelSieve` proves a single `k = 3` sieve-insertion lemma for any `x^δ`-rough weight with a
     level of distribution `ϑ`. Specializing to `chebyshevTheta` (with `ChebyshevWindowProof`
     from `PrimeNumberTheoremAnd.MediumPNT`) gives Theorem 3.5 (`PrimeAsymptotic ϑ`).
   - For Theorem 3.6 (ii) (`NonPrimeAsymptotic ϑ`), `NonPrimeProof` splits according to whether
     the least prime factor of `n + h₀` exceeds `x^ε`. The rough part goes through `LevelSieve`,
     `RoughLevel ϑ`, and `RoughMean` (eq. (64), proved in `AlmostPrimeMain`,
     `PrimeSimplexAsymptotic`, `HilbertSimplex` (Lemma 4.4) and `HilbertId` (the Hilbert-space
     variance identity, eqs. (66)–(70))). The remaining part, where `n + h₀` has a prime factor
     at most `x^ε`, is `O(ε B⁻³ x / W)` by `AlmostPrimalityProof` (the consequence of
     Proposition 4.2 eq. (49) used in §4.5, via the Fourier bound `4^ω(m)`, a single Euler
     product, Lemma 4.1 Selberg upper bound, and Chebyshev's bound).
6. **Endgame (`Reduction/Assembly.lean`, `Reduction/Main.lean`, `Reduction/Final.lean`,
   `Arithmetic/Admissible.lean`, `Arithmetic/ManyPrimes.lean`):** The sieve weight is
   `ν(n) = (∑_j c_j ∏_i λ_{f_{j,i}}(n + h_i))²`, built from a `SmoothTensorSystem ϑ`.
   `Assembly.lean` bounds `∑ ν(n)` from above with `NonPrimeAsymptotic ϑ`, using the support
   condition (93) to find, for each pair of terms, a coordinate to which Theorem 3.6 (ii)
   applies. It bounds `∑ ν(n) θ(n + h_i)` from below with `PrimeAsymptotic ϑ`, using
   `X² ≥ 2 X X₁ - X₁²`, condition (94) and the support bound on `g`. Lemma 3.4
   (`ManyPrimes.lean`) then gives `DHL 3 2`, and `DHL 3 2` applied to the admissible 3-tuple
   `{0, 2, 6}` gives `H₁ ≤ 6`. `Main.lean` uses the hypothesis at the single level
   `ϑ = (1 + 2 I / J) / 2`, which is about `1 - 1.4 × 10⁻⁸`.

## Scope and limitations

- Proves Polymath8b Theorem 3.2 (xii) (`DHL[3, 2]`) and Theorem 1.4 (xii) (`H₁ ≤ 6`) under
  `GeneralizedElliottHalberstam`.
- Does not prove GEH, any other part of Polymath8b Theorem 1.4 or Theorem 3.2, or the Section 8
  parity-problem discussion showing that sieve methods of this kind cannot reach below `6`.
- Theorems 3.5, 3.6 (ii) and 3.14 are proved only in the case `k = 3` needed for `DHL[3, 2]`,
  and of Proposition 4.2 only the consequence of eq. (49) used in §4.5. Proposition 2.7 is
  proved in the form `ThetaLevelU ϑ` described in step 4, not for the von Mangoldt function.
- `Sieve/SiegelWalfiszProof.lean` (and its interface `Sieve/Interfaces3.lean`) contain an
  alternative derivation of `SiegelWalfiszTheta` from `BombieriVinogradovStatement` taken as a
  hypothesis. That theorem is **not** used by `AsymptoticsProof.lean` or `Solution.lean`.
  `SiegelWalfiszFromCharacters.lean` imports the file, but uses only three elementary helper
  lemmas from it (`card_mod_le_real`, `log_rpow_le`, `one_le_log_of_three_le`).
- Related formalization: Axiom Math's [`PrimeGapsLib`](https://github.com/AxiomMath/PrimeGapsLib)
  (Palomar `PALOMAR-2026-08-18-000002`) proves, from the Bombieri–Vinogradov theorem as a
  hypothesis, that prime gaps are at most `246` infinitely often, following the same paper. This
  repository does not import or copy it.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean`, `Solution.lean` | the Mathlib-only statements, and their proofs |
| `src/GEHPrimeGaps/Statement.lean` | `GEHAt` (Claim 2.6), `GeneralizedElliottHalberstam`, `IsAdmissibleTuple`, `EHAt`, `DHL` |
| `src/GEHPrimeGaps/Variational/` | Theorem 3.15: piecewise polynomial on `(3/2)·R₃` with `ε = 1/4`, vanishing marginals, and `J(F) > 2 I(F)` |
| `src/GEHPrimeGaps/Arithmetic/` | the `W`-trick, `{0, 2, 6}` admissibility, Lemma 3.4, divisor bounds, algebra of `discrepancy` |
| `src/GEHPrimeGaps/Sieve/Interfaces*.lean` | named intermediate propositions (`Interfaces3.lean` is for the unused BV route) |
| `src/GEHPrimeGaps/Sieve/Weights.lean`, `Asymptotics.lean` | the sieve weights `λ_F`, and the statements `PrimeAsymptotic ϑ` and `NonPrimeAsymptotic ϑ` |
| `src/GEHPrimeGaps/Sieve/FourierRep.lean`, `Lemma41*.lean` | Lemma 4.1 (uniform Fourier/zeta sieve asymptotic) |
| `src/GEHPrimeGaps/Sieve/LevelSieve.lean` | `k = 3` level-of-distribution sieve insertion; Theorem 3.5 from `EH` |
| `src/GEHPrimeGaps/Sieve/GEHCutoffProof.lean` | Claim 2.6 cut uniformly to a window `[X₁, X₂] ⊆ [x, 3x]` |
| `src/GEHPrimeGaps/Sieve/ThetaLevelProof.lean` | the argument of Proposition 2.7: `GEHCutoff ϑ` and Siegel–Walfisz give `ThetaLevelU ϑ` via Vaughan's identity |
| `src/GEHPrimeGaps/Sieve/RoughLevelProof.lean` | eq. (63): level of distribution on `x^ε`-rough integers |
| `src/GEHPrimeGaps/Sieve/HilbertSimplex.lean`, `HilbertId.lean` | Lemma 4.4 and Hilbert-space variance identity (eqs. (66)–(70)) |
| `src/GEHPrimeGaps/Sieve/PrimePNTBounds.lean`, `PrimeSimplexAsymptotic.lean`, `AlmostPrimeMain.lean`, `RoughMeanProof.lean` | eq. (64): almost-prime dyadic mean and convergence to `∫₀¹ F' G'` |
| `src/GEHPrimeGaps/Sieve/AlmostPrimalityProof.lean` | Proposition 4.2 eq. (49) in the form used in §4.5 |
| `src/GEHPrimeGaps/Sieve/NonPrimeProof.lean` | Theorem 3.6 (ii) for `k = 3` from the above |
| `src/GEHPrimeGaps/Sieve/SiegelWalfiszFromCharacters.lean` | unconditional Siegel–Walfisz for `θ` in residue classes, from the character form |
| `src/GEHPrimeGaps/Sieve/AsymptoticsProof.lean` | Theorems 3.5 and 3.6 (ii) for `k = 3` from `GEHAt ϑ` |
| `src/GEHPrimeGaps/Reduction/` | §5.4 (`Regularize`, `TensorSystem`, `TensorApprox`), Theorem 3.14 (`Assembly`, `Main`), and final wiring (`Final`) |
| `BombieriVinogradov/`, `Robin1984/`, `PrimeNumberTheoremAnd/` | vendored Apache-2.0 code for unconditional Siegel–Walfisz and `MediumPNT`; see [`VENDORED.md`](VENDORED.md) |

## Dependencies

Mathlib is the only Lake dependency, pinned in `lake-manifest.json` (Lean `v4.38.0-rc2`). The
unconditional Siegel–Walfisz theorem and `MediumPNT` are vendored into this repository from
`kimihiro64/bombieri-vinogradov`, `kimihiro64/Robin1984`, `kimihiro64/PrimeNumberTheoremAnd`,
and `AxiomMath/PrimeNumberTheoremAnd` (all Apache-2.0), as documented in
[`VENDORED.md`](VENDORED.md) and [`NOTICE`](NOTICE).

## Authorship, AI involvement and review

- Author and maintainer: Siddhartha Mahajan, who conceived and directed the project.
- The first version (the statements in `Challenge.lean`, the variational certificate of
  Theorem 3.15, the arithmetic/combinatorial modules, `Sieve/Weights.lean`, Lemma 4.4 and the
  Hilbert-space variance identity in `HilbertSimplex.lean`/`HilbertId.lean`, and initial drafts
  of remaining analytic files) was written with Google Antigravity (Gemini 4 Neon, high
  reasoning, and Gemini 4 Helium). The same tools later drafted the proof outline above and
  aligned the module docstrings with it; the outline was then checked against the Lean source
  and corrected with Claude Code.
- The proof architecture after that, the reduction to named intermediate statements, the vendoring
  of the Siegel–Walfisz proof and `PrimeNumberTheoremAnd` modules, and the final assembly were
  done with Claude Code (Claude Fable 5.2). The remaining analytic files were written or repaired
  by Claude Sonnet 5.6 subagents working from briefs, each checked by a build and an axiom check
  before being accepted.
- The moves from Lean `v4.33.0-rc1` to `v4.38.0-rc2` (proof repairs, listed for the copied code
  in `VENDORED.md`) were made by Claude Sonnet 5.6 subagents and checked the same way.
- `BombieriVinogradov/` and `Robin1984/NicolasLandau/` are the work of Jonas Whidden. The two
  copied files in `Robin1984/Vendor/` come from his fork of `PrimeNumberTheoremAnd`;
  `RiemannXiDivisorZeros.lean` there is by Matteo Cipollina. `PrimeNumberTheoremAnd/` is the
  work of the contributors of the Prime Number Theorem And project. See `VENDORED.md`.
- Checking on Lean `v4.38.0-rc2`: a full `lake build`, `#print axioms` for the three theorems
  (`propext`, `Classical.choice`, `Quot.sound` only), a search for `sorry`, `axiom` and
  `native_decide`, module-header and line-limit checks across all 781 Lean files, a docstring and
  `Challenge.lean` vs. `Statement.lean` audit, and `lake comparator --paranoid` (sandboxed;
  Lean's kernel, `leanchecker-paranoid`, `con-leche`, and `con-ron` all accept).
- No independent human has reviewed the Lean proofs or checked that `GEHAt` matches Claim 2.6;
  that match was checked only by the AI tools named above during this work.

## Building

```sh
lake exe cache get
lake build
lake comparator
```

`lake exe cache get` fetches prebuilt Mathlib. The vendored and project modules (~780 files) are
compiled from source.

## License

Apache-2.0. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`VENDORED.md`](VENDORED.md).
