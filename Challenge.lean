/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Challenge statements: bounded prime gaps under the generalized Elliott–Halberstam conjecture

Mathlib-only statement of Polymath8b Theorem 1.4(xii) and Theorem 3.2(xii):
assuming the generalized Elliott–Halberstam conjecture (`GEH[ϑ]` for all `0 < ϑ < 1`,
Polymath8b Claim 2.6), every admissible 3-tuple has infinitely many translates containing
at least two primes (`DHL[3, 2]`), and consecutive primes differ by at most `6` infinitely
often (`H₁ ≤ 6`).
-/

@[expose] public section

open Filter

/-- Dirichlet convolution `(α * β)(n) = ∑_{d ∣ n} α(d) β(n / d)`.
At `n = 0`, `Nat.divisors 0 = ∅`, so `dirichletConv α β 0 = 0`. -/
def dirichletConv (α β : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, α d * β (n / d)

/-- Discrepancy of a finitely supported sequence `f : ℕ → ℝ` in the residue class `a (mod q)`
(Polymath8b, Definition 2.1, eq. (3)):
`Δ(f; a(q)) = ∑_{n ≡ a (q)} f(n) - (1 / φ(q)) ∑_{(n, q) = 1} f(n)`. -/
noncomputable def discrepancy (f : ℕ → ℝ) (q a : ℕ) : ℝ :=
  (∑' n : ℕ, if n % q = a % q then f n else 0) -
    (1 / (q.totient : ℝ)) * (∑' n : ℕ, if Nat.Coprime n q then f n else 0)

/-- The **Generalized Elliott–Halberstam conjecture** at level `ϑ ∈ (0, 1)`
(Polymath8b, Claim 2.6, eqs. (6)–(8)).

For every fixed `ε > 0` and `A ≥ 1`, and any families of scales `N, M` with
`x^ε ≤ N(x), M(x) ≤ x^(1-ε)` and `N(x) M(x) ≍ x`, and real sequences `α_x, β_x` supported on
`[N(x), 2 N(x)]` and `[M(x), 2 M(x)]` obeying pointwise divisor-log bounds (6) with `β_x`
obeying the Siegel–Walfisz type equidistribution bound (7) for every fixed `A' ≥ 1`, the
convolution `α_x * β_x` has total discrepancy `≪ x (log x)^(-A)` over moduli `1 ≤ q ≤ x^ϑ`. -/
def GEHAt (ϑ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 1 ≤ A →
  ∀ (N M : ℝ → ℝ) (α β : ℝ → ℕ → ℝ),
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ x in atTop,
        x ^ ε ≤ N x ∧ N x ≤ x ^ (1 - ε) ∧
        x ^ ε ≤ M x ∧ M x ≤ x ^ (1 - ε) ∧
        c₁ * x ≤ N x * M x ∧ N x * M x ≤ c₂ * x) →
    (∀ᶠ x in atTop,
      (∀ n : ℕ, α x n ≠ 0 → N x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N x) ∧
      (∀ m : ℕ, β x m ≠ 0 → M x ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M x)) →
    (∃ (Cα Cβ : ℝ) (Kα Lα Kβ Lβ : ℕ), 0 ≤ Cα ∧ 0 ≤ Cβ ∧
      ∀ᶠ x in atTop,
        (∀ n : ℕ, |α x n| ≤ Cα * ((n.divisors.card : ℝ) ^ Kα) * (Real.log x) ^ Lα) ∧
        (∀ m : ℕ, |β x m| ≤ Cβ * ((m.divisors.card : ℝ) ^ Kβ) * (Real.log x) ^ Lβ)) →
    (∀ A' : ℝ, 1 ≤ A' → ∃ (Csw : ℝ) (Ksw : ℕ), 0 ≤ Csw ∧
      ∀ᶠ x in atTop, ∀ q ≥ 1, ∀ r ≥ 1, ∀ a : ℕ, Nat.Coprime a q →
        |discrepancy (fun m ↦ if Nat.Coprime m r then β x m else 0) q a| ≤
          Csw * (((q * r).divisors.card : ℝ) ^ Ksw) * M x * (Real.log x) ^ (-A')) →
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x in atTop,
        ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ ϑ⌋₊,
          (⨆ a : (ZMod q)ˣ, |discrepancy (dirichletConv (α x) (β x)) q a.val.val|) ≤
            C * x * (Real.log x) ^ (-A)

/-- The **Generalized Elliott–Halberstam conjecture**: `GEH[ϑ]` holds for all `0 < ϑ < 1`. -/
def GeneralizedElliottHalberstam : Prop :=
  ∀ ϑ : ℝ, 0 < ϑ → ϑ < 1 → GEHAt ϑ

/-- A finite set of natural shifts `H` is admissible if it does not cover every residue class
modulo any prime `p`. -/
def IsAdmissibleTuple (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (H.image (· % p)).card < p

/-- Polymath8b Theorem 3.2(xii) (`DHL[3, 2]`): under the generalized Elliott–Halberstam
conjecture, every admissible finite set of at least three shifts has infinitely many
translates containing at least two primes. -/
theorem geh_implies_two_primes_in_admissible_three_tuple
    (hGEH : GeneralizedElliottHalberstam)
    (H : Finset ℕ) (hcard : 3 ≤ H.card) (hadm : IsAdmissibleTuple H) :
    ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (H.filter fun h ↦ (n + h).Prime).card := by
  sorry

/-- Polymath8b Theorem 1.4(xii) (`H₁ ≤ 6`): under the generalized Elliott–Halberstam
conjecture, there are infinitely many primes `p` with another prime `q` satisfying
`p < q ≤ p + 6`. -/
theorem geh_implies_prime_gap_le_6
    (hGEH : GeneralizedElliottHalberstam) :
    ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ ∃ q, p < q ∧ q ≤ p + 6 ∧ q.Prime := by
  sorry

/-- Polymath8b Theorem 1.4(xii) in terms of the `n`-th prime: under the generalized
Elliott–Halberstam conjecture, `p_{n+1} ≤ p_n + 6` for arbitrarily large `n`. -/
theorem geh_implies_nth_prime_gap_le_6
    (hGEH : GeneralizedElliottHalberstam) :
    ∀ N : ℕ, ∃ n ≥ N, Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime n + 6 := by
  sorry
