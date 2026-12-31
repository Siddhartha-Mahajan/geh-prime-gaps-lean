/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Statement
import GEHPrimeGaps.Reduction.Final

/-!
# Bounded prime gaps under the generalized Elliott–Halberstam conjecture

Proofs of the theorems stated in `Challenge.lean`. The definitions in the statements come from
`GEHPrimeGaps.Statement`, which repeats those of `Challenge.lean`.
-/

@[expose] public section

/-- Polymath8b Theorem 3.2(xii) (`DHL[3, 2]`): under the generalized Elliott–Halberstam
conjecture, every admissible finite set of at least three shifts has infinitely many
translates containing at least two primes. -/
theorem geh_implies_two_primes_in_admissible_three_tuple
    (hGEH : GeneralizedElliottHalberstam)
    (H : Finset ℕ) (hcard : 3 ≤ H.card) (hadm : IsAdmissibleTuple H) :
    ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (H.filter fun h ↦ (n + h).Prime).card :=
  GEHPrimeGaps.two_primes_in_admissible_three_tuple hGEH H hcard hadm

/-- Polymath8b Theorem 1.4(xii) (`H₁ ≤ 6`): under the generalized Elliott–Halberstam
conjecture, there are infinitely many primes `p` with another prime `q` satisfying
`p < q ≤ p + 6`. -/
theorem geh_implies_prime_gap_le_6
    (hGEH : GeneralizedElliottHalberstam) :
    ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ ∃ q, p < q ∧ q ≤ p + 6 ∧ q.Prime :=
  GEHPrimeGaps.prime_gap_le_6 hGEH

/-- Polymath8b Theorem 1.4(xii) in terms of the `n`-th prime: under the generalized
Elliott–Halberstam conjecture, `p_{n+1} ≤ p_n + 6` for arbitrarily large `n`. -/
theorem geh_implies_nth_prime_gap_le_6
    (hGEH : GeneralizedElliottHalberstam) :
    ∀ N : ℕ, ∃ n ≥ N, Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime n + 6 :=
  GEHPrimeGaps.nth_prime_gap_le_6 hGEH
