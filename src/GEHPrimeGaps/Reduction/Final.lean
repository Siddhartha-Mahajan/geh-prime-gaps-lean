/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Reduction.Main
public import GEHPrimeGaps.Reduction.TensorApprox
public import GEHPrimeGaps.Sieve.AsymptoticsProof

/-!
# Bounded gaps under `GEH`: the final assembly

The three analytic inputs of `Reduction/Main.lean` are discharged:

* the smooth tensor system, by `Reduction/TensorApprox.lean` (Polymath8b §5.4);
* Theorem 3.6 (ii) and Theorem 3.5, by `Sieve/AsymptoticsProof.lean`.

The only hypothesis left is the generalized Elliott–Halberstam conjecture.

## Main results

* `GEHPrimeGaps.analyticInputs`: the inputs of `Reduction/Main.lean`.
* `GEHPrimeGaps.DHL_three_two`: `DHL[3, 2]` under `GEH`.
* `GEHPrimeGaps.two_primes_in_admissible_three_tuple`, `GEHPrimeGaps.prime_gap_le_6`,
  `GEHPrimeGaps.nth_prime_gap_le_6`: Polymath8b Theorem 3.2 (xii) and Theorem 1.4 (xii).
-/

@[expose] public section

namespace GEHPrimeGaps

open Reduction Variational

/-- The analytic inputs of `Reduction/Main.lean`. -/
theorem analyticInputs : AnalyticInputs where
  tensor := fun ϑ hϑ0 hϑ1 hr => exists_smoothTensorSystem polymath8bWitness ϑ hϑ0 hϑ1 hr
  nonPrime := fun hGEH ϑ hϑ0 hϑ1 => nonPrimeAsymptotic_of_GEHAt hϑ0 hϑ1 (hGEH ϑ hϑ0 hϑ1)
  prime := fun hGEH ϑ hϑ0 hϑ1 => primeAsymptotic_of_GEHAt hϑ0 hϑ1 (hGEH ϑ hϑ0 hϑ1)

/-- **`DHL[3, 2]` under the generalized Elliott–Halberstam conjecture.** -/
theorem DHL_three_two (hGEH : GeneralizedElliottHalberstam) : DHL 3 2 :=
  DHL_three_two_of_inputs analyticInputs hGEH

/-- **Polymath8b Theorem 3.2 (xii).** Under the generalized Elliott–Halberstam conjecture, every
admissible set of at least three shifts has infinitely many translates containing at least two
primes. -/
theorem two_primes_in_admissible_three_tuple (hGEH : GeneralizedElliottHalberstam)
    (H : Finset ℕ) (hcard : 3 ≤ H.card) (hadm : IsAdmissibleTuple H) :
    ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (H.filter fun h ↦ (n + h).Prime).card :=
  two_primes_in_admissible_three_tuple_of_inputs analyticInputs hGEH H hcard hadm

/-- **Polymath8b Theorem 1.4 (xii), `H₁ ≤ 6`.** Under the generalized Elliott–Halberstam
conjecture, there are infinitely many primes `p` with another prime `q` satisfying
`p < q ≤ p + 6`. -/
theorem prime_gap_le_6 (hGEH : GeneralizedElliottHalberstam) :
    ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ ∃ q, p < q ∧ q ≤ p + 6 ∧ q.Prime :=
  prime_gap_le_6_of_inputs analyticInputs hGEH

/-- **Polymath8b Theorem 1.4 (xii)** for the `n`-th prime: under the generalized
Elliott–Halberstam conjecture, `p_{n+1} ≤ p_n + 6` for arbitrarily large `n`. -/
theorem nth_prime_gap_le_6 (hGEH : GeneralizedElliottHalberstam) :
    ∀ N : ℕ, ∃ n ≥ N, Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime n + 6 :=
  nth_prime_gap_le_6_of_inputs analyticInputs hGEH

end GEHPrimeGaps
