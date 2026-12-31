/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Arithmetic.Admissible
public import GEHPrimeGaps.Sieve.Weights

/-!
# The sieve sum of Polymath8b Lemma 4.1: definitions

`lemma41Sum` is the left-hand side of eq. (36). It is defined here, apart from its asymptotic
(`Sieve/Lemma41.lean`), so that other files can use the definition.
-/

@[expose] public section

namespace GEHPrimeGaps.Sieve

/-- The pairwise-coprime condition appearing in Polymath8b Lemma 4.1 (eq. (36)). -/
def eulerCond {k : ℕ} (M : ℕ) (q : (Fin k → ℕ) × (Fin k → ℕ)) : Prop :=
  (∀ j, 1 ≤ q.1 j ∧ 1 ≤ q.2 j) ∧
  (∀ j, (Nat.lcm (q.1 j) (q.2 j)).Coprime M) ∧
  Pairwise (fun i j => (Nat.lcm (q.1 i) (q.2 i)).Coprime (Nat.lcm (q.1 j) (q.2 j)))

/-- The sieve sum on the left-hand side of Polymath8b Lemma 4.1 (eq. (36)). -/
noncomputable def lemma41Sum (useTotient : Bool) {k : ℕ}
    (F G : Fin k → ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  open Classical in
  ∑' p : (Fin k → ℕ) × (Fin k → ℕ),
    if (∀ j, 1 ≤ p.1 j ∧ 1 ≤ p.2 j) ∧
       (∀ j, (Nat.lcm (p.1 j) (p.2 j)).Coprime (sieveParamW x * N)) ∧
       Pairwise (fun i j => (Nat.lcm (p.1 i) (p.2 i)).Coprime (Nat.lcm (p.1 j) (p.2 j)))
    then
      ∏ j : Fin k,
        (ArithmeticFunction.moebius (p.1 j) : ℝ) * (ArithmeticFunction.moebius (p.2 j) : ℝ) *
        F j (logBase x (p.1 j)) * G j (logBase x (p.2 j)) /
        (if useTotient then ((Nat.lcm (p.1 j) (p.2 j)).totient : ℝ)
         else (Nat.lcm (p.1 j) (p.2 j) : ℝ))
    else 0

end GEHPrimeGaps.Sieve
