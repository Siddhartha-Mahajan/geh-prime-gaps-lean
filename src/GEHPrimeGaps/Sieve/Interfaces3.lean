/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces2
public import Mathlib.NumberTheory.PrimeCounting

/-!
# The Bombieri–Vinogradov theorem, as a proposition

`BombieriVinogradovStatement` is the level-of-distribution form of the Bombieri–Vinogradov
theorem, written exactly as the statement `BombieriVinogradov` proved in the Lean development
`kimihiro64/bombieri-vinogradov` (and as the hypothesis of `AxiomMath/PrimeGapsLib`), with the
prime-counting functions written out. It is a theorem; it is carried here as a hypothesis so that
this project does not have to depend on that development until the end.
-/

@[expose] public section

open Finset

namespace GEHPrimeGaps

/-- `π(x; q, a)`: the number of primes `p ≤ x` with `p ≡ a (mod q)`. -/
noncomputable def primeCountingMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ (p : ℝ) ≤ x}.ncard

/-- The Bombieri–Vinogradov theorem: for `θ < 1/2` and `A ≥ 1` there is `c > 0` with
`∑_{q ≤ x^θ} max_{(a,q)=1} |π(x; q, a) - π(x)/φ(q)| ≤ c x / (log x)^A` for all real `x ≥ 3`. -/
def BombieriVinogradovStatement : Prop :=
  ∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ θ⌋₊,
      ⨆ a : (ZMod q)ˣ,
        |((primeCountingMod x q a : ℝ) - (⌊x⌋₊.primeCounting : ℝ) / q.totient : ℝ)| ≤
          c * x / x.log ^ A

end GEHPrimeGaps
