/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces2
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# The Siegel–Walfisz theorem for characters, as a proposition

`CharacterSiegelWalfisz` is the statement of the theorem `BombieriVinogradov.SiegelWalfisz.siegel_walfisz`
of the vendored `BombieriVinogradov` library, with its definition of `ψ(x, χ)` written out: one
absolute rate `a`, and for each `A` a constant covering every non-principal character of modulus
`N ≤ (log x)^A`.
-/

@[expose] public section

namespace GEHPrimeGaps

/-- The Siegel–Walfisz theorem in character form:
`|∑_{n ≤ x} Λ(n) χ(n)| ≤ C x exp(-a √(log x))` for non-principal `χ` modulo `N ≤ (log x)^A`. -/
def CharacterSiegelWalfisz : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ {x : ℕ}, 2 ≤ x →
      (N : ℝ) ≤ (Real.log x) ^ A →
        ‖∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N)‖ ≤
          C * ((x : ℝ) * Real.exp (-(a * Real.sqrt (Real.log x))))

end GEHPrimeGaps
