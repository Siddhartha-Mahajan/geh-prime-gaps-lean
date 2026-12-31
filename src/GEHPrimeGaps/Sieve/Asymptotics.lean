/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Arithmetic.ManyPrimes
public import GEHPrimeGaps.Sieve.Weights
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The two sieve asymptotics, as propositions

The statements of Polymath8b Theorem 3.5 (prime sums) and Theorem 3.6 (ii) (non-prime sums) for
`k = 3`, at a level `ϑ`, written as propositions about three distinct shifts `h₀, h₁, h₂` in
which `h₀` plays the special role (`i₀` in the paper):

* `PrimeAsymptotic ϑ`: the sum of `θ(n + h₀) λ_{F₁}λ_{G₁}(n + h₁) λ_{F₂}λ_{G₂}(n + h₂)` over
  `x ≤ n ≤ 2x`, `n ≡ b (W)`, is `(c + o(1)) B⁻² x / φ(W)` when
  `S(F₁) + S(G₁) + S(F₂) + S(G₂) < ϑ`.
* `NonPrimeAsymptotic ϑ`: the sum of the product of all three `λ_{Fᵢ}λ_{Gᵢ}(n + hᵢ)` is
  `(c + o(1)) B⁻³ x / W` under the same condition on the supports at `h₁, h₂`.

In the paper these follow from `EH[ϑ]` and `GEH[ϑ]`. Here they are named so that the deduction of
`DHL[3, 2]` from them (`Reduction/Assembly.lean`) and their proofs can be developed separately.
-/

@[expose] public section

open Filter Finset Topology MeasureTheory
open scoped ContDiff

namespace GEHPrimeGaps

open Sieve

/-- The sum of `g` over `x ≤ n ≤ 2x` with `n ≡ b(x) (mod W(x))`. -/
noncomputable def progSum (b : ℝ → ℕ) (x : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n => n % sieveParamW x = b x % sieveParamW x), g n

/-- A sieve test function: smooth, compactly supported, and vanishing on `[1, ∞)`. -/
def IsTestFn (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ t : ℝ, 1 ≤ t → F t = 0

/-- The main-term constant `∫₀¹ F'(t) G'(t) dt` of a pair of test functions. -/
noncomputable def pairConst (F G : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv F t * deriv G t

/-- The product `λ_F(n) λ_G(n)` of two smooth sieve weights. -/
noncomputable def pairWeight (F G : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  smoothWeight F x n * smoothWeight G x n

/-- The residue `b` is compatible with the shifts: each `b + hᵢ` is coprime to `W`. -/
def CompatibleResidue (b : ℝ → ℕ) (h₀ h₁ h₂ : ℕ) : Prop :=
  ∀ x : ℝ, Nat.Coprime (b x + h₀) (sieveParamW x) ∧ Nat.Coprime (b x + h₁) (sieveParamW x) ∧
    Nat.Coprime (b x + h₂) (sieveParamW x)

/-- **Polymath8b Theorem 3.5** for `k = 3` at level `ϑ` (asymptotic for prime sums), as a
proposition. The prime is `n + h₀`. -/
def PrimeAsymptotic (ϑ : ℝ) : Prop :=
  ∀ (h₀ h₁ h₂ : ℕ), h₀ ≠ h₁ → h₀ ≠ h₂ → h₁ ≠ h₂ → IsAdmissibleTuple {h₀, h₁, h₂} →
  ∀ b : ℝ → ℕ, CompatibleResidue b h₀ h₁ h₂ →
  ∀ (F₁ G₁ F₂ G₂ : ℝ → ℝ) (s₁ t₁ s₂ t₂ : ℝ),
    IsTestFn F₁ → IsTestFn G₁ → IsTestFn F₂ → IsTestFn G₂ →
    0 ≤ s₁ → 0 ≤ t₁ → 0 ≤ s₂ → 0 ≤ t₂ →
    (∀ t, s₁ < t → F₁ t = 0) → (∀ t, t₁ < t → G₁ t = 0) →
    (∀ t, s₂ < t → F₂ t = 0) → (∀ t, t₂ < t → G₂ t = 0) →
    s₁ + t₁ + s₂ + t₂ < ϑ →
    Tendsto (fun x : ℝ =>
      progSum b x (fun n => chebyshevTheta (n + h₀) *
          (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) /
        ((sieveParamB x) ^ (-(2 : ℤ)) * x / ((sieveParamW x).totient : ℝ)))
      atTop (𝓝 (pairConst F₁ G₁ * pairConst F₂ G₂))

/-- **Polymath8b Theorem 3.6 (ii)** for `k = 3` at level `ϑ` (asymptotic for non-prime sums), as
a proposition. No condition is put on the supports of `F₀`, `G₀` beyond `IsTestFn`. -/
def NonPrimeAsymptotic (ϑ : ℝ) : Prop :=
  ∀ (h₀ h₁ h₂ : ℕ), h₀ ≠ h₁ → h₀ ≠ h₂ → h₁ ≠ h₂ → IsAdmissibleTuple {h₀, h₁, h₂} →
  ∀ b : ℝ → ℕ, CompatibleResidue b h₀ h₁ h₂ →
  ∀ (F₀ G₀ F₁ G₁ F₂ G₂ : ℝ → ℝ) (s₁ t₁ s₂ t₂ : ℝ),
    IsTestFn F₀ → IsTestFn G₀ → IsTestFn F₁ → IsTestFn G₁ → IsTestFn F₂ → IsTestFn G₂ →
    0 ≤ s₁ → 0 ≤ t₁ → 0 ≤ s₂ → 0 ≤ t₂ →
    (∀ t, s₁ < t → F₁ t = 0) → (∀ t, t₁ < t → G₁ t = 0) →
    (∀ t, s₂ < t → F₂ t = 0) → (∀ t, t₂ < t → G₂ t = 0) →
    s₁ + t₁ + s₂ + t₂ < ϑ →
    Tendsto (fun x : ℝ =>
      progSum b x (fun n => pairWeight F₀ G₀ x (n + h₀) *
          (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) /
        ((sieveParamB x) ^ (-(3 : ℤ)) * x / (sieveParamW x : ℝ)))
      atTop (𝓝 (pairConst F₀ G₀ * (pairConst F₁ G₁ * pairConst F₂ G₂)))

end GEHPrimeGaps
