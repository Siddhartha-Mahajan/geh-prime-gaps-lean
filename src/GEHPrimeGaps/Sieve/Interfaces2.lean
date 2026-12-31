/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces

/-!
# Intermediate statements for the use of `GEH`, as propositions

* `HasLevelUniform ϑ f`: level of distribution `ϑ` for `f x` cut to any window
  `[X₁, X₂] ⊆ [x, 3x]`, uniformly in the window. The uniformity is what partial summation needs.
* `ThetaLevelU ϑ`: `EH[ϑ]` for the prime weight `θ`, in this uniform form.
* `SiegelWalfiszTheta`: the Siegel–Walfisz theorem for `θ` in residue classes, for all moduli.
  It is unconditional (it follows from the Bombieri–Vinogradov theorem for a single modulus, or
  from the classical Siegel–Walfisz theorem, with the trivial bound for large moduli).
* `GEHCutoff ϑ`: Claim 2.6 with the convolution cut to a window. Claim 2.6 has two sequences with
  dyadic supports and no restriction on `n`; here `α` lives on `[x^ε, x^(1-ε)]`, `β ≥ 0` obeys the
  Siegel–Walfisz type bound on every interval, and `n` is cut to a window.
-/

@[expose] public section

open Filter Finset Topology

namespace GEHPrimeGaps

/-- Level of distribution `ϑ` for `f x` cut to any window `[X₁, X₂] ⊆ [x, 3x]`, with a constant
that does not depend on the window. -/
def HasLevelUniform (ϑ : ℝ) (f : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ X₁ X₂ : ℝ, x ≤ X₁ → X₂ ≤ 3 * x →
    ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ ϑ⌋₊,
      (⨆ a : (ZMod q)ˣ,
        |discrepancy (fun n => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then f x n else 0) q a.val.val|) ≤
      C * x * (Real.log x) ^ (-A)

/-- `EH[ϑ]` for the prime weight `θ`, uniformly over windows. -/
def ThetaLevelU (ϑ : ℝ) : Prop :=
  HasLevelUniform ϑ (fun _ n => chebyshevTheta n)

/-- The Siegel–Walfisz theorem for `θ(y; q, a)`, stated for all moduli `q ≥ 1`:
`|θ(y; q, a) - θ(y) / φ(q)| ≤ C y (log y)^{-A}` for `gcd(a, q) = 1`. -/
def SiegelWalfiszTheta : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y → ∀ q : ℕ, 1 ≤ q → ∀ a : ℕ,
    Nat.Coprime a q →
    |(∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q), chebyshevTheta n) -
        (1 / (q.totient : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, chebyshevTheta n| ≤
      C * y * (Real.log y) ^ (-A)

/-- **Claim 2.6 with a window.** Let `α x` be supported on `[x^ε, x^(1-ε)]`, let `β x ≥ 0`, both
bounded by a power of `log x`, and let `β x` obey the Siegel–Walfisz type bound (7) on every
interval `[M₁, M₂]` with `M₁ ≥ x^(ε/2)`. Then `α x * β x` has level of distribution `ϑ`,
uniformly over windows. -/
def GEHCutoff (ϑ : ℝ) : Prop :=
  ∀ (α β : ℝ → ℕ → ℝ) (ε : ℝ), 0 < ε →
    (∃ C L : ℝ, ∀ᶠ x in atTop, ∀ n : ℕ, |α x n| ≤ C * (Real.log x) ^ L) →
    (∃ C L : ℝ, ∀ᶠ x in atTop, ∀ m : ℕ, 0 ≤ β x m ∧ β x m ≤ C * (Real.log x) ^ L) →
    (∀ᶠ x in atTop, ∀ n : ℕ, α x n ≠ 0 → x ^ ε ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ^ (1 - ε)) →
    (∀ A' : ℝ, 1 ≤ A' → ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ᶠ x in atTop, ∀ M₁ M₂ : ℝ, x ^ (ε / 2) ≤ M₁ → M₁ ≤ M₂ →
        ∀ q ≥ 1, ∀ r ≥ 1, ∀ a : ℕ, Nat.Coprime a q →
          |discrepancy (fun m => if M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ M₂ ∧ Nat.Coprime m r then β x m
              else 0) q a| ≤
            C * (((q * r).divisors.card : ℝ) ^ K) * M₂ * (Real.log x) ^ (-A')) →
    HasLevelUniform ϑ (fun x n => dirichletConv (α x) (β x) n)

/-- The uniform form of `EH[ϑ]` gives it on each shifted dyadic window. -/
theorem thetaLevel_of_thetaLevelU {ϑ : ℝ} (h : ThetaLevelU ϑ) : ThetaLevel ϑ := by
  intro h₀ A hA
  obtain ⟨C, hC, hev⟩ := h A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (h₀ : ℝ), eventually_ge_atTop (0 : ℝ)] with x hx hxh hx0
  have key := hx (x + (h₀ : ℝ)) (2 * x + (h₀ : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) h₀])
    (by linarith)
  exact key

end GEHPrimeGaps
