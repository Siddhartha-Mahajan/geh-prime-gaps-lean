/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Asymptotics
public import GEHPrimeGaps.Sieve.Lemma41Defs

/-!
# Intermediate statements, as propositions

The proof of the two sieve asymptotics is split into independent pieces. Each piece is named here
as a proposition, so that the files proving them and the files using them do not depend on each
other.

* `HasLevel ϑ f`: the family `f x : ℕ → ℝ` has level of distribution `ϑ`.
* `ThetaLevel ϑ`: `EH[ϑ]` for the weight `θ` on the windows `[x + h, 2x + h]`.
* `RoughLevel ϑ`: Polymath8b (63), the level of distribution of `λ_F λ_G` on integers with no
  prime factor up to `x ^ ε`.
* `SieveSumAsymptotic`: Lemma 4.1 in the form with `φ([d, d'])`, `k = 2`, `N = 1`.
* `ChebyshevWindow`: `∑_{x + h ≤ p ≤ 2x + h} log p ∼ x`.
* `RoughMean`: Polymath8b (64), with its constant tending to `∫₀¹ F' G'`.
* `AlmostPrimality`: the consequence of Polymath8b (49) used in §4.5.
-/

@[expose] public section

open Filter Finset Topology MeasureTheory
open scoped ContDiff

namespace GEHPrimeGaps

open Sieve

/-- The family `f x : ℕ → ℝ` has level of distribution `ϑ`: for every `A ≥ 1`,
`∑_{q ≤ x^ϑ} sup_{(a, q) = 1} |Δ(f x; a (q))| ≪ x (log x)^{-A}`. -/
def HasLevel (ϑ : ℝ) (f : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop,
    ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ ϑ⌋₊,
      (⨆ a : (ZMod q)ˣ, |discrepancy (f x) q a.val.val|) ≤ C * x * (Real.log x) ^ (-A)

/-- The weight `θ(m)` on the window `x + h ≤ m ≤ 2x + h`. -/
noncomputable def thetaWindow (h : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  if x + (h : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x + (h : ℝ) then chebyshevTheta m else 0

/-- `EH[ϑ]` for the prime weight `θ`, on every shifted dyadic window. -/
def ThetaLevel (ϑ : ℝ) : Prop :=
  ∀ h : ℕ, HasLevel ϑ (thetaWindow h)

/-- The weight `λ_F(m) λ_G(m)` on the window `x + h ≤ m ≤ 2x + h`, restricted to `m` with no
prime factor up to `x ^ ε`. -/
noncomputable def roughWindow (F G : ℝ → ℝ) (ε : ℝ) (h : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  if x + (h : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x + (h : ℝ) ∧ x ^ ε < (Nat.minFac m : ℝ) then
    smoothWeight F x m * smoothWeight G x m
  else 0

/-- **Polymath8b (63).** The restriction of `λ_F λ_G` to integers with no small prime factor has
level of distribution `ϑ`. -/
def RoughLevel (ϑ : ℝ) : Prop :=
  ∀ F G : ℝ → ℝ, IsTestFn F → IsTestFn G → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ h : ℕ,
    HasLevel ϑ (roughWindow F G ε h)

/-- **Polymath8b Lemma 4.1** in the form with `φ([d, d'])`, for `k = 2` and `N = 1`. -/
def SieveSumAsymptotic : Prop :=
  ∀ F G : Fin 2 → ℝ → ℝ,
    (∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧
      ContDiff ℝ ∞ (G j) ∧ HasCompactSupport (G j)) →
    Tendsto (fun x : ℝ => lemma41Sum true F G 1 x / (sieveParamB x) ^ (-(2 : ℤ))) atTop
      (𝓝 (∏ j : Fin 2, ∫ t in Set.Ioi (0 : ℝ), deriv (F j) t * deriv (G j) t))

/-- The sum of a weight over the window `x + h ≤ m ≤ 2x + h`. -/
noncomputable def windowSum (h : ℕ) (x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc ⌈x + (h : ℝ)⌉₊ ⌊2 * x + (h : ℝ)⌋₊, f m

/-- The prime number theorem on shifted dyadic windows: `∑_{x + h ≤ p ≤ 2x + h} log p ∼ x`. -/
def ChebyshevWindow : Prop :=
  ∀ h : ℕ, Tendsto (fun x : ℝ => windowSum h x chebyshevTheta / x) atTop (𝓝 1)

/-- **Polymath8b (64).** The mean of `λ_F λ_G` over integers with no prime factor up to `x ^ ε` is
`(c(ε) + o(1)) x / log x`, with `c(ε) → ∫₀¹ F' G'` as `ε → 0⁺`. -/
def RoughMean : Prop :=
  ∀ F G : ℝ → ℝ, IsTestFn F → IsTestFn G →
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 (pairConst F G)) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ h : ℕ,
        Tendsto (fun x : ℝ => windowSum h x (roughWindow F G ε h x) / (x / Real.log x)) atTop
          (𝓝 (c ε))

/-- **Polymath8b Proposition 4.2, (49)**, in the form used in §4.5: the part of the non-prime sum
where `n + h₀` has a prime factor up to `x ^ ε` is `O(ε B⁻³ x / W)`, uniformly in small `ε`. -/
def AlmostPrimality : Prop :=
  ∀ (h₀ h₁ h₂ : ℕ), h₀ ≠ h₁ → h₀ ≠ h₂ → h₁ ≠ h₂ → IsAdmissibleTuple {h₀, h₁, h₂} →
  ∀ b : ℝ → ℕ, CompatibleResidue b h₀ h₁ h₂ →
  ∀ F₀ G₀ F₁ G₁ F₂ G₂ : ℝ → ℝ,
    IsTestFn F₀ → IsTestFn G₀ → IsTestFn F₁ → IsTestFn G₁ → IsTestFn F₂ → IsTestFn G₂ →
    ∃ C : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ᶠ x in atTop,
      progSum b x (fun n =>
          if (Nat.minFac (n + h₀) : ℝ) ≤ x ^ ε then
            |pairWeight F₀ G₀ x (n + h₀) *
              (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))|
          else 0) ≤
        C * ε * ((sieveParamB x) ^ (-(3 : ℤ)) * x / (sieveParamW x : ℝ))

end GEHPrimeGaps
