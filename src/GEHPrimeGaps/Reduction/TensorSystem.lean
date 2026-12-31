/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Smooth tensor-product sieve systems (Polymath8b Theorem 3.14): definitions

The data a sieve needs from the variational problem: finitely many smooth compactly supported
one-variable functions `f j i` (the sieve is `ν(n) = (∑ j, c j * ∏ i, λ_{f j i}(n + h i))²`), an
auxiliary two-variable tensor system `g a l`, the support conditions (93) and (94) of Polymath8b,
and the inequality `α < β₀ + β₁ + β₂` between the resulting main-term constants.

`Reduction/TensorApprox.lean` constructs such a system from a variational witness.
`Reduction/Assembly.lean` deduces `DHL[3, 2]` from one.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GEHPrimeGaps.Reduction

/-! ### Public interface: `SmoothTensorSystem` -/

/-- Explicit pair of coordinates complementary to `i : Fin 3`. -/
def coordPair : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- The `α`-functional (sieve normalization constant, Polymath8b eq. (86)/(93)):
`α = ∫_{[0,1]³} (∑_j c_j ∏_i f'_{j,i}(t_i))² dt`. -/
noncomputable def alphaVal {J : ℕ} (c : Fin J → ℝ) (f : Fin J → Fin 3 → ℝ → ℝ) : ℝ :=
  ∑ j : Fin J, ∑ j' : Fin J,
    c j * c j' * ∏ i : Fin 3, ∫ t in (0 : ℝ)..1, deriv (f j i) t * deriv (f j' i) t

/-- The `β_i`-functional (lower bound on the prime-weighted sieve sum using the auxiliary
2D tensor approximation `(d, g)` via the exact pointwise inequality `x² ≥ x₁ (2 x - x₁)`). -/
noncomputable def betaVal {J K : ℕ} (c : Fin J → ℝ) (f : Fin J → Fin 3 → ℝ → ℝ)
    (d : Fin K → ℝ) (g : Fin K → Fin 2 → ℝ → ℝ) (i : Fin 3) : ℝ :=
  let (l₁, l₂) := coordPair i
  (2 * ∑ j : Fin J, ∑ a : Fin K,
      c j * d a * f j i 0 *
        (∫ t in (0 : ℝ)..1, deriv (f j l₁) t * deriv (g a 0) t) *
        (∫ t in (0 : ℝ)..1, deriv (f j l₂) t * deriv (g a 1) t)) -
  (∑ a : Fin K, ∑ a' : Fin K,
      d a * d a' *
        (∫ t in (0 : ℝ)..1, deriv (g a 0) t * deriv (g a' 0) t) *
        (∫ t in (0 : ℝ)..1, deriv (g a 1) t * deriv (g a' 1) t))

/-- A finite smooth tensor-product sieve system at level `ϑ ∈ (0, 1)` for `k = 3`, `m = 1`,
`ε = 1/4` (Polymath8b Theorem 3.14). -/
structure SmoothTensorSystem (ϑ : ℝ) where
  J : ℕ
  c : Fin J → ℝ
  f : Fin J → Fin 3 → ℝ → ℝ
  S : Fin J → Fin 3 → ℝ
  K : ℕ
  d : Fin K → ℝ
  g : Fin K → Fin 2 → ℝ → ℝ
  Sg : Fin K → Fin 2 → ℝ
  f_smooth : ∀ j i, ContDiff ℝ ∞ (f j i)
  f_compact : ∀ j i, HasCompactSupport (f j i)
  S_nonneg : ∀ j i, 0 ≤ S j i
  f_support_le : ∀ j i t, S j i < t → f j i t = 0
  /-- Polymath8b eq. (93): `S(f_{j,0}) + S(f_{j,1}) + S(f_{j,2}) < (3/2) · (ϑ/2)`. -/
  eq93 : ∀ j, S j 0 + S j 1 + S j 2 < (3 / 2) * (ϑ / 2)
  /-- Polymath8b eq. (94): `f_{j,i}(0) ≠ 0 → ∑_{l ≠ i} S(f_{j,l}) < (5/4) · (ϑ/2)`. -/
  eq94 : ∀ j i, f j i 0 ≠ 0 → ∑ l ∈ Finset.univ.erase i, S j l < (5 / 4) * (ϑ / 2)
  g_smooth : ∀ a l, ContDiff ℝ ∞ (g a l)
  g_compact : ∀ a l, HasCompactSupport (g a l)
  Sg_nonneg : ∀ a l, 0 ≤ Sg a l
  g_support_le : ∀ a l t, Sg a l < t → g a l t = 0
  /-- Auxiliary support bound: `S(g_{a,0}) + S(g_{a,1}) < (3/4) · (ϑ/2)`. -/
  g_support_sum : ∀ a, Sg a 0 + Sg a 1 < (3 / 4) * (ϑ / 2)
  alpha_pos : 0 < alphaVal c f
  ratio_lt : alphaVal c f < ∑ i : Fin 3, betaVal c f d g i

end GEHPrimeGaps.Reduction
