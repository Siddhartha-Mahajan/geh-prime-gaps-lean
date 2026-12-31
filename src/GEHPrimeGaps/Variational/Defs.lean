/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Variational definitions on the enlarged 3-simplex `(3/2) · 𝓡₃`

Defines the enlarged 3-simplex `simplex3 = {(x, y, z) ≥ 0 : x + y + z ≤ 3/2}`,
the `L²` norm functional `funcI`, the restricted marginal functional `funcJ` (at `ε = 1/4`,
integration domain `x + y ≤ 3/4`), and the vanishing-marginal condition `VanishingMarginalZ`
(Polymath8b, Theorem 3.14 eq. (35) & §7.4 eqs. (129)–(131)) for `S₃`-symmetric functions
`F : ℝ × ℝ × ℝ → ℝ`.
-/

@[expose] public section

open MeasureTheory

namespace GEHPrimeGaps.Variational

/-- The enlarged 3-simplex `𝓡 = (3/2) · 𝓡₃ = {(x, y, z) ∈ [0, ∞)³ : x + y + z ≤ 3/2}`. -/
def simplex3 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 3 / 2}

/-- Full `S₃` symmetry of a function `F : ℝ × ℝ × ℝ → ℝ`. -/
def IsSymmetric3 (F : ℝ × ℝ × ℝ → ℝ) : Prop :=
  (∀ x y z, F (y, x, z) = F (x, y, z)) ∧
  (∀ x y z, F (x, z, y) = F (x, y, z))

/-- The `z`-marginal integral `M_z(F)(x, y) = ∫_{z ∈ [0, 3/2 - x - y]} F(x, y, z) dz`. -/
noncomputable def marginalZ (F : ℝ × ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..(3 / 2 - x - y), F (x, y, z)

/-- The vanishing-marginal condition (Polymath8b, Theorem 3.14 eq. (35) & §7.4 eq. (129) at
`ε = 1/4`): for every `x, y > 0` with `5/4 < x + y < 3/2`, the `z`-marginal vanishes.
(For `S₃`-symmetric `F`, this implies vanishing of all three coordinate marginals.) -/
def VanishingMarginalZ (F : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → 5 / 4 < x + y → x + y < 3 / 2 → marginalZ F x y = 0

/-- The `I`-functional `I(F) = ∫_{𝓡} F(x, y, z)² dx dy dz`. -/
noncomputable def funcI (F : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in simplex3, (F p) ^ 2

/-- The `J`-functional for `k = 3`, `ε = 1/4` (Polymath8b, §7.4 eq. (131)):
`J(F) = 3 ∫_{x, y ≥ 0, x + y ≤ 3/4} (marginalZ F x y)² dx dy`.
For `S₃`-symmetric `F`, this equals `J_{1, 3/4}(F) + J_{2, 3/4}(F) + J_{3, 3/4}(F)`. -/
noncomputable def funcJ (F : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  3 * ∫ x in (0 : ℝ)..(3 / 4), ∫ y in (0 : ℝ)..(3 / 4 - x), (marginalZ F x y) ^ 2

/-- A verified variational witness for Polymath8b Theorem 3.15 (`k = 3`, `ε = 1/4`). -/
structure VariationalWitness where
  F : ℝ × ℝ × ℝ → ℝ
  support_subset : ∀ p, p ∉ simplex3 → F p = 0
  measurable : Measurable F
  bounded : ∃ C : ℝ, ∀ p, |F p| ≤ C
  symmetric : IsSymmetric3 F
  vanishing_marginal : VanishingMarginalZ F
  I_pos : 0 < funcI F
  ratio_gt_two : 2 * funcI F < funcJ F

end GEHPrimeGaps.Variational
