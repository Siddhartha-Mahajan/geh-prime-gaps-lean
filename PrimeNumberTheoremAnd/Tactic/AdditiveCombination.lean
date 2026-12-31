/-
Copyright (c) 2022 Abby J. Goldberg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abby J. Goldberg, Mario Carneiro, Heather Macbeth
-/
module

public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# additive_combination Tactic

`additive_combination e` proves an equality in an additive group by subtracting a combination `e`
of equalities from the goal and closing the difference with `abel`.

The original implementation was built on `Mathlib.Tactic.LinearCombinationPrime`, which has been
removed from Mathlib. It is replaced here by a macro for Mathlib's `linear_combination`.
-/

public section

/-- `additive_combination e` is `linear_combination e` with `abel` as the normalization tactic. -/
macro "additive_combination " e:term : tactic =>
  `(tactic| linear_combination (norm := ((try simp only [smul_add, smul_sub]); abel)) $e:term)
