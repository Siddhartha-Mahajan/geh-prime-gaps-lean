/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Variational.Marginal
public import GEHPrimeGaps.Variational.IntegralsI
public import GEHPrimeGaps.Variational.IntegralsJ

/-!
# Polymath8b Theorem 3.15 variational certificate (`k = 3`, `ε = 1/4`)

Assembles the verified witness `polymath8bWitness : VariationalWitness` demonstrating an explicit
`S₃`-symmetric piecewise-cubic function on `(3/2) · 𝓡₃` with vanishing coordinate marginals on
`5/4 < x + y < 3/2` and ratio `J(F) / I(F) > 2`.
-/

@[expose] public section

namespace GEHPrimeGaps.Variational

/-- Verified variational witness for Polymath8b Theorem 3.15 (`k = 3`, `ε = 1/4`). -/
noncomputable def polymath8bWitness : VariationalWitness where
  F := F_witness
  support_subset := F_witness_support_subset
  measurable := F_witness_measurable
  bounded := F_witness_bounded
  symmetric := F_witness_symmetric
  vanishing_marginal := F_witness_vanishing_marginal
  I_pos := by rw [funcI_F_witness]; norm_num
  ratio_gt_two := by rw [funcI_F_witness, funcJ_F_witness]; norm_num

end GEHPrimeGaps.Variational
