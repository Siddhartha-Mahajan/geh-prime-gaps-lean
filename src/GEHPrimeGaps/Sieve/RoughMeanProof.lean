/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.AlmostPrimeMain
public import GEHPrimeGaps.Sieve.Interfaces

/-!
# The mean of `λ_F λ_G` over integers with no small prime factor (Polymath8b (64))

Proves the proposition `RoughMean` of `Sieve/Interfaces.lean`, with `c(ε) = c2Eps F G ε`.
-/

@[expose] public section

open Filter Finset Topology
open scoped ContDiff

namespace GEHPrimeGaps

open Sieve

/-- **Polymath8b (64).** -/
theorem roughMean : RoughMean := by
  intro F G hF hG
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine ⟨fun ε => c2Eps F G ε, tendsto_c2Eps (hF.1.of_le h1) (hG.1.of_le h1),
    fun ε hε hε2 h => ?_⟩
  refine (almostPrime_dyadic_sum_asymptotic hF.1 hF.2.1 hG.1 hG.2.1 h hε hε2).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hsum : windowSum h x (roughWindow F G ε h x) =
      ∑ n ∈ (Finset.Icc ⌈x + (h : ℝ)⌉₊ ⌊2 * x + (h : ℝ)⌋₊).filter
          (fun n => x ^ ε < (Nat.minFac n : ℝ)),
        smoothWeight F x n * smoothWeight G x n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    have hlo' : x + (h : ℝ) ≤ (m : ℝ) := Nat.ceil_le.mp hlo
    have hhi' : (m : ℝ) ≤ 2 * x + (h : ℝ) :=
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
    simp only [roughWindow, hlo', hhi', true_and]
  rw [hsum, div_div_eq_mul_div]
  ring

end GEHPrimeGaps
