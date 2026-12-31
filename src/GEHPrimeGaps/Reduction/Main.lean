/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Reduction.Assembly
public import GEHPrimeGaps.Variational.Certificate

/-!
# The main theorems, from the analytic inputs

`AnalyticInputs` packages the three analytic statements that the reduction from `GEH` to
`H₁ ≤ 6` uses (all three are discharged in `Reduction/Final.lean`):

* `tensor`: a smooth tensor system at every level `ϑ` allowed by the variational witness
  (Polymath8b §5.4; the statement of `exists_smoothTensorSystem` for `polymath8bWitness`);
* `nonPrime`: Polymath8b Theorem 3.6 (ii) for `k = 3` under `GEH`;
* `prime`: Polymath8b Theorem 3.5 for `k = 3` under `GEH` (through `EH`, Proposition 2.7).

This module combines `AnalyticInputs` with the variational witness (Theorem 3.15), the passage
from the two asymptotics to `DHL[3, 2]` (Theorem 3.14 with Lemma 3.4), and the passage from
`DHL[3, 2]` to gaps of size at most `6`.

## Main results

* `GEHPrimeGaps.DHL_three_two_of_inputs`: `DHL[3, 2]` under `GEH`, from the inputs.
* `GEHPrimeGaps.two_primes_in_admissible_three_tuple_of_inputs`,
  `GEHPrimeGaps.prime_gap_le_6_of_inputs`, `GEHPrimeGaps.nth_prime_gap_le_6_of_inputs`:
  the three statements of `Challenge.lean`, from the inputs.
-/

@[expose] public section

namespace GEHPrimeGaps

open Reduction Variational

/-- The analytic statements the main theorems are reduced to. -/
structure AnalyticInputs : Prop where
  /-- A smooth tensor system exists at every admissible level (Polymath8b §5.4). -/
  tensor : ∀ ϑ : ℝ, 0 < ϑ → ϑ < 1 →
    2 * funcI polymath8bWitness.F < ϑ * funcJ polymath8bWitness.F →
    Nonempty (SmoothTensorSystem ϑ)
  /-- Polymath8b Theorem 3.6 (ii) for `k = 3`. -/
  nonPrime : GeneralizedElliottHalberstam → ∀ ϑ : ℝ, 0 < ϑ → ϑ < 1 → NonPrimeAsymptotic ϑ
  /-- Polymath8b Theorem 3.5 for `k = 3`. -/
  prime : GeneralizedElliottHalberstam → ∀ ϑ : ℝ, 0 < ϑ → ϑ < 1 → PrimeAsymptotic ϑ

/-- `DHL[3, 2]` under the generalized Elliott–Halberstam conjecture, from the analytic inputs. -/
theorem DHL_three_two_of_inputs (inp : AnalyticInputs) (hGEH : GeneralizedElliottHalberstam) :
    DHL 3 2 := by
  have hI : 0 < funcI polymath8bWitness.F := polymath8bWitness.I_pos
  have hr : 2 * funcI polymath8bWitness.F < funcJ polymath8bWitness.F :=
    polymath8bWitness.ratio_gt_two
  set I : ℝ := funcI polymath8bWitness.F with hIdef
  set J : ℝ := funcJ polymath8bWitness.F with hJdef
  have hJ : 0 < J := by linarith
  have hq1 : 2 * I / J < 1 := by rw [div_lt_one hJ]; exact hr
  have hq0 : 0 < 2 * I / J := by positivity
  have hmul : (1 + 2 * I / J) / 2 * J = (J + 2 * I) / 2 := by field_simp
  have hϑ0 : 0 < (1 + 2 * I / J) / 2 := by linarith
  have hϑ1 : (1 + 2 * I / J) / 2 < 1 := by linarith
  obtain ⟨sys⟩ := inp.tensor ((1 + 2 * I / J) / 2) hϑ0 hϑ1 (by rw [hmul]; linarith)
  exact DHL_three_two_of_system hϑ0 hϑ1 sys (inp.nonPrime hGEH _ hϑ0 hϑ1)
    (inp.prime hGEH _ hϑ0 hϑ1)

/-- Polymath8b Theorem 3.2 (xii), from the analytic inputs. -/
theorem two_primes_in_admissible_three_tuple_of_inputs (inp : AnalyticInputs)
    (hGEH : GeneralizedElliottHalberstam) (H : Finset ℕ) (hcard : 3 ≤ H.card)
    (hadm : IsAdmissibleTuple H) :
    ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (H.filter fun h ↦ (n + h).Prime).card :=
  two_primes_in_admissible_three_tuple_of_DHL (DHL_three_two_of_inputs inp hGEH) H hcard hadm

/-- Polymath8b Theorem 1.4 (xii), from the analytic inputs. -/
theorem prime_gap_le_6_of_inputs (inp : AnalyticInputs) (hGEH : GeneralizedElliottHalberstam) :
    ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ ∃ q, p < q ∧ q ≤ p + 6 ∧ q.Prime :=
  prime_gap_le_6_of_DHL (DHL_three_two_of_inputs inp hGEH)

/-- Polymath8b Theorem 1.4 (xii) for the `n`-th prime, from the analytic inputs. -/
theorem nth_prime_gap_le_6_of_inputs (inp : AnalyticInputs)
    (hGEH : GeneralizedElliottHalberstam) :
    ∀ N : ℕ, ∃ n ≥ N, Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime n + 6 :=
  nth_prime_gap_le_6_of_DHL (DHL_three_two_of_inputs inp hGEH)

end GEHPrimeGaps
