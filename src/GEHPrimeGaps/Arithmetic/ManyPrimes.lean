/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Arithmetic.Admissible
public import GEHPrimeGaps.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Extracting prime tuples from sieve asymptotics (Polymath8b Lemma 3.4) and `DHL[3, 2]` endgames

Defines the prime-indicator Chebyshev weight `chebyshevTheta n = if n.Prime then log n else 0`,
proves Polymath8b Lemma 3.4 (`lemma_3_4`), and derives the three combinatorial bridges from
`GEHPrimeGaps.DHL 3 2`:
* `two_primes_in_admissible_three_tuple_of_DHL`
* `prime_gap_le_6_of_DHL`
* `nth_prime_gap_le_6_of_DHL`
-/

@[expose] public section

open Filter Finset

namespace GEHPrimeGaps

/-- The prime-indicator Chebyshev weight `θ(n) = log n` if `n` is prime, and `0` otherwise. -/
noncomputable def chebyshevTheta (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

lemma chebyshevTheta_nonneg (n : ℕ) : 0 ≤ chebyshevTheta n := by
  unfold chebyshevTheta
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · rfl

lemma chebyshevTheta_le_log {n : ℕ} {y : ℝ} (hy : 1 ≤ y) (hny : (n : ℝ) ≤ y) :
    chebyshevTheta n ≤ Real.log y := by
  unfold chebyshevTheta
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) hny
  · exact Real.log_nonneg hy

/-- **Polymath8b Lemma 3.4**: given non-negative sieve weights `ν x` on
`n ∈ [⌈x⌉₊, ⌊2x⌋₊]` with `n ≡ b(x) (mod W(x))` satisfying an upper bound on `S₁`
with constant `α` and lower bounds on `S₂(h)` with constants `β h` such that
`m * α < ∑ h ∈ H, β h`, there are arbitrarily large `n` for which at least `m + 1`
of the shifts `n + h` (`h ∈ H`) are prime. -/
theorem lemma_3_4
    (H : Finset ℕ) (hk : 2 ≤ H.card) (m : ℕ) (hm : 1 ≤ m)
    (b : ℝ → ℕ) (ν : ℝ → ℕ → ℝ) (hν : ∀ᶠ x in atTop, ∀ n : ℕ, 0 ≤ ν x n)
    (α : ℝ) (hα : 0 < α) (β : ℕ → ℝ)
    (hgap : (m : ℝ) * α < ∑ h ∈ H, β h)
    (hS1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      ∑ n ∈ (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n => n % sieveParamW x = b x % sieveParamW x),
        ν x n ≤
          (α + ε) * (sieveParamB x) ^ (-(H.card : ℤ)) * x / (sieveParamW x : ℝ))
    (hS2 : ∀ h ∈ H, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      (β h - ε) * (sieveParamB x) ^ (1 - (H.card : ℤ)) * x / ((sieveParamW x).totient : ℝ) ≤
        ∑ n ∈ (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n => n % sieveParamW x = b x % sieveParamW x),
          ν x n * chebyshevTheta (n + h)) :
    ∀ N : ℕ, ∃ n ≥ N, m + 1 ≤ (H.filter fun h => (n + h).Prime).card := by
  intro N
  set k : ℕ := H.card
  set δ : ℝ := (∑ h ∈ H, β h) - (m : ℝ) * α
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hk)
  set η : ℝ := min 1 (δ / (3 * (m : ℝ) * α))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hmαη : (m : ℝ) * α * η ≤ δ / 3 := by
    calc (m : ℝ) * α * η
        ≤ (m : ℝ) * α * (δ / (3 * (m : ℝ) * α)) := by
          gcongr
          exact min_le_right _ _
      _ = δ / 3 := by
          have hne : (m : ℝ) * α ≠ 0 := by positivity
          field_simp [hne]
  set ε : ℝ := δ / (3 * ((k : ℝ) + 2 * (m : ℝ)))
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hmargin : δ / 3 ≤ (∑ h ∈ H, (β h - ε)) - (m : ℝ) * (α + ε) * (1 + η) := by
    have hsum_eq : ∑ h ∈ H, (β h - ε) = (∑ h ∈ H, β h) - (k : ℝ) * ε := by
      simp [sum_sub_distrib, k]
    have hε_sum : ((k : ℝ) + 2 * (m : ℝ)) * ε = δ / 3 := by
      unfold ε
      have hne : (k : ℝ) + 2 * (m : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hsum_eq]
    have hmε : (m : ℝ) * ε * (1 + η) ≤ 2 * (m : ℝ) * ε := by
      have hmε_nn : 0 ≤ (m : ℝ) * ε := by positivity
      nlinarith
    have hexpand : (m : ℝ) * (α + ε) * (1 + η) =
        (m : ℝ) * α + (m : ℝ) * α * η + (m : ℝ) * ε * (1 + η) := by ring
    rw [hexpand]
    linarith [hε_sum, hmαη, hmε]
  have hS2_all : ∀ᶠ x in atTop, ∀ h ∈ H,
      (β h - ε) * (sieveParamB x) ^ (1 - (k : ℤ)) * x / ((sieveParamW x).totient : ℝ) ≤
        ∑ n ∈ (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n => n % sieveParamW x = b x % sieveParamW x),
          ν x n * chebyshevTheta (n + h) := by
    rw [Filter.eventually_all_finset]
    intro h hh
    exact hS2 h hh ε hε_pos
  have hx_log : ∀ᶠ x in atTop, Real.log (3 * x) ≤ (1 + η) * Real.log x := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.log 3 / η)),
                    eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    have hlogx : Real.log 3 / η ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    have hmul : Real.log 3 ≤ η * Real.log x := by
      have := (div_le_iff₀ hη_pos).mp hlogx
      linarith
    rw [Real.log_mul (by norm_num) (ne_of_gt hxpos)]
    linarith
  have hx_h : ∀ᶠ x in atTop, ∀ h ∈ H, (h : ℝ) ≤ x := by
    rw [Filter.eventually_all_finset]
    intro h _
    exact eventually_ge_atTop (h : ℝ)
  have hev := hν.and ((hS1 ε hε_pos).and (hS2_all.and (hx_log.and (hx_h.and
    ((eventually_ge_atTop (N : ℝ)).and (eventually_gt_atTop (1 : ℝ)))))))
  rcases hev.exists with ⟨x, hνx, hS1x, hS2x, hlogx, hhx, hxN, hx1⟩
  set W : ℕ := sieveParamW x
  set φ : ℕ := W.totient
  set B : ℝ := sieveParamB x
  set S : Finset ℕ := (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n => n % W = b x % W)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (sieveParamW_pos x)
  have hφ_pos : (0 : ℝ) < (φ : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (sieveParamW_pos x))
  have hB_pos : 0 < B := sieveParamB_pos_of_one_lt hx1
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hlog3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith)
  set L : ℝ := B ^ (-(k : ℤ)) * x / (W : ℝ) * Real.log x
  have hL_pos : 0 < L := by
    have hpow : 0 < B ^ (-(k : ℤ)) := zpow_pos hB_pos _
    exact mul_pos (div_pos (mul_pos hpow hx_pos) hW_pos) hlogx_pos
  have hnorm : B ^ (1 - (k : ℤ)) * x / (φ : ℝ) = L := by
    have hz : B ^ (1 - (k : ℤ)) = B * B ^ (-(k : ℤ)) := by
      have hsub : (1 : ℤ) - (k : ℤ) = 1 + (-(k : ℤ)) := by ring
      rw [hsub, zpow_add₀ (ne_of_gt hB_pos), zpow_one]
    have hBx : B * x / (φ : ℝ) = x / (W : ℝ) * Real.log x := by
      change ((φ : ℝ) / (W : ℝ) * Real.log x) * x / (φ : ℝ) = x / (W : ℝ) * Real.log x
      field_simp [ne_of_gt hW_pos, ne_of_gt hφ_pos]
    calc B ^ (1 - (k : ℤ)) * x / (φ : ℝ)
        = B ^ (-(k : ℤ)) * (B * x / (φ : ℝ)) := by rw [hz]; ring
      _ = B ^ (-(k : ℤ)) * (x / (W : ℝ) * Real.log x) := by rw [hBx]
      _ = L := by unfold L; ring
  have hS1_nonneg : 0 ≤ ∑ n ∈ S, ν x n := sum_nonneg fun n _ => hνx n
  have hsum_pos : 0 < ∑ n ∈ S, ν x n *
      ((∑ h ∈ H, chebyshevTheta (n + h)) - (m : ℝ) * Real.log (3 * x)) := by
    have hrw : ∑ n ∈ S, ν x n *
          ((∑ h ∈ H, chebyshevTheta (n + h)) - (m : ℝ) * Real.log (3 * x)) =
        (∑ h ∈ H, ∑ n ∈ S, ν x n * chebyshevTheta (n + h)) -
          (m : ℝ) * Real.log (3 * x) * ∑ n ∈ S, ν x n := by
      simp_rw [mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun n _ => by ring
    rw [hrw]
    have hlb : (∑ h ∈ H, (β h - ε)) * L ≤
        ∑ h ∈ H, ∑ n ∈ S, ν x n * chebyshevTheta (n + h) := by
      rw [sum_mul]
      refine sum_le_sum fun h hh => ?_
      have := hS2x h hh
      rwa [mul_assoc, mul_div_assoc, hnorm] at this
    have hub : (m : ℝ) * Real.log (3 * x) * ∑ n ∈ S, ν x n ≤
        (m : ℝ) * (α + ε) * (1 + η) * L := by
      calc (m : ℝ) * Real.log (3 * x) * ∑ n ∈ S, ν x n
          ≤ (m : ℝ) * ((1 + η) * Real.log x) * ∑ n ∈ S, ν x n := by
            gcongr
        _ ≤ (m : ℝ) * ((1 + η) * Real.log x) *
              ((α + ε) * B ^ (-(k : ℤ)) * x / (W : ℝ)) := by
            have hcoeff : 0 ≤ (m : ℝ) * ((1 + η) * Real.log x) := by positivity
            exact mul_le_mul_of_nonneg_left hS1x hcoeff
        _ = (m : ℝ) * (α + ε) * (1 + η) * L := by
            unfold L
            ring
    have hdiff : ((∑ h ∈ H, (β h - ε)) - (m : ℝ) * (α + ε) * (1 + η)) * L ≤
        (∑ h ∈ H, ∑ n ∈ S, ν x n * chebyshevTheta (n + h)) -
          (m : ℝ) * Real.log (3 * x) * ∑ n ∈ S, ν x n := by
      linarith
    have hpos : 0 < ((∑ h ∈ H, (β h - ε)) - (m : ℝ) * (α + ε) * (1 + η)) * L :=
      mul_pos (lt_of_lt_of_le (by linarith) hmargin) hL_pos
    exact lt_of_lt_of_le hpos hdiff
  have hex : ∃ n ∈ S, 0 < ν x n *
      ((∑ h ∈ H, chebyshevTheta (n + h)) - (m : ℝ) * Real.log (3 * x)) := by
    by_contra hall
    push Not at hall
    have hle : ∑ n ∈ S, ν x n *
        ((∑ h ∈ H, chebyshevTheta (n + h)) - (m : ℝ) * Real.log (3 * x)) ≤ 0 :=
      sum_nonpos fun n hn => hall n hn
    linarith
  rcases hex with ⟨n, hnS, hnpos⟩
  have hgt : (m : ℝ) * Real.log (3 * x) < ∑ h ∈ H, chebyshevTheta (n + h) := by
    by_contra hle
    push Not at hle
    have : ν x n * ((∑ h ∈ H, chebyshevTheta (n + h)) - (m : ℝ) * Real.log (3 * x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hνx n) (sub_nonpos.mpr hle)
    linarith
  have hn_mem : n ∈ Icc ⌈x⌉₊ ⌊2 * x⌋₊ := (mem_filter.mp hnS).1
  have hn_ge : N ≤ n :=
    (show N ≤ ⌈x⌉₊ by exact_mod_cast hxN.trans (Nat.le_ceil x)).trans (mem_Icc.mp hn_mem).1
  have hn_le : (n : ℝ) ≤ 2 * x := by
    have h1 : (n : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.mp hn_mem).2
    exact h1.trans (Nat.floor_le (by linarith))
  have hupper : ∑ h ∈ H, chebyshevTheta (n + h) ≤
      ((H.filter fun h => (n + h).Prime).card : ℝ) * Real.log (3 * x) := by
    have hrewrite : ∑ h ∈ H, chebyshevTheta (n + h) =
        ∑ h ∈ H.filter (fun h => (n + h).Prime), Real.log ((n + h : ℕ) : ℝ) := by
      rw [sum_filter]
      rfl
    rw [hrewrite, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun h hh => ?_
    have hhH : h ∈ H := (mem_filter.mp hh).1
    have hp : (n + h).Prime := (mem_filter.mp hh).2
    have hle3x : ((n + h : ℕ) : ℝ) ≤ 3 * x := by
      push_cast
      linarith [hhx h hhH]
    exact Real.log_le_log (by exact_mod_cast hp.pos) hle3x
  have hcard_lt : (m : ℝ) < ((H.filter fun h => (n + h).Prime).card : ℝ) := by
    have hlt : (m : ℝ) * Real.log (3 * x) <
        ((H.filter fun h => (n + h).Prime).card : ℝ) * Real.log (3 * x) :=
      lt_of_lt_of_le hgt hupper
    exact lt_of_mul_lt_mul_right hlt (le_of_lt hlog3x_pos)
  have hcard_nat : m < (H.filter fun h => (n + h).Prime).card := by
    exact_mod_cast hcard_lt
  exact ⟨n, hn_ge, Nat.succ_le_of_lt hcard_nat⟩

/-- From `DHL[3, 2]`, every admissible finite set of at least `3` shifts has
infinitely many translates containing at least `2` primes. -/
theorem two_primes_in_admissible_three_tuple_of_DHL
    (hDHL : DHL 3 2)
    (H : Finset ℕ) (hcard : 3 ≤ H.card) (hadm : IsAdmissibleTuple H) :
    ∀ N : ℕ, ∃ n ≥ N, 2 ≤ (H.filter fun h => (n + h).Prime).card := by
  intro N
  rcases exists_subset_card_eq hcard with ⟨H', hsub, hcard'⟩
  rcases hDHL H' hcard' (hadm.subset hsub) N with ⟨n, hn, hprimes⟩
  exact ⟨n, hn, hprimes.trans (card_le_card (filter_subset_filter _ hsub))⟩

/-- From `DHL[3, 2]`, there are infinitely many primes `p` with another prime `q`
satisfying `p < q ≤ p + 6`. -/
theorem prime_gap_le_6_of_DHL (hDHL : DHL 3 2) :
    ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ ∃ q, p < q ∧ q ≤ p + 6 ∧ q.Prime := by
  intro N
  rcases hDHL ({0, 2, 6} : Finset ℕ) (by decide) admissible_zero_two_six N with
    ⟨n, hn, hcard⟩
  have h1lt : 1 < (({0, 2, 6} : Finset ℕ).filter fun h => (n + h).Prime).card := by omega
  rcases one_lt_card.mp h1lt with ⟨h₁, hh₁, h₂, hh₂, hne⟩
  rw [mem_filter] at hh₁ hh₂
  have hh₁_mem : h₁ = 0 ∨ h₁ = 2 ∨ h₁ = 6 := by simpa using hh₁.1
  have hh₂_mem : h₂ = 0 ∨ h₂ = 2 ∨ h₂ = 6 := by simpa using hh₂.1
  by_cases hlt : h₁ < h₂
  · refine ⟨n + h₁, by omega, hh₁.2, n + h₂, by omega, by omega, hh₂.2⟩
  · have hlt' : h₂ < h₁ := by omega
    refine ⟨n + h₂, by omega, hh₂.2, n + h₁, by omega, by omega, hh₁.2⟩

/-- From `DHL[3, 2]`, consecutive primes satisfy `p_{n+1} ≤ p_n + 6` for
arbitrarily large `n`. -/
theorem nth_prime_gap_le_6_of_DHL (hDHL : DHL 3 2) :
    ∀ N : ℕ, ∃ n ≥ N, Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime n + 6 := by
  intro N
  rcases prime_gap_le_6_of_DHL hDHL (Nat.nth Nat.Prime N) with
    ⟨p, hpN, hp, q, hpq, hqle, hq⟩
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let n : ℕ := Nat.count Nat.Prime p
  have hnp : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have hNn : N ≤ n := by
    by_contra hlt
    push Not at hlt
    have := hmono hlt
    rw [hnp] at this
    omega
  let m : ℕ := Nat.count Nat.Prime q
  have hmq : Nat.nth Nat.Prime m = q := Nat.nth_count hq
  have hnm : n < m := by
    by_contra hle
    push Not at hle
    have := hmono.monotone hle
    rw [hnp, hmq] at this
    omega
  have hnext : Nat.nth Nat.Prime (n + 1) ≤ q := by
    calc Nat.nth Nat.Prime (n + 1)
        ≤ Nat.nth Nat.Prime m := hmono.monotone (Nat.succ_le_of_lt hnm)
      _ = q := hmq
  exact ⟨n, hNn, hnext.trans (by omega)⟩

end GEHPrimeGaps
