/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Divisor bounds, totient bounds, and discrepancy algebra

Elementary analytic number theory bounds and algebraic helpers for Polymath8b Section 4:
* `divisor_bound_rpow`: `τ(n) ≤ C_ε n^ε` for every `ε > 0` and `n ≥ 1`.
* `harmonic_sum_le`: `∑_{n=1}^N 1/n ≤ 1 + log N` for `N ≥ 1`.
* `card_divisors_mul_le`: `τ(ab) ≤ τ(a) τ(b)`.
* `divisor_sum_pow_div_self`: `∑_{n ≤ x} τ(n)^K / n ≤ C_K (log x)^(2^K)` for `x ≥ 2`.
* `nat_div_totient_le`: `n / φ(n) ≤ 2 (1 + log n)` for `n ≥ 1`.
* Discrepancy linearity, finite-support reduction, and trivial bound.
* Dirichlet convolution commutativity, associativity, and dyadic support bound.
-/

@[expose] public section

open Finset

namespace GEHPrimeGaps

/-! ### 1. Elementary divisor bounds -/

private lemma nat_add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    calc e + 1 + 1 ≤ 2 * (e + 1) := by omega
      _ ≤ 2 * 2 ^ e := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (e + 1) := by ring

/-- Submultiplicativity of the divisor count function: `τ(a * b) ≤ τ(a) * τ(b)`. -/
lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [Nat.card_divisors hab, Nat.card_divisors ha, Nat.card_divisors hb]
  have h1 : ∏ p ∈ (a * b).primeFactors, ((a * b).factorization p + 1) ≤
      ∏ p ∈ (a * b).primeFactors, (a.factorization p + 1) * (b.factorization p + 1) := by
    refine prod_le_prod' fun p _ => ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    nlinarith
  rw [prod_mul_distrib] at h1
  have hsub_a : a.primeFactors ⊆ (a * b).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right a b) hab
  have hsub_b : b.primeFactors ⊆ (a * b).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left b a) hab
  have hpa : ∏ p ∈ (a * b).primeFactors, (a.factorization p + 1) =
      ∏ p ∈ a.primeFactors, (a.factorization p + 1) := by
    symm
    refine prod_subset hsub_a fun p _ hp => ?_
    have h0 : a.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    simp [h0]
  have hpb : ∏ p ∈ (a * b).primeFactors, (b.factorization p + 1) =
      ∏ p ∈ b.primeFactors, (b.factorization p + 1) := by
    symm
    refine prod_subset hsub_b fun p _ hp => ?_
    have h0 : b.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    simp [h0]
  rwa [hpa, hpb] at h1

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (ε : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ ε = ∏ i ∈ s, (f i) ^ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
        Real.mul_rpow (hf a (mem_insert_self a s))
          (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)),
        ih (fun i hi => hf i (mem_insert_of_mem hi))]

/-- Divisor bound: for every `ε > 0`, there exists `C > 0` such that
`τ(n) ≤ C * n ^ ε` for all `n ≥ 1`. -/
theorem divisor_bound_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set r : ℝ := (2 : ℝ) ^ ε
  have hr_gt : 1 < r := by
    have : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
    rw [this]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hε
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr_gt
  set M : ℝ := 1 + 1 / (r - 1)
  have hM_ge : 1 ≤ M := by
    unfold M
    linarith [div_pos one_pos hr_sub_pos]
  set P : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hsmall : ∀ p e : ℕ, 2 ≤ p → (e + 1 : ℝ) ≤ M * ((p : ℝ) ^ ε) ^ e := by
    intro p e hp
    have hbern : 1 + (e : ℝ) * (r - 1) ≤ r ^ e := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) e
      rwa [add_sub_cancel] at this
    have hr_pow_ge : (1 : ℝ) ≤ r ^ e := one_le_pow₀ (le_of_lt hr_gt)
    have hstep : (e + 1 : ℝ) ≤ M * r ^ e := by
      unfold M
      have h1 : (e : ℝ) ≤ (r ^ e - 1) / (r - 1) := by
        rw [le_div_iff₀ hr_sub_pos]
        linarith
      have h2 : (r ^ e - 1) / (r - 1) ≤ r ^ e / (r - 1) := by
        gcongr; linarith
      calc (e + 1 : ℝ) ≤ r ^ e + r ^ e / (r - 1) := by linarith
        _ = (1 + 1 / (r - 1)) * r ^ e := by ring
    have hpr : r ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) (le_of_lt hε)
    exact hstep.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hpr e) (by linarith))
  have hlarge : ∀ p e : ℕ, P ≤ p → (e + 1 : ℝ) ≤ ((p : ℝ) ^ ε) ^ e := by
    intro p e hp
    have hbase : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have h1 : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hp)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 (le_of_lt hε)
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one] at h2
      exact h2
    have hnat : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast nat_add_one_le_two_pow e
    exact hnat.trans (pow_le_pow_left₀ (by norm_num) hbase e)
  refine ⟨M ^ P, pow_pos (by linarith) P, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hτ : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      rw [Nat.card_divisors hn0]
    exact_mod_cast hnat
  have hn_rpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    have hfact : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hn0).symm
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      conv_lhs => rw [hfact]
      push_cast
      rfl
    rw [hcast, prod_rpow_eq _ _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _)]
    refine prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
        Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  rw [hτ, hn_rpow]
  have hle_prod : ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      ∏ p ∈ n.primeFactors, (if p < P then M else 1) * ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    refine prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with hlt
    · simpa [Nat.cast_add, Nat.cast_one] using hsmall p (n.factorization p) hp2
    · simpa [Nat.cast_add, Nat.cast_one, one_mul] using hlarge p (n.factorization p) (by omega)
  rw [prod_mul_distrib] at hle_prod
  have hconst : ∏ p ∈ n.primeFactors, (if p < P then M else 1) ≤ M ^ P := by
    calc ∏ p ∈ n.primeFactors, (if p < P then M else 1)
        = ∏ p ∈ n.primeFactors.filter (· < P), M := by
          rw [prod_ite, prod_const_one, mul_one]
      _ = M ^ (n.primeFactors.filter (· < P)).card := by rw [prod_const]
      _ ≤ M ^ P := by
          refine pow_le_pow_right₀ hM_ge ?_
          have hsub : n.primeFactors.filter (· < P) ⊆ range P := by
            intro p hp
            exact mem_range.mpr (mem_filter.mp hp).2
          simpa [card_range] using card_le_card hsub
  exact hle_prod.trans (mul_le_mul_of_nonneg_right hconst
    (prod_nonneg fun p _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) _))

/-! ### 2. Harmonic sum and divisor-power sum bounds -/

/-- Elementary harmonic sum bound: `∑_{n=1}^N 1/n ≤ 1 + log N` for `N ≥ 1`. -/
lemma harmonic_sum_le : ∀ {N : ℕ}, 1 ≤ N →
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | N + 2, _ => by
    have ih := harmonic_sum_le (show 1 ≤ N + 1 by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 2)]
    have hstep : (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ≤
        Real.log ((N + 2 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      have hexp : ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) ≤
          Real.exp (-(1 : ℝ) / ((N + 2 : ℕ) : ℝ)) := by
        have h := Real.add_one_le_exp (-(1 : ℝ) / ((N + 2 : ℕ) : ℝ))
        have heq : -(1 : ℝ) / ((N + 2 : ℕ) : ℝ) + 1 =
            ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog := Real.log_le_log (div_pos hpos1 hpos2) hexp
      rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2), Real.log_exp, neg_div] at hlog
      linarith
    linarith

private lemma sum_Icc_divisors_eq (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d (n / d) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), f d m := by
  have hl : ∑ p ∈ (Icc 1 N).sigma (fun n => n.divisors), f p.2 (p.1 / p.2) =
      ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d (n / d) :=
    Finset.sum_sigma (Icc 1 N) (fun n => n.divisors) (fun p => f p.2 (p.1 / p.2))
  have hr : ∑ p ∈ (Icc 1 N).sigma (fun d => Icc 1 (N / d)), f p.1 p.2 =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), f d m :=
    Finset.sum_sigma (Icc 1 N) (fun d => Icc 1 (N / d)) (fun p => f p.1 p.2)
  rw [← hl, ← hr]
  refine sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hn1, hnN⟩, hdvd, hn0⟩ := hp
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hn1
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hm1 : 1 ≤ n / d := by
      by_contra h0
      have hdiv0 : n / d = 0 := Nat.eq_zero_of_not_pos h0
      rw [hdiv0, mul_zero] at hmul
      omega
    have hmle : n / d ≤ N / d := Nat.div_le_div_right hnN
    have hdle : d ≤ N := (Nat.le_of_dvd hn1 hdvd).trans hnN
    exact ⟨⟨hd1, hdle⟩, ⟨hm1, hmle⟩⟩
  · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨rfl, hm⟩ := heq
    have h1 : d₁ * (n₁ / d₁) = n₁ := Nat.mul_div_cancel' hp₁.2.1
    have h2 : d₁ * (n₂ / d₁) = n₂ := Nat.mul_div_cancel' hp₂.2.1
    have hn : n₁ = n₂ := by rw [← h1, ← h2, hm]
    subst hn
    rfl
  · rintro ⟨d, m⟩ hq
    simp only [mem_sigma, mem_Icc] at hq
    obtain ⟨⟨hd1, hdN⟩, ⟨hm1, hmle⟩⟩ := hq
    have hmul_le : d * m ≤ N := (Nat.mul_le_mul_left d hmle).trans (Nat.mul_div_le N d)
    have hmul_pos : 1 ≤ d * m := Nat.mul_pos hd1 hm1
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hmul_pos, hmul_le⟩, dvd_mul_right d m, by omega⟩
    · simp [Nat.mul_div_cancel_left m hd1]
  · intro ⟨n, d⟩ _; rfl

/-- Divisor power sum bound: for every `K : ℕ`, there exists `C > 0` such that for all `x ≥ 2`,
`∑_{n=1}^{⌊x⌋₊} τ(n)^K / n ≤ C * (log x)^(2^K)`. -/
theorem divisor_sum_pow_div_self (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((n.divisors.card : ℝ) ^ K) / (n : ℝ) ≤ C * (Real.log x) ^ (2 ^ K) := by
  induction K with
  | zero =>
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨1 / Real.log 2 + 1, by positivity, ?_⟩
    intro x hx
    have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by positivity) (Nat.floor_le (by linarith))
    simp only [pow_zero, pow_one]
    calc ∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ)
        ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := harmonic_sum_le hN1
      _ ≤ 1 + Real.log x := by linarith
      _ ≤ Real.log x / Real.log 2 + Real.log x := by
          have : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx
          linarith
      _ = (1 / Real.log 2 + 1) * Real.log x := by ring
  | succ K ih =>
    rcases ih with ⟨C, hC_pos, hC⟩
    refine ⟨C ^ 2, sq_pos_of_pos hC_pos, ?_⟩
    intro x hx
    set N : ℕ := ⌊x⌋₊
    have hsum_nn : 0 ≤ ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ K) / (n : ℝ) :=
      sum_nonneg fun n _ => by positivity
    calc ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ (K + 1)) / (n : ℝ)
        = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors,
            ((d * (n / d)).divisors.card : ℝ) ^ K / ((d * (n / d) : ℕ) : ℝ) := by
          refine sum_congr rfl fun n _ => ?_
          have hcongr : ∑ d ∈ n.divisors,
              ((d * (n / d)).divisors.card : ℝ) ^ K / ((d * (n / d) : ℕ) : ℝ) =
              ∑ _d ∈ n.divisors, (n.divisors.card : ℝ) ^ K / (n : ℝ) := by
            refine sum_congr rfl fun d hd => ?_
            have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
            rw [hmul]
          rw [hcongr, sum_const, nsmul_eq_mul, pow_succ]
          ring
      _ = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d),
            ((d * m).divisors.card : ℝ) ^ K / ((d * m : ℕ) : ℝ) :=
          sum_Icc_divisors_eq N (fun d m => ((d * m).divisors.card : ℝ) ^ K / ((d * m : ℕ) : ℝ))
      _ ≤ ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d),
            (((d.divisors.card : ℝ) ^ K) / (d : ℝ)) *
              (((m.divisors.card : ℝ) ^ K) / (m : ℝ)) := by
          refine sum_le_sum fun d _ => sum_le_sum fun m _ => ?_
          have hsub : ((d * m).divisors.card : ℝ) ≤
              (d.divisors.card : ℝ) * (m.divisors.card : ℝ) := by
            exact_mod_cast card_divisors_mul_le d m
          have hpow : ((d * m).divisors.card : ℝ) ^ K ≤
              (d.divisors.card : ℝ) ^ K * (m.divisors.card : ℝ) ^ K := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsub K
          calc ((d * m).divisors.card : ℝ) ^ K / ((d * m : ℕ) : ℝ)
              ≤ ((d.divisors.card : ℝ) ^ K * (m.divisors.card : ℝ) ^ K) / ((d * m : ℕ) : ℝ) := by
                gcongr
            _ = (((d.divisors.card : ℝ) ^ K) / (d : ℝ)) *
                  (((m.divisors.card : ℝ) ^ K) / (m : ℝ)) := by
                push_cast; ring
      _ ≤ ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
            (((d.divisors.card : ℝ) ^ K) / (d : ℝ)) *
              (((m.divisors.card : ℝ) ^ K) / (m : ℝ)) := by
          refine sum_le_sum fun d _ =>
            sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self N d))
              (fun _ _ _ => by positivity)
      _ = (∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ K) / (n : ℝ)) ^ 2 := by
          rw [sq, sum_mul]
          refine sum_congr rfl fun d _ => ?_
          rw [mul_sum]
      _ ≤ (C * (Real.log x) ^ (2 ^ K)) ^ 2 := pow_le_pow_left₀ hsum_nn (hC x hx) 2
      _ = C ^ 2 * (Real.log x) ^ (2 ^ (K + 1)) := by
          have hexp : 2 ^ K * 2 = 2 ^ (K + 1) := by rw [pow_succ]
          rw [mul_pow, ← pow_mul, hexp]

/-! ### 3. Elementary upper bound for `n / φ(n)` -/

private lemma prod_sq_div_sq_sub_one : ∀ {N : ℕ}, 1 ≤ N →
    ∏ k ∈ Icc 2 N, (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) = 2 * (N : ℝ) / ((N : ℝ) + 1)
  | 0, h => by omega
  | 1, _ => by norm_num
  | N + 2, _ => by
    have ih := prod_sq_div_sq_sub_one (show 1 ≤ N + 1 by omega)
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ N + 2), ih]
    push_cast
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (N : ℝ) + 3 ≠ 0 := by positivity
    have h4 : ((N : ℝ) + 2) ^ 2 - 1 ≠ 0 := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have h5 : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
    have h6 : (N : ℝ) + 2 + 1 = (N : ℝ) + 3 := by ring
    rw [h5, h6]
    field_simp [h1, h2, h3, h4]
    ring

private lemma prod_primeFactors_one_add_inv_le {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hexpand : ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) =
      ∑ T ∈ n.primeFactors.powerset, (1 : ℝ) / (∏ p ∈ T, (p : ℝ)) := by
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_const_one, mul_one, Finset.prod_div_distrib, prod_const_one]
  rw [hexpand]
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have hP₁ : ∀ p ∈ T₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hT₁ hp)
    have hP₂ : ∀ p ∈ T₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hT₂ hp)
    ext p
    by_cases hp : p.Prime
    · have h1 : p ∣ ∏ q ∈ T₁, q ↔ p ∈ T₁ := by
        rw [hp.prime.dvd_finsetProd_iff]
        constructor
        · rintro ⟨q, hq, hpq⟩
          exact (Nat.prime_dvd_prime_iff_eq hp (hP₁ q hq)).mp hpq ▸ hq
        · intro hp₁; exact ⟨p, hp₁, dvd_rfl⟩
      have h2 : p ∣ ∏ q ∈ T₂, q ↔ p ∈ T₂ := by
        rw [hp.prime.dvd_finsetProd_iff]
        constructor
        · rintro ⟨q, hq, hpq⟩
          exact (Nat.prime_dvd_prime_iff_eq hp (hP₂ q hq)).mp hpq ▸ hq
        · intro hp₂; exact ⟨p, hp₂, dvd_rfl⟩
      rw [← h1, heq, h2]
    · constructor <;> intro hmem
      · exact absurd (hP₁ p hmem) hp
      · exact absurd (hP₂ p hmem) hp
  have hsub : n.primeFactors.powerset.image (fun T => ∏ p ∈ T, p) ⊆ Icc 1 n := by
    intro d hd
    rcases mem_image.mp hd with ⟨T, hT, rfl⟩
    have hTsub : T ⊆ n.primeFactors := mem_powerset.mp hT
    have hdvd_rad : (∏ p ∈ T, p) ∣ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ hTsub
    have hrad_dvd : (∏ p ∈ n.primeFactors, p) ∣ n := by
      have hfact : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hn0).symm
      conv_rhs => rw [hfact]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have he : 1 ≤ n.factorization p := by
        have := Nat.mem_primeFactors.mp hp
        exact (Nat.Prime.dvd_iff_one_le_factorization this.1 hn0).mp this.2.1
      exact dvd_pow_self p (by omega)
    have hdvd : (∏ p ∈ T, p) ∣ n := hdvd_rad.trans hrad_dvd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hn, Nat.le_of_dvd hn hdvd⟩
  calc ∑ T ∈ n.primeFactors.powerset, (1 : ℝ) / (∏ p ∈ T, (p : ℝ))
      = ∑ d ∈ n.primeFactors.powerset.image (fun T => ∏ p ∈ T, p), (1 : ℝ) / (d : ℝ) := by
        rw [Finset.sum_image hinj]
        refine sum_congr rfl fun T _ => by push_cast; rfl
    _ ≤ ∑ d ∈ Icc 1 n, (1 : ℝ) / (d : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log (n : ℝ) := harmonic_sum_le hn

/-- Elementary upper bound: `n / φ(n) ≤ 2 * (1 + log n)` for all `n ≥ 1`. -/
theorem nat_div_totient_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by
  have hratio : (n : ℝ) / (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    have hmul : (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
        (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      have hnat := Nat.totient_mul_prod_primeFactors n
      have hcast : ((n.totient * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
          ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      convert hcast using 3 with p hp
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    have hφ_ne : (n.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
    have hprod_ne : ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) ≠ 0 :=
      prod_ne_zero_iff.mpr fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff hφ_ne hprod_ne]
    linarith
  have hsplit : ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) =
      (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ n.primeFactors, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (p : ℝ) ≠ 0 := by linarith
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  have hsecond : ∏ p ∈ n.primeFactors, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) ≤ 2 := by
    have hsub : n.primeFactors ⊆ Icc 2 n := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
        Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)⟩
    have hge1 : ∀ k ∈ Icc 2 n, (1 : ℝ) ≤ (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
      intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      rw [one_le_div (by nlinarith)]
      linarith
    calc ∏ p ∈ n.primeFactors, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)
        ≤ ∏ k ∈ Icc 2 n, (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
          rw [← Finset.prod_sdiff hsub]
          have hrest : (1 : ℝ) ≤ ∏ k ∈ Icc 2 n \ n.primeFactors, (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) :=
            Finset.one_le_prod₀ fun k hk => hge1 k (mem_sdiff.mp hk).1
          have hbase : 0 ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) :=
            prod_nonneg fun p hp => by linarith [hge1 p (hsub hp)]
          exact le_mul_of_one_le_left hbase hrest
      _ = 2 * (n : ℝ) / ((n : ℝ) + 1) := prod_sq_div_sq_sub_one hn
      _ ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  have hfirst := prod_primeFactors_one_add_inv_le hn
  have hnn1 : 0 ≤ ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) :=
    prod_nonneg fun _ _ => by positivity
  rw [hratio, hsplit]
  calc (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ n.primeFactors, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1))
      ≤ (1 + Real.log (n : ℝ)) * 2 :=
        mul_le_mul hfirst hsecond (prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (sq_nonneg _) (by nlinarith))
          (by linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))])
    _ = 2 * (1 + Real.log (n : ℝ)) := by ring

/-! ### 4. Discrepancy algebra and trivial bound -/

/-- Rewrite `discrepancy f q a` as finite sums over any finset containing `support f`. -/
lemma discrepancy_eq_finset_sum {f : ℕ → ℝ} {S : Finset ℕ}
    (hS : ∀ n : ℕ, f n ≠ 0 → n ∈ S) (q a : ℕ) :
    discrepancy f q a =
      (∑ n ∈ S, if n % q = a % q then f n else 0) -
        (1 / (q.totient : ℝ)) * (∑ n ∈ S, if Nat.Coprime n q then f n else 0) := by
  unfold discrepancy
  rw [tsum_eq_sum (s := S), tsum_eq_sum (s := S)]
  · intro n hn
    split_ifs <;> [exact by_contra (fun hne => hn (hS n hne)); rfl]
  · intro n hn
    split_ifs <;> [exact by_contra (fun hne => hn (hS n hne)); rfl]

@[simp]
lemma discrepancy_zero (q a : ℕ) : discrepancy (0 : ℕ → ℝ) q a = 0 := by
  simp [discrepancy]

@[simp]
lemma discrepancy_const_zero (q a : ℕ) : discrepancy (fun _ => (0 : ℝ)) q a = 0 := by
  simp [discrepancy]

lemma discrepancy_neg (f : ℕ → ℝ) (q a : ℕ) :
    discrepancy (fun n => -f n) q a = -discrepancy f q a := by
  unfold discrepancy
  have h1 : (fun n => if n % q = a % q then -f n else 0) =
      fun n => -(if n % q = a % q then f n else 0) := by
    ext n; split_ifs <;> ring
  have h2 : (fun n => if Nat.Coprime n q then -f n else 0) =
      fun n => -(if Nat.Coprime n q then f n else 0) := by
    ext n; split_ifs <;> ring
  rw [h1, h2, tsum_neg, tsum_neg]
  ring

lemma discrepancy_smul (c : ℝ) (f : ℕ → ℝ) (q a : ℕ) :
    discrepancy (fun n => c * f n) q a = c * discrepancy f q a := by
  unfold discrepancy
  have h1 : (fun n => if n % q = a % q then c * f n else 0) =
      fun n => c * (if n % q = a % q then f n else 0) := by
    ext n; split_ifs <;> ring
  have h2 : (fun n => if Nat.Coprime n q then c * f n else 0) =
      fun n => c * (if Nat.Coprime n q then f n else 0) := by
    ext n; split_ifs <;> ring
  rw [h1, h2, tsum_mul_left, tsum_mul_left]
  ring

lemma discrepancy_add {f g : ℕ → ℝ} {S : Finset ℕ}
    (hf : ∀ n, f n ≠ 0 → n ∈ S) (hg : ∀ n, g n ≠ 0 → n ∈ S) (q a : ℕ) :
    discrepancy (fun n => f n + g n) q a = discrepancy f q a + discrepancy g q a := by
  have hfg : ∀ n, f n + g n ≠ 0 → n ∈ S := fun n h => by
    by_contra hn
    have h1 : f n = 0 := by_contra fun hne => hn (hf n hne)
    have h2 : g n = 0 := by_contra fun hne => hn (hg n hne)
    exact h (by rw [h1, h2, add_zero])
  rw [discrepancy_eq_finset_sum hfg, discrepancy_eq_finset_sum hf, discrepancy_eq_finset_sum hg]
  have h1 : ∑ n ∈ S, (if n % q = a % q then f n + g n else 0) =
      (∑ n ∈ S, if n % q = a % q then f n else 0) +
        (∑ n ∈ S, if n % q = a % q then g n else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => by split_ifs <;> ring
  have h2 : ∑ n ∈ S, (if Nat.Coprime n q then f n + g n else 0) =
      (∑ n ∈ S, if Nat.Coprime n q then f n else 0) +
        (∑ n ∈ S, if Nat.Coprime n q then g n else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => by split_ifs <;> ring
  rw [h1, h2]
  ring

lemma discrepancy_sub {f g : ℕ → ℝ} {S : Finset ℕ}
    (hf : ∀ n, f n ≠ 0 → n ∈ S) (hg : ∀ n, g n ≠ 0 → n ∈ S) (q a : ℕ) :
    discrepancy (fun n => f n - g n) q a = discrepancy f q a - discrepancy g q a := by
  have hneg : ∀ n, -g n ≠ 0 → n ∈ S := fun n h => hg n (neg_ne_zero.mp h)
  have heq : (fun n => f n - g n) = fun n => f n + (-g n) := by ext n; ring
  rw [heq, discrepancy_add hf hneg, discrepancy_neg]
  ring

lemma discrepancy_sum {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ) (S : Finset ℕ)
    (hf : ∀ i ∈ I, ∀ n, f i n ≠ 0 → n ∈ S) (q a : ℕ) :
    discrepancy (fun n => ∑ i ∈ I, f i n) q a = ∑ i ∈ I, discrepancy (f i) q a := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hfI : ∀ j ∈ I, ∀ n, f j n ≠ 0 → n ∈ S := fun j hj => hf j (mem_insert_of_mem hj)
    have hsum_supp : ∀ n, ∑ j ∈ I, f j n ≠ 0 → n ∈ S := fun n hne => by
      by_contra hn
      apply hne
      refine sum_eq_zero fun j hj => by_contra fun hj0 => hn (hfI j hj n hj0)
    have hfun : (fun n => ∑ j ∈ insert i I, f j n) = fun n => f i n + ∑ j ∈ I, f j n := by
      ext n; exact sum_insert hi
    rw [hfun, discrepancy_add (hf i (mem_insert_self i I)) hsum_supp, ih hfI, sum_insert hi]

private lemma card_Icc_mod_eq_le (N q a : ℕ) :
    ((Icc 1 N).filter (fun n => n % q = a % q)).card ≤ N / q + 1 := by
  have hinj : Set.InjOn (fun n => n / q)
      (((Icc 1 N).filter (fun n => n % q = a % q)) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    dsimp only at hdiv
    have hmod₁ : n₁ % q = a % q := (mem_filter.mp hn₁).2
    have hmod₂ : n₂ % q = a % q := (mem_filter.mp hn₂).2
    have e₁ := Nat.div_add_mod n₁ q
    have e₂ := Nat.div_add_mod n₂ q
    rw [hdiv, hmod₁, ← hmod₂] at e₁
    omega
  have hsub : ((Icc 1 N).filter (fun n => n % q = a % q)).image (· / q) ⊆ range (N / q + 1) := by
    intro k hk
    rcases mem_image.mp hk with ⟨n, hn, rfl⟩
    have hnle : n ≤ N := (mem_Icc.mp (mem_filter.mp hn).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnle))
  calc ((Icc 1 N).filter (fun n => n % q = a % q)).card
      = (((Icc 1 N).filter (fun n => n % q = a % q)).image (· / q)).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (range (N / q + 1)).card := card_le_card hsub
    _ = N / q + 1 := card_range _

/-- Trivial discrepancy bound for sequences supported on `[1, N]` and bounded in absolute value
by `M`. -/
theorem discrepancy_trivial_bound {f : ℕ → ℝ} {N q a : ℕ} {M : ℝ}
    (hq : 1 ≤ q) (hsupp : ∀ n : ℕ, f n ≠ 0 → 1 ≤ n ∧ n ≤ N)
    (hbound : ∀ n : ℕ, |f n| ≤ M) :
    |discrepancy f q a| ≤ M * ((N : ℝ) / (q : ℝ) + 1 + (N : ℝ) / (q.totient : ℝ)) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hbound 0)
  have hS : ∀ n, f n ≠ 0 → n ∈ Icc 1 N := fun n hn => mem_Icc.mpr (hsupp n hn)
  rw [discrepancy_eq_finset_sum hS]
  have h1 : |∑ n ∈ Icc 1 N, if n % q = a % q then f n else 0| ≤
      M * ((N : ℝ) / (q : ℝ) + 1) := by
    have hfilt : ∑ n ∈ Icc 1 N, (if n % q = a % q then f n else 0) =
        ∑ n ∈ (Icc 1 N).filter (fun n => n % q = a % q), f n := (sum_filter _ _).symm
    rw [hfilt]
    calc |∑ n ∈ (Icc 1 N).filter (fun n => n % q = a % q), f n|
        ≤ ∑ n ∈ (Icc 1 N).filter (fun n => n % q = a % q), |f n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ (Icc 1 N).filter (fun n => n % q = a % q), M := sum_le_sum fun n _ => hbound n
      _ = (((Icc 1 N).filter (fun n => n % q = a % q)).card : ℝ) * M := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((N / q + 1 : ℕ) : ℝ) * M := by
          gcongr; exact card_Icc_mod_eq_le N q a
      _ ≤ ((N : ℝ) / (q : ℝ) + 1) * M := by
          gcongr
          push_cast
          have : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
          linarith
      _ = M * ((N : ℝ) / (q : ℝ) + 1) := by ring
  have h2 : |(1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 N, if Nat.Coprime n q then f n else 0| ≤
      M * ((N : ℝ) / (q.totient : ℝ)) := by
    have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    rw [abs_mul, abs_of_pos (div_pos one_pos hφ_pos)]
    have hsum : |∑ n ∈ Icc 1 N, if Nat.Coprime n q then f n else 0| ≤ M * (N : ℝ) := by
      calc |∑ n ∈ Icc 1 N, if Nat.Coprime n q then f n else 0|
          ≤ ∑ n ∈ Icc 1 N, |if Nat.Coprime n q then f n else 0| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Icc 1 N, M := sum_le_sum fun n _ => by
            split_ifs <;> [exact hbound n; simpa using hM]
        _ = ((Icc 1 N).card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
        _ = (N : ℝ) * M := by simp [Nat.card_Icc]
        _ = M * (N : ℝ) := by ring
    calc (1 / (q.totient : ℝ)) * |∑ n ∈ Icc 1 N, if Nat.Coprime n q then f n else 0|
        ≤ (1 / (q.totient : ℝ)) * (M * (N : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M * ((N : ℝ) / (q.totient : ℝ)) := by ring
  calc |(∑ n ∈ Icc 1 N, if n % q = a % q then f n else 0) -
          (1 / (q.totient : ℝ)) * (∑ n ∈ Icc 1 N, if Nat.Coprime n q then f n else 0)|
      ≤ |∑ n ∈ Icc 1 N, if n % q = a % q then f n else 0| +
          |(1 / (q.totient : ℝ)) * (∑ n ∈ Icc 1 N, if Nat.Coprime n q then f n else 0)| :=
        abs_sub _ _
    _ ≤ M * ((N : ℝ) / (q : ℝ) + 1) + M * ((N : ℝ) / (q.totient : ℝ)) := add_le_add h1 h2
    _ = M * ((N : ℝ) / (q : ℝ) + 1 + (N : ℝ) / (q.totient : ℝ)) := by ring

/-! ### 5. Dirichlet convolution helpers -/

private def toAF (u : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k = 0 then 0 else u k, by simp⟩

private lemma dirichletConv_eq_toAF_mul (u v : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0) :
    dirichletConv u v m = (toAF u * toAF v) m := by
  rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun (a b : ℕ) => toAF u a * toAF v b) (n := m)]
  unfold dirichletConv
  refine sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hmd0 : m / d ≠ 0 := by
    have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    intro h0
    rw [h0, mul_zero] at hmul
    exact hm hmul.symm
  simp [toAF, hd0, hmd0]

/-- Commutativity of `dirichletConv`. -/
lemma dirichletConv_comm (α β : ℕ → ℝ) (n : ℕ) :
    dirichletConv α β n = dirichletConv β α n := by
  by_cases hn : n = 0
  · subst hn; simp [dirichletConv]
  rw [dirichletConv_eq_toAF_mul α β hn, dirichletConv_eq_toAF_mul β α hn, mul_comm]

/-- Associativity of `dirichletConv`. -/
lemma dirichletConv_assoc (α β γ : ℕ → ℝ) (n : ℕ) :
    dirichletConv (dirichletConv α β) γ n = dirichletConv α (dirichletConv β γ) n := by
  by_cases hn : n = 0
  · subst hn; simp [dirichletConv]
  have h1 : dirichletConv (dirichletConv α β) γ n = ((toAF α * toAF β) * toAF γ) n := by
    rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal
          (f := fun (a b : ℕ) => (toAF α * toAF β) a * toAF γ b) (n := n)]
    unfold dirichletConv
    refine sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hnd0 : n / d ≠ 0 := by
      have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      intro h0
      rw [h0, mul_zero] at hmul
      exact hn hmul.symm
    change dirichletConv α β d * γ (n / d) = (toAF α * toAF β) d * toAF γ (n / d)
    rw [dirichletConv_eq_toAF_mul α β hd0]
    simp [toAF, hnd0]
  have h2 : dirichletConv α (dirichletConv β γ) n = (toAF α * (toAF β * toAF γ)) n := by
    rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal
          (f := fun (a b : ℕ) => toAF α a * (toAF β * toAF γ) b) (n := n)]
    unfold dirichletConv
    refine sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hnd0 : n / d ≠ 0 := by
      have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      intro h0
      rw [h0, mul_zero] at hmul
      exact hn hmul.symm
    change α d * dirichletConv β γ (n / d) = toAF α d * (toAF β * toAF γ) (n / d)
    rw [dirichletConv_eq_toAF_mul β γ hnd0]
    simp [toAF, hd0]
  rw [h1, h2, mul_assoc]

/-- Support bound for the Dirichlet convolution of two dyadically supported sequences. -/
lemma dirichletConv_support_Icc {α β : ℕ → ℝ} {N M : ℝ}
    (hN : 0 < N) (hM : 0 < M)
    (hα : ∀ n : ℕ, α n ≠ 0 → N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hβ : ∀ m : ℕ, β m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    {n : ℕ} (hn : dirichletConv α β n ≠ 0) :
    N * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * N * M := by
  unfold dirichletConv at hn
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hαd : α d ≠ 0 := left_ne_zero_of_mul hterm
  have hβd : β (n / d) ≠ 0 := right_ne_zero_of_mul hterm
  have ⟨hd_lo, hd_hi⟩ := hα d hαd
  have ⟨hm_lo, hm_hi⟩ := hβ (n / d) hβd
  have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [← hmul]
  constructor
  · exact mul_le_mul hd_lo hm_lo (le_of_lt hM) (by linarith)
  · calc (d : ℝ) * ((n / d : ℕ) : ℝ)
        ≤ (2 * N) * (2 * M) := mul_le_mul hd_hi hm_hi (Nat.cast_nonneg _) (by linarith)
      _ = 4 * N * M := by ring

end GEHPrimeGaps
