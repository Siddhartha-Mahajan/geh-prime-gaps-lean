/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.HilbertSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors

/-!
# Smooth sieve weights (Polymath8b §4)

Defines the logarithmic coordinate `logBase`, the divisor-sum smooth sieve weight
`smoothWeight`, and the quadratic sieve weight `sieveNu`, and establishes:
* `smoothWeight_prime`: on primes `p ≥ x`, `smoothWeight F x p = F 0` when `F` vanishes on `[1, ∞)`.
* `abs_smoothWeight_le`: `|smoothWeight F x n| ≤ M * τ(n)` when `|F| ≤ M`.
* `smoothWeight_eq_sum_le`: restricts divisor sum to `d ≤ x ^ S` when `F` vanishes on `(S, ∞)`.
* `smoothWeight_prod_primes`: alternating powerset-sum formula on squarefree products of primes.
* `smoothWeight_list_prod_primes_eq_iterDiffOp`: bridge to `iterDiffOp` from `HilbertSimplex.lean`.
* `sieveNu_nonneg`, `sieveNu_expand`, and `sieveNu_split_lower` (the `(x₁ + x₂)² ≥ x₁² + 2 x₁ x₂`
  decomposition used for Polymath8b's lower-bound sieve weights).
-/

@[expose] public section

open Finset

namespace GEHPrimeGaps.Sieve

/-! ### 1. Logarithmic coordinate -/

/-- Logarithmic coordinate `log_x(n) = log n / log x`. -/
noncomputable def logBase (x : ℝ) (n : ℕ) : ℝ :=
  Real.log (n : ℝ) / Real.log x

@[simp]
lemma logBase_one (x : ℝ) : logBase x 1 = 0 := by
  simp [logBase]

lemma logBase_mul {x : ℝ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logBase x (a * b) = logBase x a + logBase x b := by
  unfold logBase
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb), add_div]

lemma logBase_prod {ι : Type*} (s : Finset ι) (x : ℝ) (g : ι → ℕ)
    (hg : ∀ i ∈ s, g i ≠ 0) :
    logBase x (∏ i ∈ s, g i) = ∑ i ∈ s, logBase x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have ha0 : g a ≠ 0 := hg a (mem_insert_self a s)
    have hs0 : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, g i) ≠ 0 := prod_ne_zero_iff.mpr hs0
    rw [logBase_mul ha0 hprod0, ih hs0]

lemma logBase_nonneg {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ logBase x n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (le_of_lt (Real.log_pos hx))

lemma logBase_le_iff_le_rpow {x S : ℝ} (hx : 1 < x) {n : ℕ} (hn : 1 ≤ n) :
    logBase x n ≤ S ↔ (n : ℝ) ≤ x ^ S := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold logBase
  rw [div_le_iff₀ hlogx]
  constructor
  · intro h
    calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hnpos).symm
      _ ≤ Real.exp (S * Real.log x) := Real.exp_le_exp.mpr h
      _ = x ^ S := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
  · intro h
    calc Real.log (n : ℝ) ≤ Real.log (x ^ S) := Real.log_le_log hnpos h
      _ = S * Real.log x := by rw [Real.rpow_def_of_pos hxpos, Real.log_exp, mul_comm]

lemma logBase_ge_one_of_le {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : x ≤ (n : ℝ)) :
    1 ≤ logBase x n := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  unfold logBase
  rw [one_le_div hlogx]
  exact Real.log_le_log (by linarith) hn

/-! ### 2. Smooth sieve weights -/

/-- Smooth sieve weight `∑_{d ∣ n} μ(d) F(log d / log x)`. -/
noncomputable def smoothWeight (F : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * F (logBase x d)

/-- On any prime `p ≥ x`, if `F` vanishes on `[1, ∞)`, then `smoothWeight F x p = F 0`. -/
theorem smoothWeight_prime {F : ℝ → ℝ} {x : ℝ} {p : ℕ}
    (hx : 1 < x) (hp : p.Prime) (hxp : x ≤ (p : ℝ)) (hF : ∀ t : ℝ, 1 ≤ t → F t = 0) :
    smoothWeight F x p = F 0 := by
  unfold smoothWeight
  rw [hp.divisors, sum_pair hp.ne_one.symm]
  rw [ArithmeticFunction.moebius_apply_one, logBase_one,
      ArithmeticFunction.moebius_apply_prime hp,
      hF (logBase x p) (logBase_ge_one_of_le hx hxp)]
  simp

private lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := d)
  exact_mod_cast h

/-- Pointwise divisor bound: if `|F t| ≤ M` for all `t`, then
`|smoothWeight F x n| ≤ M * τ(n)`. -/
theorem abs_smoothWeight_le {F : ℝ → ℝ} {M : ℝ} (hF : ∀ t : ℝ, |F t| ≤ M)
    (x : ℝ) (n : ℕ) :
    |smoothWeight F x n| ≤ M * (n.divisors.card : ℝ) := by
  unfold smoothWeight
  calc |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * F (logBase x d)|
      ≤ ∑ d ∈ n.divisors, |(ArithmeticFunction.moebius d : ℝ) * F (logBase x d)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, M := by
        refine sum_le_sum fun d _ => ?_
        rw [abs_mul]
        have hM : 0 ≤ M := (abs_nonneg (F 0)).trans (hF 0)
        calc |(ArithmeticFunction.moebius d : ℝ)| * |F (logBase x d)|
            ≤ 1 * M := mul_le_mul (abs_moebius_le_one d) (hF _) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    _ = M * (n.divisors.card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Support truncation: if `1 < x`, `0 ≤ S`, and `F t = 0` for all `t > S`, then the
divisor sum in `smoothWeight F x n` may be restricted to divisors `d ≤ x ^ S`. -/
theorem smoothWeight_eq_sum_le {F : ℝ → ℝ} {x S : ℝ}
    (hx : 1 < x) (hF : ∀ t : ℝ, S < t → F t = 0) (n : ℕ) :
    smoothWeight F x n =
      ∑ d ∈ n.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ x ^ S),
        (ArithmeticFunction.moebius d : ℝ) * F (logBase x d) := by
  unfold smoothWeight
  rw [sum_filter]
  refine sum_congr rfl fun d hd => ?_
  split_ifs with hle
  · rfl
  · have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hgt : S < logBase x d := by
      by_contra hnot
      push Not at hnot
      exact hle ((logBase_le_iff_le_rpow hx hd1).mp hnot)
    rw [hF _ hgt, mul_zero]

/-! ### 3. Exact evaluation on products of distinct primes -/

private lemma moebius_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ArithmeticFunction.moebius (∏ p ∈ P, p) = (-1 : ℤ) ^ P.card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
    rw [prod_insert hps, card_insert_of_notMem hps,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp, ih hs, pow_succ']

private lemma divisors_prime_mul_of_not_dvd {p m : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) :
    (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
  have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
  ext d
  simp only [Nat.mem_divisors, mem_union, mem_image, hpm, hm, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro hdvd
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨e, rfl⟩
      right
      exact ⟨e, (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd, rfl⟩
    · left
      exact Nat.Coprime.dvd_of_dvd_mul_left ((hp.coprime_iff_not_dvd).mpr hpd).symm hdvd
  · rintro (hdvd | ⟨e, he, rfl⟩)
    · exact hdvd.trans (dvd_mul_left m p)
    · exact mul_dvd_mul_left p he

private lemma divisors_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).divisors = P.powerset.image (fun T => ∏ p ∈ T, p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [prod_insert hps, divisors_prime_mul_of_not_dvd hp hprod_ne, ih hs, powerset_insert]
    ext d
    simp only [mem_union, mem_image, mem_powerset]
    constructor
    · rintro (⟨T, hTs, rfl⟩ | ⟨_, ⟨T, hTs, rfl⟩, rfl⟩)
      · exact ⟨T, Or.inl hTs, rfl⟩
      · refine ⟨insert p T, Or.inr ⟨T, hTs, rfl⟩, ?_⟩
        rw [prod_insert (fun hpT => hps (hTs hpT))]
    · rintro ⟨T, hTs | ⟨T', hT's, rfl⟩, rfl⟩
      · exact Or.inl ⟨T, hTs, rfl⟩
      · refine Or.inr ⟨∏ q ∈ T', q, ⟨T', hT's, rfl⟩, ?_⟩
        rw [prod_insert (fun hpT' => hps (hT's hpT'))]

private lemma injOn_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (P.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  dsimp only at heq
  have hP₁ : ∀ p ∈ T₁, p.Prime := fun p hp => hP p (mem_powerset.mp hT₁ hp)
  have hP₂ : ∀ p ∈ T₂, p.Prime := fun p hp => hP p (mem_powerset.mp hT₂ hp)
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

/-- Exact alternating powerset-sum formula for `smoothWeight` on a product of distinct primes. -/
theorem smoothWeight_prod_primes (F : ℝ → ℝ) (x : ℝ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    smoothWeight F x (∏ p ∈ P, p) =
      ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * F (∑ p ∈ T, logBase x p) := by
  unfold smoothWeight
  rw [divisors_prod_primes hP, sum_image (injOn_prod_primes hP)]
  refine sum_congr rfl fun T hT => ?_
  have hPT : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.mp hT hp)
  rw [moebius_prod_primes hPT, logBase_prod T x (fun p => p) (fun p hp => (hPT p hp).ne_zero)]
  push_cast
  rfl

/-- Exact bridge between `smoothWeight` on a squarefree product of distinct primes and
the iterated finite-difference operator `iterDiffOp` from `HilbertSimplex.lean`. -/
theorem smoothWeight_list_prod_primes_eq_iterDiffOp (F : ℝ → ℝ) (x : ℝ)
    (ps : List ℕ) (hnodup : ps.Nodup) (hP : ∀ p ∈ ps, p.Prime) :
    smoothWeight F x ps.prod =
      (-1 : ℝ) ^ ps.length * iterDiffOp (ps.map (logBase x)) F 0 := by
  induction ps generalizing F with
  | nil =>
    simp [smoothWeight]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hp_not, hps_nodup⟩ := hnodup
    have hp : p.Prime := hP p (by simp)
    have hps_P : ∀ q ∈ ps, q.Prime := fun q hq => hP q (by simp [hq])
    have hlist_prod : ∀ (l : List ℕ), l.Nodup → l.prod = ∏ q ∈ l.toFinset, q := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ihl =>
        rw [List.nodup_cons] at hl
        rw [List.prod_cons, List.toFinset_cons, prod_insert (by simpa using hl.1), ihl hl.2]
    have hfinset_eq : (p :: ps).prod = ∏ q ∈ insert p ps.toFinset, q := by
      rw [hlist_prod (p :: ps) (List.nodup_cons.mpr ⟨hp_not, hps_nodup⟩), List.toFinset_cons]
    have hP_ins : ∀ q ∈ insert p ps.toFinset, q.Prime := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq'
      · exact hp
      · exact hps_P q (List.mem_toFinset.mp hq')
    have hP_fin : ∀ q ∈ ps.toFinset, q.Prime := fun q hq => hps_P q (List.mem_toFinset.mp hq)
    have hp_not_fin : p ∉ ps.toFinset := by simpa using hp_not
    have hsplit : smoothWeight F x (p :: ps).prod =
        smoothWeight F x ps.prod - smoothWeight (fun t => F (t + logBase x p)) x ps.prod := by
      rw [hfinset_eq, smoothWeight_prod_primes F x hP_ins,
          hlist_prod ps hps_nodup,
          smoothWeight_prod_primes F x hP_fin,
          smoothWeight_prod_primes (fun t => F (t + logBase x p)) x hP_fin,
          powerset_insert, sum_union]
      · rw [sum_image (by
          intro T₁ hT₁ T₂ hT₂ heq
          have hp1 : p ∉ T₁ := fun h => hp_not_fin (mem_powerset.mp hT₁ h)
          have hp2 : p ∉ T₂ := fun h => hp_not_fin (mem_powerset.mp hT₂ h)
          have := congrArg (fun S => S.erase p) heq
          simpa [erase_insert hp1, erase_insert hp2] using this)]
        have hsecond : ∑ T ∈ ps.toFinset.powerset,
            (-1 : ℝ) ^ (insert p T).card * F (∑ q ∈ insert p T, logBase x q) =
            -(∑ T ∈ ps.toFinset.powerset,
              (-1 : ℝ) ^ T.card * F ((∑ q ∈ T, logBase x q) + logBase x p)) := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun T hT => ?_
          have hpT : p ∉ T := fun h => hp_not_fin (mem_powerset.mp hT h)
          rw [card_insert_of_notMem hpT, sum_insert hpT, pow_succ]
          ring_nf
        rw [hsecond]
        ring
      · rw [Finset.disjoint_left]
        intro T hT₁ hT₂
        rcases mem_image.mp hT₂ with ⟨T', _, rfl⟩
        exact hp_not_fin (mem_powerset.mp hT₁ (mem_insert_self p T'))
    rw [hsplit, ih F hps_nodup hps_P, ih (fun t => F (t + logBase x p)) hps_nodup hps_P]
    simp only [List.map_cons, List.length_cons, iterDiffOp_cons, pow_succ]
    have hdiff_eq : diffOp (logBase x p) F =
        (fun t => F (t + logBase x p)) - F := rfl
    rw [hdiff_eq, iterDiffOp_sub]
    ring

/-- Finset version of `smoothWeight_list_prod_primes_eq_iterDiffOp`. -/
theorem smoothWeight_prod_primes_eq_iterDiffOp (F : ℝ → ℝ) (x : ℝ)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    smoothWeight F x (∏ p ∈ P, p) =
      (-1 : ℝ) ^ P.card * iterDiffOp (P.toList.map (logBase x)) F 0 := by
  have hprod : P.toList.prod = ∏ p ∈ P, p := Finset.prod_toList P
  have hlen : P.toList.length = P.card := Finset.length_toList P
  rw [← hprod, ← hlen]
  exact smoothWeight_list_prod_primes_eq_iterDiffOp F x P.toList P.nodup_toList
    (fun p hp => hP p (Finset.mem_toList.mp hp))

/-! ### 4. Quadratic sieve weights `ν` -/

/-- The Polymath8b quadratic sieve weight
`ν(n) = (∑_{j} c_j ∏_{i=1}^k smoothWeight(f_{j,i}, x, n + h_i))²`. -/
noncomputable def sieveNu {J k : ℕ} (c : Fin J → ℝ) (f : Fin J → Fin k → ℝ → ℝ)
    (h : Fin k → ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (∑ j : Fin J, c j * ∏ i : Fin k, smoothWeight (f j i) x (n + h i)) ^ 2

lemma sieveNu_nonneg {J k : ℕ} (c : Fin J → ℝ) (f : Fin J → Fin k → ℝ → ℝ)
    (h : Fin k → ℕ) (x : ℝ) (n : ℕ) :
    0 ≤ sieveNu c f h x n :=
  sq_nonneg _

/-- Expansion of `sieveNu` as a double sum over `j, j' : Fin J`. -/
theorem sieveNu_expand {J k : ℕ} (c : Fin J → ℝ) (f : Fin J → Fin k → ℝ → ℝ)
    (h : Fin k → ℕ) (x : ℝ) (n : ℕ) :
    sieveNu c f h x n =
      ∑ j : Fin J, ∑ j' : Fin J,
        c j * c j' * ∏ i : Fin k,
          smoothWeight (f j i) x (n + h i) * smoothWeight (f j' i) x (n + h i) := by
  unfold sieveNu
  rw [sq, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j' _ => ?_
  rw [prod_mul_distrib]
  ring

/-- Algebraic lower bound `(x₁ + x₂)² ≥ x₁² + 2 x₁ x₂` for `sieveNu`, splitting the
index set `Fin J` along a subset `J₁ : Finset (Fin J)`. -/
theorem sieveNu_split_lower {J k : ℕ} (c : Fin J → ℝ) (f : Fin J → Fin k → ℝ → ℝ)
    (h : Fin k → ℕ) (x : ℝ) (n : ℕ) (J₁ : Finset (Fin J)) :
    ∑ j : Fin J, ∑ j' ∈ J₁,
        (if j ∈ J₁ then (1 : ℝ) else 2) * c j * c j' *
          ∏ i : Fin k, smoothWeight (f j i) x (n + h i) * smoothWeight (f j' i) x (n + h i) ≤
      sieveNu c f h x n := by
  set a : Fin J → ℝ := fun j => c j * ∏ i : Fin k, smoothWeight (f j i) x (n + h i)
  set x₁ : ℝ := ∑ j ∈ J₁, a j
  set x₂ : ℝ := ∑ j ∈ J₁ᶜ, a j
  have hsum : ∑ j : Fin J, a j = x₁ + x₂ := by
    change ∑ j ∈ univ, a j = (∑ j ∈ J₁, a j) + ∑ j ∈ J₁ᶜ, a j
    rw [← sum_union disjoint_compl_right, union_compl]
  have hnu : sieveNu c f h x n = (x₁ + x₂) ^ 2 := by
    change (∑ j : Fin J, a j) ^ 2 = (x₁ + x₂) ^ 2
    rw [hsum]
  have hterm : ∀ j j' : Fin J,
      c j * c j' *
        ∏ i : Fin k, smoothWeight (f j i) x (n + h i) * smoothWeight (f j' i) x (n + h i) =
      a j * a j' := by
    intro j j'
    simp only [a]
    rw [prod_mul_distrib]
    ring
  have hlhs : ∑ j : Fin J, ∑ j' ∈ J₁,
        (if j ∈ J₁ then (1 : ℝ) else 2) * c j * c j' *
          ∏ i : Fin k, smoothWeight (f j i) x (n + h i) * smoothWeight (f j' i) x (n + h i) =
      x₁ ^ 2 + 2 * x₁ * x₂ := by
    have hrw : ∑ j : Fin J, ∑ j' ∈ J₁,
          (if j ∈ J₁ then (1 : ℝ) else 2) * c j * c j' *
            ∏ i : Fin k, smoothWeight (f j i) x (n + h i) * smoothWeight (f j' i) x (n + h i) =
        ∑ j : Fin J, (if j ∈ J₁ then (1 : ℝ) else 2) * (a j * x₁) := by
      refine sum_congr rfl fun j _ => ?_
      have hinner : ∑ j' ∈ J₁,
            (if j ∈ J₁ then (1 : ℝ) else 2) * c j * c j' *
              ∏ i : Fin k, smoothWeight (f j i) x (n + h i) * smoothWeight (f j' i) x (n + h i) =
          ∑ j' ∈ J₁, (if j ∈ J₁ then (1 : ℝ) else 2) * a j * a j' := by
        refine sum_congr rfl fun j' _ => ?_
        have := hterm j j'
        calc (if j ∈ J₁ then (1 : ℝ) else 2) * c j * c j' *
                ∏ i : Fin k, smoothWeight (f j i) x (n + h i) * smoothWeight (f j' i) x (n + h i)
            = (if j ∈ J₁ then (1 : ℝ) else 2) *
                (c j * c j' *
                  ∏ i : Fin k, smoothWeight (f j i) x (n + h i) *
                    smoothWeight (f j' i) x (n + h i)) := by ring
          _ = (if j ∈ J₁ then (1 : ℝ) else 2) * (a j * a j') := by rw [this]
          _ = (if j ∈ J₁ then (1 : ℝ) else 2) * a j * a j' := by ring
      rw [hinner, ← mul_sum]
      change (if j ∈ J₁ then (1 : ℝ) else 2) * a j * x₁ = _
      ring
    rw [hrw]
    change ∑ j ∈ univ, (if j ∈ J₁ then (1 : ℝ) else 2) * (a j * x₁) = x₁ ^ 2 + 2 * x₁ * x₂
    rw [show (univ : Finset (Fin J)) = J₁ ∪ J₁ᶜ from (union_compl J₁).symm,
        sum_union disjoint_compl_right]
    have h1 : ∑ j ∈ J₁, (if j ∈ J₁ then (1 : ℝ) else 2) * (a j * x₁) = x₁ ^ 2 := by
      calc ∑ j ∈ J₁, (if j ∈ J₁ then (1 : ℝ) else 2) * (a j * x₁)
          = ∑ j ∈ J₁, a j * x₁ := sum_congr rfl fun j hj => by simp [hj]
        _ = (∑ j ∈ J₁, a j) * x₁ := (sum_mul _ _ _).symm
        _ = x₁ ^ 2 := by rw [sq]
    have h2 : ∑ j ∈ J₁ᶜ, (if j ∈ J₁ then (1 : ℝ) else 2) * (a j * x₁) = 2 * x₁ * x₂ := by
      calc ∑ j ∈ J₁ᶜ, (if j ∈ J₁ then (1 : ℝ) else 2) * (a j * x₁)
          = ∑ j ∈ J₁ᶜ, 2 * (a j * x₁) :=
            sum_congr rfl fun j hj => by simp [mem_compl.mp hj]
        _ = 2 * (∑ j ∈ J₁ᶜ, a j) * x₁ := by
            rw [← mul_sum, ← sum_mul]; ring
        _ = 2 * x₁ * x₂ := by ring
    rw [h1, h2]
  rw [hlhs, hnu]
  nlinarith [sq_nonneg x₂]

end GEHPrimeGaps.Sieve
