/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces3
public import GEHPrimeGaps.Arithmetic.DivisorBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Siegel–Walfisz for `θ` from the Bombieri–Vinogradov theorem

`siegelWalfiszTheta_of_BV` deduces `SiegelWalfiszTheta` from `BombieriVinogradovStatement`.

One term of the Bombieri–Vinogradov sum gives a bound for a single modulus `q ≤ t^(2/5)`.
Discrete summation by parts turns it into a bound for `θ`, with the trivial bound for
`n ≤ ⌊max (q ^ (5 / 2)) 2⌋₊`. Moduli `q > y^(2/5)` are treated by trivial bounds.

Note: `siegelWalfiszTheta_of_BV` is not used by `AsymptoticsProof.lean` or `Solution.lean`
(which prove `SiegelWalfiszTheta` unconditionally from character-form Siegel–Walfisz in
`SiegelWalfiszFromCharacters.lean`, importing only elementary helpers from this file).
-/

@[expose] public section

open Finset

namespace GEHPrimeGaps

namespace SiegelWalfiszProof

/-- The number of primes `≤ n` in the class of `a` mod `q`. -/
noncomputable def cnt (q a n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, if m.Prime ∧ m % q = a % q then (1 : ℝ) else 0

/-- The number of primes `≤ n`. -/
noncomputable def pc (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, if m.Prime then (1 : ℝ) else 0

/-- The jump of `dsc q a` at `m`. -/
noncomputable def wt (q a m : ℕ) : ℝ :=
  (if m.Prime ∧ m % q = a % q then (1 : ℝ) else 0) -
    (if m.Prime then (1 : ℝ) else 0) / q.totient

/-- `π(n; q, a) - π(n) / φ(q)`. -/
noncomputable def dsc (q a n : ℕ) : ℝ := cnt q a n - pc n / q.totient

lemma sum_wt (q a n : ℕ) : ∑ m ∈ Icc 1 n, wt q a m = dsc q a n := by
  simp only [wt, dsc, cnt, pc, Finset.sum_sub_distrib, Finset.sum_div]

/-- Discrete summation by parts. -/
lemma sum_mul_eq_sub_sum (w f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Icc 1 (N + 1), w m * f m =
      (∑ m ∈ Icc 1 (N + 1), w m) * f (N + 1) -
        ∑ n ∈ Icc 1 N, (∑ m ∈ Icc 1 n, w m) * (f (n + 1) - f n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : (1 : ℕ) ≤ N + 1 + 1 := by omega
    have h2 : (1 : ℕ) ≤ N + 1 := by omega
    rw [Finset.sum_Icc_succ_top h1 (fun m => w m * f m), ih,
      Finset.sum_Icc_succ_top h1 w,
      Finset.sum_Icc_succ_top h2 (fun n => (∑ m ∈ Icc 1 n, w m) * (f (n + 1) - f n))]
    ring

lemma theta_diff_eq (q a N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), chebyshevTheta n) -
        (1 / (q.totient : ℝ)) * ∑ n ∈ Finset.Icc 1 N, chebyshevTheta n =
      ∑ m ∈ Icc 1 N, wt q a m * Real.log m := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold wt chebyshevTheta
  by_cases hp : m.Prime <;> by_cases hm : m % q = a % q <;> simp [hp, hm]; ring

lemma card_mod_le (N q a : ℕ) :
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

lemma card_mod_le_real (N q a : ℕ) :
    (((Icc 1 N).filter (fun n => n % q = a % q)).card : ℝ) ≤ (N : ℝ) / q + 1 := by
  have h2 : (((Icc 1 N).filter (fun m => m % q = a % q)).card : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_mod_le N q a
  have h3 : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
  linarith

lemma cnt_nonneg (q a n : ℕ) : 0 ≤ cnt q a n :=
  Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num

lemma pc_nonneg (n : ℕ) : 0 ≤ pc n :=
  Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num

lemma cnt_le (q a n : ℕ) : cnt q a n ≤ (n : ℝ) / q + 1 := by
  refine le_trans ?_ (card_mod_le_real n q a)
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hm : m % q = a % q
  · simp only [hm, and_true, if_true]; split_ifs <;> norm_num
  · simp [hm]

lemma pc_le (n : ℕ) : pc n ≤ n := by
  calc pc n ≤ ∑ _m ∈ Finset.Icc 1 n, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => by split_ifs <;> norm_num
    _ = n := by simp

lemma abs_dsc_le (q a n : ℕ) : |dsc q a n| ≤ (n : ℝ) / q + 1 + (n : ℝ) / q.totient := by
  have h1 := cnt_le q a n
  have h2 : pc n / q.totient ≤ (n : ℝ) / q.totient :=
    div_le_div_of_nonneg_right (pc_le n) (Nat.cast_nonneg _)
  have h3 := cnt_nonneg q a n
  have h4 : 0 ≤ pc n / q.totient := div_nonneg (pc_nonneg n) (Nat.cast_nonneg _)
  unfold dsc
  rw [abs_le]
  constructor <;> linarith

lemma primeCountingMod_eq (x : ℝ) (hx : 0 ≤ x) (q a : ℕ) :
    (primeCountingMod x q (a : ZMod q) : ℝ) = cnt q a ⌊x⌋₊ := by
  have hset : {p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧ (p : ℝ) ≤ x} =
      (((Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = a % q)) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Icc]
    rw [ZMod.natCast_eq_natCast_iff', Nat.le_floor_iff hx]
    constructor
    · rintro ⟨hp, hm, hle⟩; exact ⟨⟨hp.one_le, hle⟩, hp, hm⟩
    · rintro ⟨⟨_, hle⟩, hp, hm⟩; exact ⟨hp, hm, hle⟩
  unfold primeCountingMod cnt
  rw [hset, Set.ncard_coe_finset, Finset.sum_boole]

lemma primeCounting_eq_pc (n : ℕ) : (n.primeCounting : ℝ) = pc n := by
  induction n with
  | zero => simp [pc, Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
      Nat.count_succ, Nat.not_prime_zero]
  | succ n ih =>
    have h : (n + 1).primeCounting = n.primeCounting + if (n + 1).Prime then 1 else 0 := by
      simp only [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
      rw [Nat.count_succ _ (n + 1)]
    have h' : pc (n + 1) = pc n + if (n + 1).Prime then (1 : ℝ) else 0 := by
      unfold pc
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [h, h', ← ih]
    push_cast
    ring

/-- One term of the Bombieri–Vinogradov sum: the bound for a single modulus. -/
lemma one_modulus (hBV : BombieriVinogradovStatement) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ x ^ (2 / 5 : ℝ) →
      ∀ a : ℕ, Nat.Coprime a q → |dsc q a ⌊x⌋₊| ≤ c * x / (Real.log x) ^ B := by
  obtain ⟨c, hc, h⟩ := hBV (2 / 5) (by norm_num) B hB
  refine ⟨c, hc, fun x hx q hq hqx a ha => ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hmem : q ∈ Finset.Icc 1 ⌊x ^ (2 / 5 : ℝ)⌋₊ :=
    Finset.mem_Icc.2 ⟨hq, Nat.le_floor hqx⟩
  refine le_trans ?_ (h x hx)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun r => ⨆ u : (ZMod r)ˣ,
      |((primeCountingMod x r u : ℝ) - (⌊x⌋₊.primeCounting : ℝ) / r.totient : ℝ)|)
    (fun r _ => Real.iSup_nonneg fun _ => abs_nonneg _) hmem)
  refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) (ZMod.unitOfCoprime a ha))
  rw [ZMod.coe_unitOfCoprime, primeCountingMod_eq x (by linarith), primeCounting_eq_pc]
  exact le_of_eq rfl

lemma log_rpow_le (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) (y : ℝ) (hy : 1 ≤ y) :
    (Real.log y) ^ B ≤ (B / δ) ^ B * y ^ δ := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have h1 : Real.log y ≤ y ^ (δ / B) / (δ / B) :=
    Real.log_le_rpow_div hy0 (div_pos hδ hB)
  have h2 := Real.rpow_le_rpow (Real.log_nonneg hy) h1 hB.le
  refine h2.trans_eq ?_
  rw [Real.div_rpow (Real.rpow_nonneg hy0 _) (div_pos hδ hB).le, ← Real.rpow_mul hy0,
    div_mul_cancel₀ δ hB.ne', ← inv_div δ B, Real.inv_rpow (div_pos hδ hB).le, div_eq_inv_mul]

/-- A power of `log y` is absorbed by a power saving in `y`. -/
lemma absorb (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (y : ℝ) (hy : 3 ≤ y) :
    y ^ (1 - δ) * Real.log y ≤ ((A + 1) / δ) ^ (A + 1) * (y * Real.log y ^ (-A)) := by
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hy0 : 0 < y := by linarith
  have h := log_rpow_le (A + 1) δ (by linarith) hδ y (by linarith)
  have h2 : Real.log y ^ (A + 1) * Real.log y ^ (-A) = Real.log y := by
    rw [← Real.rpow_add hL, show A + 1 + -A = 1 by ring, Real.rpow_one]
  have h3 : y ^ (1 - δ) * y ^ δ = y := by
    rw [← Real.rpow_add hy0, show 1 - δ + δ = 1 by ring, Real.rpow_one]
  calc y ^ (1 - δ) * Real.log y
      = y ^ (1 - δ) * (Real.log y ^ (A + 1) * Real.log y ^ (-A)) := by rw [h2]
    _ ≤ y ^ (1 - δ) * (((A + 1) / δ) ^ (A + 1) * y ^ δ * Real.log y ^ (-A)) := by
        gcongr
    _ = ((A + 1) / δ) ^ (A + 1) * ((y ^ (1 - δ) * y ^ δ) * Real.log y ^ (-A)) := by ring
    _ = _ := by rw [h3]

lemma one_le_log_of_three_le {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma sum_log_rpow_le (A : ℝ) (hA : 1 ≤ A) (y : ℝ) (hy : 3 ≤ y) :
    ∑ n ∈ Icc 3 ⌊y⌋₊, Real.log n ^ (-A) ≤
      Real.sqrt y + 2 ^ A * (y * Real.log y ^ (-A)) := by
  have hy0 : 0 < y := by linarith
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hterm : ∀ n ∈ Icc 3 ⌊y⌋₊, Real.log n ^ (-A) ≤
      (if (n : ℝ) ≤ Real.sqrt y then (1 : ℝ) else 0) + 2 ^ A * Real.log y ^ (-A) := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    have hpos : 0 ≤ (2 : ℝ) ^ A * Real.log y ^ (-A) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _)
    split_ifs with h
    · have h1 : Real.log n ^ (-A) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_log_of_three_le hn3) (by linarith)
      linarith
    · have h0 : Real.sqrt y < n := lt_of_not_ge h
      have h1 : Real.log y / 2 ≤ Real.log n := by
        have := Real.log_le_log (Real.sqrt_pos.2 hy0) h0.le
        rwa [Real.log_sqrt hy0.le] at this
      have h2 : Real.log n ^ (-A) ≤ (Real.log y / 2) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      have h3 : (Real.log y / 2) ^ (-A) = 2 ^ A * Real.log y ^ (-A) := by
        rw [Real.div_rpow hL.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_boole]
    have hsub : (Icc 3 ⌊y⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt y) ⊆
        Icc 1 ⌊Real.sqrt y⌋₊ := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_Icc.2 ⟨by omega, Nat.le_floor hn.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    calc (((Icc 3 ⌊y⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt y)).card : ℝ)
        ≤ (⌊Real.sqrt y⌋₊ : ℝ) := by exact_mod_cast hcard
      _ ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg _)
  · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have h : ((⌊y⌋₊ + 1 - 3 : ℕ) : ℝ) ≤ y := by
      calc ((⌊y⌋₊ + 1 - 3 : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
            exact_mod_cast (by omega : ⌊y⌋₊ + 1 - 3 ≤ ⌊y⌋₊)
        _ ≤ y := Nat.floor_le hy0.le
    calc ((⌊y⌋₊ + 1 - 3 : ℕ) : ℝ) * (2 ^ A * Real.log y ^ (-A))
        ≤ y * (2 ^ A * Real.log y ^ (-A)) :=
          mul_le_mul_of_nonneg_right h
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _))
      _ = _ := by ring

/-- Large moduli: trivial bounds. -/
lemma large_modulus (y : ℝ) (hy : 3 ≤ y) (q : ℕ) (hq : 1 ≤ q) (hqy : y ^ (2 / 5 : ℝ) < q)
    (a : ℕ) :
    |(∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q), chebyshevTheta n) -
        (1 / (q.totient : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, chebyshevTheta n| ≤
      8 * (y ^ (4 / 5 : ℝ) * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hL : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hθ : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊, chebyshevTheta n ≤ Real.log y := fun n hn =>
    chebyshevTheta_le_log hy1
      ((Nat.le_floor_iff hy0.le).1 (Finset.mem_Icc.1 hn).2)
  have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
  -- the class sum
  have h1 : ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q), chebyshevTheta n ≤
      2 * (y ^ (4 / 5 : ℝ) * Real.log y) := by
    have hs := Finset.sum_le_card_nsmul
      ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q)) chebyshevTheta (Real.log y)
      (fun n hn => hθ n (Finset.mem_filter.1 hn).1)
    rw [nsmul_eq_mul] at hs
    have hc := card_mod_le_real ⌊y⌋₊ q a
    have hyq : (⌊y⌋₊ : ℝ) / q ≤ y ^ (3 / 5 : ℝ) := by
      rw [div_le_iff₀ hq0]
      calc (⌊y⌋₊ : ℝ) ≤ y := hfl
        _ = y ^ (3 / 5 : ℝ) * y ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_add hy0]; norm_num
        _ ≤ y ^ (3 / 5 : ℝ) * q :=
            mul_le_mul_of_nonneg_left hqy.le (Real.rpow_nonneg hy0.le _)
    have h35 : 1 ≤ y ^ (3 / 5 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
    have h45 : y ^ (3 / 5 : ℝ) ≤ y ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
    refine hs.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  -- the average
  have h2 : (1 / (q.totient : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, chebyshevTheta n ≤
      6 * (y ^ (4 / 5 : ℝ) * Real.log y) := by
    have hs := Finset.sum_le_card_nsmul (Finset.Icc 1 ⌊y⌋₊) chebyshevTheta (Real.log y) hθ
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hs
    have hs' : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, chebyshevTheta n ≤ y * Real.log y :=
      hs.trans (mul_le_mul_of_nonneg_right hfl hL)
    have hsq1 : 1 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    have hsq2 : y ^ (1 / 5 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hy0.le _) hqy.le
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul hy0.le] at this
      norm_num at this ⊢
      exact this
    have hmul : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) = q := by
      rw [← Real.rpow_add hq0]; norm_num
    have hlog : Real.log q ≤ (q : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div hq0.le (by norm_num)
    have hratio : (q : ℝ) / q.totient ≤ 6 * (q : ℝ) ^ (1 / 2 : ℝ) := by
      refine (nat_div_totient_le hq).trans ?_
      linarith
    have hinv : y ^ (1 / 5 : ℝ) ≤ 6 * q.totient := by
      rw [div_le_iff₀ hφ] at hratio
      have : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤
          (q : ℝ) ^ (1 / 2 : ℝ) * (6 * q.totient) := by
        rw [hmul]; linarith
      exact hsq2.trans (le_of_mul_le_mul_left this (by linarith))
    have hy45 : y ≤ y ^ (4 / 5 : ℝ) * (6 * q.totient) := by
      calc y = y ^ (4 / 5 : ℝ) * y ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_add hy0]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hy0.le _)
    rw [one_div_mul_eq_div, div_le_iff₀ hφ]
    refine hs'.trans ?_
    calc y * Real.log y ≤ (y ^ (4 / 5 : ℝ) * (6 * q.totient)) * Real.log y :=
          mul_le_mul_of_nonneg_right hy45 hL
      _ = _ := by ring
  have h3 : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q), chebyshevTheta n :=
    Finset.sum_nonneg fun n _ => chebyshevTheta_nonneg n
  have h4 : 0 ≤ (1 / (q.totient : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, chebyshevTheta n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => chebyshevTheta_nonneg n)
  rw [abs_le]
  constructor <;> linarith

/-- Small moduli: summation by parts. Here `c` is the constant of `one_modulus` at exponent
`A + 1`. -/
lemma small_modulus (A : ℝ) (hA : 1 ≤ A) (c : ℝ) (hc : 0 < c)
    (h1m : ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ x ^ (2 / 5 : ℝ) →
      ∀ a : ℕ, Nat.Coprime a q → |dsc q a ⌊x⌋₊| ≤ c * x / (Real.log x) ^ (A + 1))
    (y : ℝ) (hy : 3 ≤ y) (q : ℕ) (hq : 1 ≤ q) (hqy : (q : ℝ) ≤ y ^ (2 / 5 : ℝ))
    (a : ℕ) (ha : Nat.Coprime a q) :
    |(∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q), chebyshevTheta n) -
        (1 / (q.totient : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, chebyshevTheta n| ≤
      c * (1 + 2 ^ A) * (y * Real.log y ^ (-A)) +
        (13 + c) * (y ^ (3 / 5 : ℝ) * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hL1 : 1 ≤ Real.log y := one_le_log_of_three_le hy
  have hL : 0 < Real.log y := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
  have hN3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  obtain ⟨N, hN⟩ : ∃ N, ⌊y⌋₊ = N + 1 := ⟨⌊y⌋₊ - 1, by omega⟩
  set M : ℕ := ⌊max ((q : ℝ) ^ (5 / 2 : ℝ)) 2⌋₊ with hM
  -- summation by parts
  rw [theta_diff_eq, hN, sum_mul_eq_sub_sum (wt q a) (fun n => Real.log n)]
  simp only [sum_wt]
  -- the main term
  have hmain : |dsc q a (N + 1) * Real.log ((N + 1 : ℕ) : ℝ)| ≤
      c * (y * Real.log y ^ (-A)) := by
    have h := h1m y hy q hq hqy a ha
    rw [hN] at h
    have hlogN0 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hlogN : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log y := by
      rw [← hN]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊y⌋₊)) hfl
    rw [abs_mul, abs_of_nonneg hlogN0]
    refine (mul_le_mul h hlogN hlogN0
      (div_nonneg (mul_nonneg hc.le hy0.le) (Real.rpow_nonneg hL.le _))).trans_eq ?_
    rw [Real.rpow_add hL, Real.rpow_one, Real.rpow_neg hL.le]
    have : Real.log y ^ A ≠ 0 := (Real.rpow_pos_of_pos hL A).ne'
    field_simp
  -- the terms of the sum
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      |dsc q a n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))| ≤
        (if n ≤ M then 1 / (q : ℝ) + 1 / q.totient + 1 / n else 0) +
          c * (if 3 ≤ n then Real.log n ^ (-A) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hd0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
      sub_nonneg.2 (Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ n))
    have hd1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / n := by
      have h := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n by positivity)
      rw [Real.log_div (by positivity) hn0.ne'] at h
      refine h.trans_eq ?_
      push_cast
      field_simp
      ring
    have hb : |dsc q a n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))| ≤
        |dsc q a n| / n := by
      rw [abs_mul, abs_of_nonneg hd0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
    have hsecond : 0 ≤ c * (if 3 ≤ n then Real.log n ^ (-A) else 0) := by
      refine mul_nonneg hc.le ?_
      split_ifs
      · exact Real.rpow_nonneg (Real.log_natCast_nonneg _) _
      · exact le_rfl
    by_cases hnM : n ≤ M
    · rw [if_pos hnM]
      have h : |dsc q a n| / n ≤ 1 / (q : ℝ) + 1 / q.totient + 1 / n := by
        rw [div_le_iff₀ hn0]
        refine (abs_dsc_le q a n).trans_eq ?_
        field_simp
        ring
      linarith
    · rw [if_neg hnM, zero_add]
      have hlt : max ((q : ℝ) ^ (5 / 2 : ℝ)) 2 < n :=
        (Nat.floor_lt (le_max_of_le_right (by norm_num))).1 (not_le.1 hnM)
      have h2n : (2 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hlt
      have h3n : 3 ≤ n := by
        have : 2 < n := by exact_mod_cast h2n
        omega
      have h3n' : (3 : ℝ) ≤ n := by exact_mod_cast h3n
      have hqn : (q : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg hq0.le _)
          (lt_of_le_of_lt (le_max_left _ _) hlt).le (by norm_num : (0 : ℝ) ≤ 2 / 5)
        rw [← Real.rpow_mul hq0.le] at h
        norm_num at h ⊢
        exact h
      have h := h1m n h3n' q hq hqn a ha
      rw [Nat.floor_natCast] at h
      have hl1 : 1 ≤ Real.log n := one_le_log_of_three_le h3n'
      have hl0 : 0 < Real.log n := by linarith
      rw [if_pos h3n]
      refine hb.trans ?_
      rw [div_le_iff₀ hn0]
      refine h.trans ?_
      rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hc.le hn0.le) (Real.rpow_pos_of_pos hl0 _)
        (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith))
  -- the trivial range
  have hMle : (M : ℝ) ≤ 2 * (q : ℝ) ^ (5 / 2 : ℝ) := by
    have h1 : 1 ≤ (q : ℝ) ^ (5 / 2 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    refine (Nat.floor_le (le_max_of_le_right (by norm_num))).trans (max_le ?_ ?_) <;> linarith
  have hM2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast le_max_right _ _)
  have h35 : 1 ≤ y ^ (3 / 5 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
  have hq32 : (q : ℝ) ^ (3 / 2 : ℝ) ≤ y ^ (3 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow hq0.le hqy (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul hy0.le] at h
    norm_num at h ⊢
    exact h
  have hq52 : (q : ℝ) ^ (5 / 2 : ℝ) = (q : ℝ) ^ (3 / 2 : ℝ) * q := by
    conv_rhs => arg 2; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq0]; norm_num
  have hlogq : Real.log q ≤ 2 / 5 * Real.log y := by
    have h := Real.log_le_log hq0 hqy
    rwa [Real.log_rpow hy0] at h
  have hsum1 : ∑ n ∈ Finset.Icc 1 N,
      (if n ≤ M then 1 / (q : ℝ) + 1 / q.totient + 1 / n else 0) ≤
        13 * (y ^ (3 / 5 : ℝ) * Real.log y) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N,
        (if n ≤ M then 1 / (q : ℝ) + 1 / q.totient + 1 / n else 0) ≤
        ∑ n ∈ Finset.Icc 1 M, (1 / (q : ℝ) + 1 / q.totient + 1 / n) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => by positivity)
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_Icc.2 ⟨hn.1.1, hn.2⟩
    have h2 : ∑ n ∈ Finset.Icc 1 M, (1 / (q : ℝ) + 1 / q.totient + 1 / n) =
        (M : ℝ) / q + (M : ℝ) / q.totient + ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / n := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
      ring
    have h3 := harmonic_sum_le (show 1 ≤ M by omega)
    have h4 : (M : ℝ) / q ≤ 2 * y ^ (3 / 5 : ℝ) := by
      rw [div_le_iff₀ hq0]
      refine hMle.trans ?_
      rw [hq52, ← mul_assoc]
      gcongr
    have h5 : (M : ℝ) / q.totient ≤ 4 * y ^ (3 / 5 : ℝ) * (1 + Real.log y) := by
      have hr := nat_div_totient_le hq
      have hr' : (q : ℝ) / q.totient ≤ 2 * (1 + Real.log y) := by
        refine hr.trans ?_
        linarith [Real.log_natCast_nonneg q]
      calc (M : ℝ) / q.totient
          ≤ 2 * (q : ℝ) ^ (5 / 2 : ℝ) / q.totient := div_le_div_of_nonneg_right hMle hφ.le
        _ = 2 * (q : ℝ) ^ (3 / 2 : ℝ) * ((q : ℝ) / q.totient) := by rw [hq52]; ring
        _ ≤ 2 * y ^ (3 / 5 : ℝ) * (2 * (1 + Real.log y)) :=
            mul_le_mul (by linarith) hr' (by positivity) (by positivity)
        _ = _ := by ring
    have h6 : Real.log M ≤ 1 + Real.log y := by
      have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hMle
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hq0 _).ne', Real.log_rpow hq0] at h
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      linarith
    have h7 : y ^ (3 / 5 : ℝ) ≤ y ^ (3 / 5 : ℝ) * Real.log y :=
      le_mul_of_one_le_right (by positivity) hL1
    have h8 : Real.log y ≤ y ^ (3 / 5 : ℝ) * Real.log y :=
      le_mul_of_one_le_left hL.le h35
    have h9 : 1 ≤ y ^ (3 / 5 : ℝ) * Real.log y := h35.trans h7
    have h10 : 4 * y ^ (3 / 5 : ℝ) * (1 + Real.log y) ≤
        8 * (y ^ (3 / 5 : ℝ) * Real.log y) := by
      nlinarith
    linarith
  -- the Bombieri-Vinogradov range
  have hsum2 : ∑ n ∈ Finset.Icc 1 N, (if 3 ≤ n then Real.log n ^ (-A) else 0) ≤
      y ^ (3 / 5 : ℝ) * Real.log y + 2 ^ A * (y * Real.log y ^ (-A)) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (if 3 ≤ n then Real.log n ^ (-A) else 0) ≤
        ∑ n ∈ Finset.Icc 3 ⌊y⌋₊, Real.log n ^ (-A) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
        (fun n _ _ => Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_Icc.2 ⟨hn.2, by omega⟩
    have h2 := sum_log_rpow_le A hA y hy
    have h3 : Real.sqrt y ≤ y ^ (3 / 5 : ℝ) * Real.log y := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) hL1)
    linarith
  -- assembly
  have hsum := (Finset.abs_sum_le_sum_abs
    (fun n => dsc q a n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)))
    (Finset.Icc 1 N)).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsum2' := mul_le_mul_of_nonneg_left hsum2 hc.le
  refine (abs_sub _ _).trans ?_
  linarith

end SiegelWalfiszProof

open SiegelWalfiszProof in
/-- The Siegel–Walfisz theorem for `θ` follows from the Bombieri–Vinogradov theorem. -/
theorem siegelWalfiszTheta_of_BV (hBV : BombieriVinogradovStatement) : SiegelWalfiszTheta := by
  intro A hA
  obtain ⟨c, hc, h1m⟩ := one_modulus hBV (A + 1) (by linarith)
  set K : ℝ := ((A + 1) / (1 / 5)) ^ (A + 1) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos (div_pos (by linarith) (by norm_num)) _
  refine ⟨c * (1 + 2 ^ A) + (21 + c) * K, ?_, fun y hy q hq a ha => ?_⟩
  · have : (0 : ℝ) < 2 ^ A := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  set R : ℝ := y * Real.log y ^ (-A) with hR
  have hR0 : 0 ≤ R := mul_nonneg hy0.le (Real.rpow_nonneg hL.le _)
  have habs : y ^ (4 / 5 : ℝ) * Real.log y ≤ K * R := by
    have h := absorb A (1 / 5) (by linarith) (by norm_num) y hy
    rwa [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at h
  have h35 : y ^ (3 / 5 : ℝ) * Real.log y ≤ K * R :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)) hL.le).trans habs
  have hmain : 0 ≤ c * (1 + 2 ^ A) * R := by
    have : (0 : ℝ) < 2 ^ A := Real.rpow_pos_of_pos (by norm_num) _
    exact mul_nonneg (mul_nonneg hc.le (by linarith)) hR0
  have hKR : 0 ≤ K * R := mul_nonneg hK0.le hR0
  have hcKR : 0 ≤ c * (K * R) := mul_nonneg hc.le hKR
  rw [show (c * (1 + 2 ^ A) + (21 + c) * K) * y * Real.log y ^ (-A) =
    c * (1 + 2 ^ A) * R + (21 + c) * (K * R) by rw [hR]; ring]
  rcases le_or_gt (q : ℝ) (y ^ (2 / 5 : ℝ)) with hqy | hqy
  · have h := small_modulus A hA c hc h1m y hy q hq hqy a ha
    rw [← hR] at h
    have h2 : (13 + c) * (y ^ (3 / 5 : ℝ) * Real.log y) ≤ (13 + c) * (K * R) :=
      mul_le_mul_of_nonneg_left h35 (by linarith)
    linarith
  · have h := large_modulus y hy q hq hqy a
    linarith

end GEHPrimeGaps
