/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces4
public import GEHPrimeGaps.Sieve.SiegelWalfiszProof
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Siegel–Walfisz for `θ` from the Siegel–Walfisz theorem for characters

`siegelWalfiszTheta_of_characters` deduces `SiegelWalfiszTheta` from `CharacterSiegelWalfisz`.

For `q ≤ (log x)^(A+2)`, orthogonality of Dirichlet characters expresses `ψ(x; q, a)` through the
character sums; the principal character gives the main term and the others are bounded by the
hypothesis. Passing from `Λ` to `θ` costs `O(√x log x)`. Larger moduli are treated by trivial
bounds.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace GEHPrimeGaps

namespace SiegelWalfiszFromCharacters

/-- `ψ(x; q, a)`. -/
noncomputable def psiMod (q a x : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), Λ n

/-- `ψ(x)` restricted to `n` coprime to `q`. -/
noncomputable def psiCop (q x : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 x).filter (fun n => Nat.Coprime n q), Λ n

lemma sum_vonMangoldt_eq (x : ℕ) : ∑ n ∈ Icc 1 x, Λ n = Chebyshev.psi x := by
  rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

lemma sum_chebyshevTheta_eq (x : ℕ) :
    ∑ n ∈ Icc 1 x, chebyshevTheta n = Chebyshev.theta x := by
  rw [Chebyshev.theta, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc, zero_add,
    Finset.sum_filter]
  rfl

lemma chebyshevTheta_le_vonMangoldt (n : ℕ) : chebyshevTheta n ≤ Λ n := by
  unfold chebyshevTheta
  split_ifs with hp
  · exact (ArithmeticFunction.vonMangoldt_apply_prime hp).ge
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- Orthogonality: `φ(q) ψ(x; q, a) = ∑_χ χ(a)⁻¹ ∑_{n ≤ x} Λ(n) χ(n)`. -/
lemma totient_mul_psiMod (q a x : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    (q.totient : ℂ) * (psiMod q a x : ℂ) =
      ∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q))⁻¹ * ∑ n ∈ Icc 1 x, (Λ n : ℂ) * χ (n : ZMod q) := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hswap : ∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q))⁻¹ * ∑ n ∈ Icc 1 x, (Λ n : ℂ) * χ (n : ZMod q) =
      ∑ n ∈ Icc 1 x, (Λ n : ℂ) *
        ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q))⁻¹ * χ (n : ZMod q) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun χ _ => by ring
  rw [hswap, psiMod, Finset.sum_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  have hiff : (a : ZMod q) = (n : ZMod q) ↔ n % q = a % q := by
    rw [ZMod.natCast_eq_natCast_iff', eq_comm]
  by_cases hn : n % q = a % q
  · rw [if_pos hn, if_pos (hiff.2 hn), mul_comm]
  · rw [if_neg hn, if_neg (mt hiff.1 hn), Complex.ofReal_zero, mul_zero, mul_zero]

/-- The principal character sum is `ψ` restricted to integers coprime to `q`. -/
lemma sum_principal (q x : ℕ) :
    ∑ n ∈ Icc 1 x, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q) = (psiCop q x : ℂ) := by
  rw [psiCop, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : Nat.Coprime n q
  · rw [if_pos hn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 hn), mul_one]
  · rw [if_neg hn, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).1 hn), mul_zero,
      Complex.ofReal_zero]

/-- The non-principal characters control `ψ(x; q, a) - ψ_{(q)}(x) / φ(q)`. -/
lemma abs_psiMod_sub_le (q a x : ℕ) [NeZero q] (ha : Nat.Coprime a q) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 x, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤ B) :
    |psiMod q a x - psiCop q x / q.totient| ≤ B := by
  classical
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hinv : IsUnit ((a : ZMod q))⁻¹ :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hu)
  set S : DirichletCharacter ℂ q → ℂ :=
    fun χ => ∑ n ∈ Icc 1 x, (Λ n : ℂ) * χ (n : ZMod q) with hS
  have h1 : (q.totient : ℂ) * (psiMod q a x : ℂ) - (psiCop q x : ℂ) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ ((a : ZMod q))⁻¹ * S χ := by
    rw [totient_mul_psiMod q a x ha,
      ← Finset.sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)),
      MulChar.one_apply hinv, one_mul, sum_principal, add_sub_cancel_right]
  have hcard : (((univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) ≤ q.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at h
    exact_mod_cast (Finset.card_erase_le).trans h.le
  have h2 : ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      χ ((a : ZMod q))⁻¹ * S χ‖ ≤ q.totient * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B fun χ hχ => ?_).trans ?_
    · rw [norm_mul]
      refine (mul_le_mul (DirichletCharacter.norm_le_one χ _) (hB χ (Finset.ne_of_mem_erase hχ))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hB0
  rw [← h1] at h2
  have h3 : |(q.totient : ℝ) * psiMod q a x - psiCop q x| ≤ q.totient * B := by
    have : ((((q.totient : ℝ) * psiMod q a x - psiCop q x : ℝ)) : ℂ) =
        (q.totient : ℂ) * (psiMod q a x : ℂ) - (psiCop q x : ℂ) := by
      push_cast
      ring
    rw [← this, Complex.norm_real, Real.norm_eq_abs] at h2
    exact h2
  have h4 : psiMod q a x - psiCop q x / q.totient =
      ((q.totient : ℝ) * psiMod q a x - psiCop q x) / q.totient := by
    field_simp
  rw [h4, abs_div, abs_of_pos hφ, div_le_iff₀ hφ, mul_comm B]
  exact h3

/-- The prime powers that are not coprime to `q` contribute at most `ω(q) log x`. -/
lemma psi_sub_psiCop_le (q x : ℕ) (hq : q ≠ 0) (hx : x ≠ 0) :
    ∑ n ∈ Icc 1 x, Λ n - psiCop q x ≤ q.primeFactors.card * Real.log x := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Icc 1 x) (fun n => Nat.Coprime n q)
    (fun n => Λ n)
  have h1 : ∑ n ∈ Icc 1 x, Λ n - psiCop q x =
      ∑ n ∈ (Icc 1 x).filter (fun n => ¬ Nat.Coprime n q), Λ n := by
    unfold psiCop
    linarith
  set T : ℕ → Finset ℕ := fun p => (Icc 1 (Nat.log p x)).image (p ^ ·) with hT
  have hsub : ((Icc 1 x).filter (fun n => ¬ Nat.Coprime n q)).filter (fun n => Λ n ≠ 0) ⊆
      q.primeFactors.biUnion T := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨_, hnx⟩, hcop⟩, hΛ⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
    have hpq : p ∣ q := by
      by_contra hnd
      exact hcop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
    refine mem_biUnion.2 ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩, mem_image.2 ⟨k, ?_, rfl⟩⟩
    exact mem_Icc.2 ⟨hk, Nat.le_log_of_pow_le hp.one_lt hnx⟩
  have hdisj : (q.primeFactors : Set ℕ).PairwiseDisjoint T := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.2 fun n hn₁ hn₂ => hne ?_
    obtain ⟨k₁, hk₁, rfl⟩ := mem_image.1 hn₁
    obtain ⟨k₂, _, he⟩ := mem_image.1 hn₂
    have hP₁ := Nat.prime_of_mem_primeFactors (Finset.mem_coe.1 hp₁)
    have hP₂ := Nat.prime_of_mem_primeFactors (Finset.mem_coe.1 hp₂)
    have hk0 : k₁ ≠ 0 := by
      have := (mem_Icc.1 hk₁).1
      omega
    have hdvd : p₁ ∣ p₂ ^ k₂ := by
      rw [show p₂ ^ k₂ = p₁ ^ k₁ from he]
      exact dvd_pow_self p₁ hk0
    exact (Nat.prime_dvd_prime_iff_eq hP₁ hP₂).1 (hP₁.dvd_of_dvd_pow hdvd)
  have hinner : ∀ p ∈ q.primeFactors, ∑ n ∈ T p, Λ n ≤ Real.log x := by
    intro p hp
    have hP := Nat.prime_of_mem_primeFactors hp
    have hinj : Set.InjOn (fun k => p ^ k) (Icc 1 (Nat.log p x) : Set ℕ) :=
      fun _ _ _ _ h => Nat.pow_right_injective hP.two_le h
    have hsum : ∑ n ∈ T p, Λ n = (Nat.log p x : ℝ) * Real.log p := by
      rw [hT]
      simp only
      rw [Finset.sum_image hinj]
      have : ∀ k ∈ Icc 1 (Nat.log p x), Λ (p ^ k) = Real.log p := by
        intro k hk
        have hk0 : k ≠ 0 := by
          have := (mem_Icc.1 hk).1
          omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
          ArithmeticFunction.vonMangoldt_apply_prime hP]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
    rw [hsum, ← Real.log_pow]
    have hpos : (0 : ℝ) < (p : ℝ) ^ (Nat.log p x) := by
      have : (0 : ℝ) < p := by exact_mod_cast hP.pos
      positivity
    refine Real.log_le_log hpos ?_
    exact_mod_cast Nat.pow_log_le_self p hx
  rw [h1, ← Finset.sum_filter_ne_zero]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
  rw [Finset.sum_biUnion hdisj]
  refine (Finset.sum_le_card_nsmul _ _ _ hinner).trans_eq ?_
  rw [nsmul_eq_mul]

/-- Passing from `Λ` to `θ`. -/
lemma abs_theta_sub_le (q a x : ℕ) (hq : 1 ≤ q) :
    |(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), chebyshevTheta n) -
        (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 x, chebyshevTheta n| ≤
      |psiMod q a x - psiCop q x / q.totient| +
        (∑ n ∈ Icc 1 x, Λ n - ∑ n ∈ Icc 1 x, chebyshevTheta n) +
        (∑ n ∈ Icc 1 x, Λ n - psiCop q x) / q.totient := by
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hφ : (0 : ℝ) < q.totient := by linarith
  set θm : ℝ := ∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), chebyshevTheta n with hθm
  set θa : ℝ := ∑ n ∈ Icc 1 x, chebyshevTheta n with hθa
  set ψa : ℝ := ∑ n ∈ Icc 1 x, Λ n with hψa
  have hD1 : 0 ≤ psiMod q a x - θm := by
    rw [psiMod, hθm, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun n _ => sub_nonneg.2 (chebyshevTheta_le_vonMangoldt n)
  have hD1' : psiMod q a x - θm ≤ ψa - θa := by
    rw [psiMod, hθm, hψa, hθa, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => sub_nonneg.2 (chebyshevTheta_le_vonMangoldt n))
  have hE : 0 ≤ ψa - θa := hD1.trans hD1'
  have hD2 : 0 ≤ (ψa - θa) / q.totient := div_nonneg hE hφ.le
  have hD2' : (ψa - θa) / q.totient ≤ ψa - θa := div_le_self hE hφ1
  have hD3 : 0 ≤ (ψa - psiCop q x) / q.totient := by
    refine div_nonneg (sub_nonneg.2 ?_) hφ.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have key : θm - (1 / (q.totient : ℝ)) * θa =
      (psiMod q a x - psiCop q x / q.totient) - (psiMod q a x - θm) +
        (ψa - θa) / q.totient - (ψa - psiCop q x) / q.totient := by
    ring
  have h1 := le_abs_self (psiMod q a x - psiCop q x / q.totient)
  have h2 := neg_abs_le (psiMod q a x - psiCop q x / q.totient)
  rw [key, abs_le]
  constructor <;> linarith

/-- `exp (-κ √L)` decays faster than any power of `L`. -/
lemma exp_neg_mul_sqrt_le (κ A L : ℝ) (hκ : 0 < κ) (hA : 0 < A) (hL : 0 < L) :
    Real.exp (-(κ * Real.sqrt L)) ≤ (2 * A / κ) ^ (2 * A) * L ^ (-A) := by
  set u : ℝ := κ * Real.sqrt L with hu
  have hu0 : 0 < u := mul_pos hκ (Real.sqrt_pos.2 hL)
  have hb : 0 < 2 * A := by linarith
  have h1 : u / (2 * A) ≤ Real.exp (u / (2 * A)) := by
    have := Real.add_one_le_exp (u / (2 * A))
    linarith
  have h2 := Real.rpow_le_rpow (div_pos hu0 hb).le h1 hb.le
  rw [← Real.exp_mul, div_mul_cancel₀ u hb.ne'] at h2
  have h3 : (u / (2 * A)) ^ (2 * A) = L ^ A / (2 * A / κ) ^ (2 * A) := by
    have e : u / (2 * A) = Real.sqrt L / (2 * A / κ) := by
      rw [hu]
      field_simp
    rw [e, Real.div_rpow (Real.sqrt_nonneg _) (div_pos hb hκ).le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hL.le, show (1 / 2 : ℝ) * (2 * A) = A by ring]
  have hK : 0 < (2 * A / κ) ^ (2 * A) := Real.rpow_pos_of_pos (div_pos hb hκ) _
  rw [h3, div_le_iff₀ hK] at h2
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL _
  rw [Real.exp_neg, Real.rpow_neg hL.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) hLA, one_mul, mul_comm]
  exact h2

/-- A power of `log x` is absorbed by the square-root saving. -/
lemma sqrt_mul_log_sq_le (A : ℝ) (hA : 0 ≤ A) (x : ℝ) (hx : 3 ≤ x) :
    Real.sqrt x * Real.log x ^ (2 : ℝ) ≤
      ((A + 2) / (1 / 2)) ^ (A + 2) * (x * Real.log x ^ (-A)) := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hx0 : 0 < x := by linarith
  have h := SiegelWalfiszProof.log_rpow_le (A + 2) (1 / 2) (by linarith) (by norm_num) x
    (by linarith)
  have h2 : Real.log x ^ (A + 2) * Real.log x ^ (-A) = Real.log x ^ (2 : ℝ) := by
    rw [← Real.rpow_add hL, show A + 2 + -A = 2 by ring]
  have h3 : Real.sqrt x * x ^ (1 / 2 : ℝ) = x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one]
  calc Real.sqrt x * Real.log x ^ (2 : ℝ)
      = Real.sqrt x * (Real.log x ^ (A + 2) * Real.log x ^ (-A)) := by rw [h2]
    _ ≤ Real.sqrt x * (((A + 2) / (1 / 2)) ^ (A + 2) * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
        gcongr
    _ = ((A + 2) / (1 / 2)) ^ (A + 2) * ((Real.sqrt x * x ^ (1 / 2 : ℝ)) * Real.log x ^ (-A)) := by
        ring
    _ = _ := by rw [h3]

/-- A power of `log x` is absorbed by `x`. -/
lemma log_rpow_le_mul (A : ℝ) (hA : 0 ≤ A) (x : ℝ) (hx : 3 ≤ x) :
    Real.log x ^ (A + 3) ≤ (2 * A + 3) ^ (2 * A + 3) * (x * Real.log x ^ (-A)) := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h := SiegelWalfiszProof.log_rpow_le (2 * A + 3) 1 (by linarith) one_pos x (by linarith)
  rw [div_one, Real.rpow_one] at h
  have h2 : Real.log x ^ (2 * A + 3) * Real.log x ^ (-A) = Real.log x ^ (A + 3) := by
    rw [← Real.rpow_add hL, show 2 * A + 3 + -A = A + 3 by ring]
  rw [← h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hL.le _)

/-- Large moduli: trivial bounds. -/
lemma large_modulus (A : ℝ) (hA : 1 ≤ A) (q a x : ℕ) (hx : 3 ≤ x) (hq : 1 ≤ q)
    (hqx : Real.log x ^ (A + 2) < q) :
    |(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), chebyshevTheta n) -
        (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 x, chebyshevTheta n| ≤
      (1 + ((A + 2) / (1 / 2)) ^ (A + 2) + 2 * (A + 3)) *
        ((x : ℝ) * Real.log x ^ (-A)) := by
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL1 : 1 ≤ Real.log x := SiegelWalfiszProof.one_le_log_of_three_le hx3
  have hL : 0 < Real.log x := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  set R : ℝ := (x : ℝ) * Real.log x ^ (-A) with hR
  have hR0 : 0 ≤ R := mul_nonneg hx0.le (Real.rpow_nonneg hL.le _)
  have hxR : (x : ℝ) * Real.log x ^ (-(A + 1)) ≤ R :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hx0.le
  have hθ : ∀ n ∈ Icc 1 x, chebyshevTheta n ≤ Real.log x := fun n hn =>
    chebyshevTheta_le_log (by linarith) (by exact_mod_cast (mem_Icc.1 hn).2)
  -- the class sum
  have h1 : ∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), chebyshevTheta n ≤
      (1 + ((A + 2) / (1 / 2)) ^ (A + 2)) * R := by
    have hs := Finset.sum_le_card_nsmul ((Icc 1 x).filter (fun n => n % q = a % q))
      chebyshevTheta (Real.log x) (fun n hn => hθ n (mem_filter.1 hn).1)
    rw [nsmul_eq_mul] at hs
    have hc := SiegelWalfiszProof.card_mod_le_real x q a
    have hfirst : (x : ℝ) / q * Real.log x ≤ R := by
      have h : (x : ℝ) / q ≤ x / Real.log x ^ (A + 2) :=
        div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos hL _) hqx.le
      refine (mul_le_mul_of_nonneg_right h hL.le).trans (le_trans (le_of_eq ?_) hxR)
      have e : Real.log x ^ (A + 2) = Real.log x ^ (A + 1) * Real.log x := by
        rw [show A + 2 = (A + 1) + 1 by ring, Real.rpow_add hL, Real.rpow_one]
      have hne : Real.log x ^ (A + 1) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
      rw [e, Real.rpow_neg hL.le]
      field_simp
    have hsecond : Real.log x ≤ ((A + 2) / (1 / 2)) ^ (A + 2) * R := by
      refine le_trans ?_ (sqrt_mul_log_sq_le A (by linarith) x hx3)
      have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 (by linarith)
      have hl2 : Real.log x ≤ Real.log x ^ (2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (Real.log x)]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      exact hl2.trans (le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) hs1)
    have := mul_le_mul_of_nonneg_right hc hL.le
    rw [add_mul, one_mul] at this
    linarith
  -- the average
  have h2 : (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 x, chebyshevTheta n ≤ 2 * (A + 3) * R := by
    have hs := Finset.sum_le_card_nsmul (Icc 1 x) chebyshevTheta (Real.log x) hθ
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hs
    set δ : ℝ := 1 / (A + 2) with hδ
    have hδ0 : 0 < δ := div_pos one_pos (by linarith)
    have hδ1 : δ ≤ 1 := by
      rw [hδ, div_le_one (by linarith)]
      linarith
    have hlogq : 1 + Real.log q ≤ (A + 3) * (q : ℝ) ^ δ := by
      have h := Real.log_le_rpow_div hq0.le hδ0
      have e : (q : ℝ) ^ δ / δ = (A + 2) * (q : ℝ) ^ δ := by
        rw [hδ]
        field_simp
      rw [e] at h
      have h1q : 1 ≤ (q : ℝ) ^ δ := Real.one_le_rpow hq1 hδ0.le
      linarith
    have hpow : (q : ℝ) ^ (δ - 1) ≤ Real.log x ^ (-(A + 1)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL (A + 2)) hqx.le
        (show δ - 1 ≤ 0 by linarith)
      rw [← Real.rpow_mul hL.le] at h
      have e : (A + 2) * (δ - 1) = -(A + 1) := by
        have : (A + 2) ≠ 0 := by linarith
        rw [hδ]
        field_simp
        ring
      rwa [e] at h
    have hinv : 1 / (q.totient : ℝ) ≤ 2 * (A + 3) * Real.log x ^ (-(A + 1)) := by
      have h := nat_div_totient_le hq
      have h' : 1 / (q.totient : ℝ) ≤ 2 * (1 + Real.log q) / q := by
        rw [le_div_iff₀ hq0, one_div_mul_eq_div]
        exact h
      refine h'.trans ?_
      have h'' : 2 * (1 + Real.log q) / q ≤ 2 * (A + 3) * (q : ℝ) ^ (δ - 1) := by
        rw [Real.rpow_sub hq0, Real.rpow_one, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hq0.le
      exact h''.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
    have hsum0 : 0 ≤ ∑ n ∈ Icc 1 x, chebyshevTheta n :=
      Finset.sum_nonneg fun n _ => chebyshevTheta_nonneg n
    refine (mul_le_mul hinv hs hsum0
      (mul_nonneg (by linarith) (Real.rpow_nonneg hL.le _))).trans_eq ?_
    have e : Real.log x ^ (-(A + 1)) * Real.log x = Real.log x ^ (-A) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hL, show -(A + 1) + 1 = -A by ring]
    rw [hR, ← e]
    ring
  have h3 : 0 ≤ ∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), chebyshevTheta n :=
    Finset.sum_nonneg fun n _ => chebyshevTheta_nonneg n
  have h4 : 0 ≤ (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 x, chebyshevTheta n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => chebyshevTheta_nonneg n)
  rw [abs_le]
  constructor <;> linarith

/-- Small moduli: orthogonality and the Siegel–Walfisz bound for characters. -/
lemma small_modulus (A κ C₀ : ℝ) (hA : 1 ≤ A) (hκ : 0 < κ) (hC₀ : 0 < C₀)
    (hchar : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ {x : ℕ}, 2 ≤ x →
      (N : ℝ) ≤ (Real.log x) ^ (A + 2) →
        ‖∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N)‖ ≤
          C₀ * ((x : ℝ) * Real.exp (-(κ * Real.sqrt (Real.log x)))))
    (q a x : ℕ) (hx : 3 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ Real.log x ^ (A + 2))
    (ha : Nat.Coprime a q) :
    |(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), chebyshevTheta n) -
        (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 x, chebyshevTheta n| ≤
      (C₀ * (2 * A / κ) ^ (2 * A) + 2 * ((A + 2) / (1 / 2)) ^ (A + 2) +
          (2 * A + 3) ^ (2 * A + 3)) * ((x : ℝ) * Real.log x ^ (-A)) := by
  have : NeZero q := ⟨by omega⟩
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL1 : 1 ≤ Real.log x := SiegelWalfiszProof.one_le_log_of_three_le hx3
  have hL : 0 < Real.log x := by linarith
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  set R : ℝ := (x : ℝ) * Real.log x ^ (-A) with hR
  -- the character sums
  have hmain : |psiMod q a x - psiCop q x / q.totient| ≤ C₀ * (2 * A / κ) ^ (2 * A) * R := by
    have h := abs_psiMod_sub_le q a x ha
      (C₀ * ((x : ℝ) * Real.exp (-(κ * Real.sqrt (Real.log x)))))
      (mul_nonneg hC₀.le (mul_nonneg hx0.le (Real.exp_pos _).le))
      (fun χ hχ => hchar χ hχ (by omega) hqx)
    refine h.trans ?_
    have he := exp_neg_mul_sqrt_le κ A (Real.log x) hκ (by linarith) hL
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hx0.le) hC₀.le).trans_eq ?_
    rw [hR]
    ring
  -- the prime powers
  have hE : ∑ n ∈ Icc 1 x, Λ n - ∑ n ∈ Icc 1 x, chebyshevTheta n ≤
      2 * ((A + 2) / (1 / 2)) ^ (A + 2) * R := by
    rw [sum_vonMangoldt_eq, sum_chebyshevTheta_eq]
    refine (Chebyshev.psi_sub_theta_le (by linarith : (1 : ℝ) ≤ x)).trans ?_
    have h := sqrt_mul_log_sq_le A (by linarith) x hx3
    have hl2 : Real.log x ≤ Real.log x ^ (2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (Real.log x)]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h' := mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg x)
    rw [← hR] at h
    linarith
  -- the terms not coprime to the modulus
  have hG : (∑ n ∈ Icc 1 x, Λ n - psiCop q x) / q.totient ≤ (2 * A + 3) ^ (2 * A + 3) * R := by
    have h0 : 0 ≤ ∑ n ∈ Icc 1 x, Λ n - psiCop q x :=
      sub_nonneg.2 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
    refine (div_le_self h0 hφ1).trans ?_
    refine (psi_sub_psiCop_le q x (by omega) (by omega)).trans ?_
    have hcard : (q.primeFactors.card : ℝ) ≤ q := by
      have hsub : q.primeFactors ⊆ Icc 1 q := fun p hp =>
        mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors hp).one_le, Nat.le_of_mem_primeFactors hp⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact_mod_cast h
    have h1 : (q.primeFactors.card : ℝ) * Real.log x ≤ Real.log x ^ (A + 3) := by
      have e : Real.log x ^ (A + 3) = Real.log x ^ (A + 2) * Real.log x := by
        rw [show A + 3 = (A + 2) + 1 by ring, Real.rpow_add hL, Real.rpow_one]
      rw [e]
      exact mul_le_mul_of_nonneg_right (hcard.trans hqx) hL.le
    exact h1.trans (log_rpow_le_mul A (by linarith) x hx3)
  refine (abs_theta_sub_le q a x hq).trans ?_
  linarith

end SiegelWalfiszFromCharacters

open SiegelWalfiszFromCharacters in
/-- The Siegel–Walfisz theorem for `θ` follows from the Siegel–Walfisz theorem for characters. -/
theorem siegelWalfiszTheta_of_characters (h : CharacterSiegelWalfisz) : SiegelWalfiszTheta := by
  obtain ⟨κ, hκ, h⟩ := h
  intro A hA
  obtain ⟨C₀, hC₀, hchar⟩ := h (A + 2) (by linarith)
  set K₁ : ℝ := 1 + ((A + 2) / (1 / 2)) ^ (A + 2) + 2 * (A + 3) with hK₁
  set K₂ : ℝ := C₀ * (2 * A / κ) ^ (2 * A) + 2 * ((A + 2) / (1 / 2)) ^ (A + 2) +
    (2 * A + 3) ^ (2 * A + 3) with hK₂
  have hP : 0 < ((A + 2) / (1 / 2)) ^ (A + 2) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) (by norm_num)) _
  have hE : 0 < (2 * A / κ) ^ (2 * A) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) hκ) _
  have hG : 0 < (2 * A + 3) ^ (2 * A + 3) := Real.rpow_pos_of_pos (by linarith) _
  have hK₁0 : 0 < K₁ := by
    rw [hK₁]
    linarith
  have hK₂0 : 0 < K₂ := by
    have := mul_pos hC₀ hE
    rw [hK₂]
    linarith
  have h2A : (0 : ℝ) < 2 ^ A := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(K₁ + K₂) * 2 ^ A, mul_pos (by linarith) h2A, fun y hy q hq a ha => ?_⟩
  have hy0 : 0 < y := by linarith
  have hLy : 0 < Real.log y := Real.log_pos (by linarith)
  set x : ℕ := ⌊y⌋₊ with hxdef
  have hx : 3 ≤ x := Nat.le_floor (by exact_mod_cast hy)
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxy : (x : ℝ) ≤ y := Nat.floor_le hy0.le
  have hyx : y < (x : ℝ) + 1 := Nat.lt_floor_add_one y
  have hlog : Real.log y / 2 ≤ Real.log x := by
    have hsq : y ≤ (x : ℝ) ^ 2 := by nlinarith
    have h := Real.log_le_log hy0 hsq
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hconv : (x : ℝ) * Real.log x ^ (-A) ≤ 2 ^ A * (y * Real.log y ^ (-A)) := by
    have h1 : Real.log x ^ (-A) ≤ (Real.log y / 2) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlog (by linarith)
    have h2 : (Real.log y / 2) ^ (-A) = 2 ^ A * Real.log y ^ (-A) := by
      rw [Real.div_rpow hLy.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    refine (mul_le_mul hxy (h1.trans_eq h2)
      (Real.rpow_nonneg (Real.log_natCast_nonneg _) _) hy0.le).trans_eq ?_
    ring
  set R : ℝ := (x : ℝ) * Real.log x ^ (-A) with hR
  have hR0 : 0 ≤ R := mul_nonneg hx0.le (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
  have hfinal : |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), chebyshevTheta n) -
      (1 / (q.totient : ℝ)) * ∑ n ∈ Finset.Icc 1 x, chebyshevTheta n| ≤ (K₁ + K₂) * R := by
    rw [add_mul]
    have h1 : 0 ≤ K₁ * R := mul_nonneg hK₁0.le hR0
    have h2 : 0 ≤ K₂ * R := mul_nonneg hK₂0.le hR0
    rcases le_or_gt (q : ℝ) (Real.log x ^ (A + 2)) with hqx | hqx
    · have h := small_modulus A κ C₀ hA hκ hC₀ hchar q a x hx hq hqx ha
      rw [← hR, ← hK₂] at h
      linarith
    · have h := large_modulus A hA q a x hx hq hqx
      rw [← hR, ← hK₁] at h
      linarith
  refine hfinal.trans ?_
  refine (mul_le_mul_of_nonneg_left hconv (by linarith : (0 : ℝ) ≤ K₁ + K₂)).trans_eq ?_
  ring

end GEHPrimeGaps
