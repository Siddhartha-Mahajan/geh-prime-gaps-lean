/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces
public import GEHPrimeGaps.Sieve.LevelSieve
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The asymptotic for non-prime sums (Polymath8b Theorem 3.6 (ii), §4.5)

The reduction of Theorem 3.6 (ii) to (53), and (53) from (63) and (64): the weight
`λ_{F₀}λ_{G₀}` at the shift `h₀` is split according to whether `n + h₀` has a prime factor up to
`x ^ ε`. The part with such a factor is `O(ε)` by almost primality (Proposition 4.2). The rough
part has level of distribution `ϑ` by (63) and mean `c(ε)` by (64), so the level sieve applies to
it. Letting `ε → 0` gives the result.

The main result is `nonPrimeAsymptotic_of_inputs`.
-/

@[expose] public section

open Filter Finset Topology MeasureTheory
open scoped ContDiff

namespace GEHPrimeGaps

open Sieve

/-! ### 1. Divisor bound for rough integers -/

/-- `τ(m) ≤ 2 ^ Ω(m)`. -/
private lemma card_divisors_le_two_pow_length {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ≤ 2 ^ m.primeFactorsList.length := by
  rw [Nat.card_divisors hm, ← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun p _ => Nat.succ_le_of_lt Nat.lt_two_pow_self

/-- An integer `m ≤ x ^ 2` with no prime factor up to `x ^ ε` has boundedly many divisors. -/
private lemma card_divisors_le_of_rough {x ε : ℝ} (hx : 1 < x) (hε : 0 < ε) {m : ℕ}
    (hm2 : (m : ℝ) ≤ x ^ 2) (hr : x ^ ε < (Nat.minFac m : ℝ)) :
    m.divisors.card ≤ 2 ^ ⌊2 / ε⌋₊ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hx0 : (0 : ℝ) < x := by linarith
  have hpf : ∀ p ∈ m.primeFactorsList, m.minFac ≤ p := fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  have h1 : m.minFac ^ m.primeFactorsList.length ≤ m := by
    have h := List.pow_card_le_prod m.primeFactorsList m.minFac hpf
    rwa [Nat.prod_primeFactorsList hm] at h
  have h2 : (x ^ ε) ^ m.primeFactorsList.length ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc (x ^ ε) ^ m.primeFactorsList.length
        ≤ (m.minFac : ℝ) ^ m.primeFactorsList.length :=
          pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hr.le _
      _ ≤ (m : ℝ) := by exact_mod_cast h1
      _ ≤ x ^ 2 := hm2
  rw [← Real.rpow_mul_natCast hx0.le, Real.rpow_le_rpow_left_iff hx] at h2
  have h3 : m.primeFactorsList.length ≤ ⌊2 / ε⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hε]
    linarith [mul_comm ε (m.primeFactorsList.length : ℝ)]
  exact (card_divisors_le_two_pow_length hm).trans (Nat.pow_le_pow_right two_pos h3)

/-! ### 2. The rough window -/

/-- A test function is bounded. -/
private lemma IsTestFn.exists_abs_le {F : ℝ → ℝ} (hF : IsTestFn F) : ∃ M : ℝ, ∀ t, |F t| ≤ M := by
  obtain ⟨M, hM⟩ := hF.2.1.exists_bound_of_continuous hF.1.continuous
  exact ⟨M, fun t => by simpa [Real.norm_eq_abs] using hM t⟩

/-- The rough window is bounded by a constant depending on `ε`. -/
lemma abs_roughWindow_le {F G : ℝ → ℝ} (hF : IsTestFn F) (hG : IsTestFn G) {ε : ℝ}
    (hε : 0 < ε) (h : ℕ) :
    ∃ C : ℝ, ∀ᶠ x in atTop, ∀ m : ℕ, |roughWindow F G ε h x m| ≤ C := by
  obtain ⟨M, hM⟩ := hF.exists_abs_le
  obtain ⟨N, hN⟩ := hG.exists_abs_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  set T : ℝ := ((2 ^ ⌊2 / ε⌋₊ : ℕ) : ℝ) with hT
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  refine ⟨M * T * (N * T), ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (h : ℝ)] with x hx3 hxh m
  unfold roughWindow
  split_ifs with hc
  · obtain ⟨_, hm2, hr⟩ := hc
    have hmx : (m : ℝ) ≤ x ^ 2 := by nlinarith
    have hτ : ((m.divisors.card : ℕ) : ℝ) ≤ T := by
      rw [hT]
      exact_mod_cast card_divisors_le_of_rough (by linarith) hε hmx hr
    rw [abs_mul]
    exact mul_le_mul ((abs_smoothWeight_le hM x m).trans (mul_le_mul_of_nonneg_left hτ hM0))
      ((abs_smoothWeight_le hN x m).trans (mul_le_mul_of_nonneg_left hτ hN0))
      (abs_nonneg _) (mul_nonneg hM0 hT0)
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg hM0 hT0) (mul_nonneg hN0 hT0)

/-- On the window, `λ_F λ_G` is its rough part plus the part with a small prime factor. -/
lemma pairWeight_eq_roughWindow_add (F G : ℝ → ℝ) (ε : ℝ) {h : ℕ} {x : ℝ} {m : ℕ}
    (h1 : x + (h : ℝ) ≤ (m : ℝ)) (h2 : (m : ℝ) ≤ 2 * x + (h : ℝ)) :
    pairWeight F G x m = roughWindow F G ε h x m +
      (if (Nat.minFac m : ℝ) ≤ x ^ ε then pairWeight F G x m else 0) := by
  unfold roughWindow
  by_cases hs : (Nat.minFac m : ℝ) ≤ x ^ ε
  · rw [if_pos hs, if_neg (fun hc => absurd hc.2.2 (not_lt.mpr hs)), zero_add]
  · rw [if_neg hs, if_pos ⟨h1, h2, not_le.mp hs⟩, add_zero]
    rfl

/-- The sum over the progression, split into the rough part and the rest. -/
lemma progSum_pairWeight_mul_eq (b : ℝ → ℕ) (F G : ℝ → ℝ) (ε : ℝ) (h : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (P : ℕ → ℝ) :
    progSum b x (fun n => pairWeight F G x (n + h) * P n) =
      progSum b x (fun n => roughWindow F G ε h x (n + h) * P n) +
        progSum b x (fun n =>
          (if (Nat.minFac (n + h) : ℝ) ≤ x ^ ε then pairWeight F G x (n + h) else 0) * P n) := by
  unfold progSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hn2⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have e1 : x ≤ (n : ℝ) := Nat.ceil_le.mp hn1
  have e2 : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith)).mp hn2
  have w1 : x + (h : ℝ) ≤ ((n + h : ℕ) : ℝ) := by
    push_cast
    linarith
  have w2 : ((n + h : ℕ) : ℝ) ≤ 2 * x + (h : ℝ) := by
    push_cast
    linarith
  rw [← add_mul, ← pairWeight_eq_roughWindow_add F G ε w1 w2]

/-- The part with a small prime factor is bounded by the sum of absolute values. -/
lemma abs_progSum_ite_mul_le (b : ℝ → ℕ) (x : ℝ) (Q : ℕ → Prop) [DecidablePred Q]
    (w P : ℕ → ℝ) :
    |progSum b x (fun n => (if Q n then w n else 0) * P n)| ≤
      progSum b x (fun n => if Q n then |w n * P n| else 0) := by
  unfold progSum
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  split_ifs <;> simp

/-! ### 3. The rough part, for fixed `ε` -/

/-- The two forms of the normalization. -/
lemma sieve_scale_eq {x : ℝ} (hx : 1 < x) :
    (sieveParamB x) ^ (-(2 : ℤ)) * (x / (Real.log x) ^ (1 : ℕ)) /
        ((sieveParamW x).totient : ℝ) =
      (sieveParamB x) ^ (-(3 : ℤ)) * x / (sieveParamW x : ℝ) := by
  have hW : (sieveParamW x : ℝ) ≠ 0 := by
    exact_mod_cast (sieveParamW_pos x).ne'
  have hφ : ((sieveParamW x).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (sieveParamW_pos x)).ne'
  have hL : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  unfold sieveParamB
  simp only [zpow_neg, zpow_ofNat, pow_one]
  field_simp

/-- **Polymath8b (53).** The sum with the rough part of `λ_{F₀}λ_{G₀}` at the shift `h₀`. -/
lemma tendsto_progSum_roughWindow
    {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hS : SieveSumAsymptotic) (hR : RoughLevel ϑ)
    (h₀ h₁ h₂ : ℕ) (h01 : h₀ ≠ h₁) (h02 : h₀ ≠ h₂) (h12 : h₁ ≠ h₂)
    (hadm : IsAdmissibleTuple {h₀, h₁, h₂}) (b : ℝ → ℕ) (hb : CompatibleResidue b h₀ h₁ h₂)
    (F₀ G₀ F₁ G₁ F₂ G₂ : ℝ → ℝ) (s₁ t₁ s₂ t₂ : ℝ)
    (hF₀ : IsTestFn F₀) (hG₀ : IsTestFn G₀)
    (hF₁ : IsTestFn F₁) (hG₁ : IsTestFn G₁) (hF₂ : IsTestFn F₂) (hG₂ : IsTestFn G₂)
    (hs₁ : 0 ≤ s₁) (ht₁ : 0 ≤ t₁) (hs₂ : 0 ≤ s₂) (ht₂ : 0 ≤ t₂)
    (hF₁s : ∀ t, s₁ < t → F₁ t = 0) (hG₁s : ∀ t, t₁ < t → G₁ t = 0)
    (hF₂s : ∀ t, s₂ < t → F₂ t = 0) (hG₂s : ∀ t, t₂ < t → G₂ t = 0)
    (hsum : s₁ + t₁ + s₂ + t₂ < ϑ)
    (ε κ : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hmean : Tendsto (fun x : ℝ => windowSum h₀ x (roughWindow F₀ G₀ ε h₀ x) / (x / Real.log x))
      atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ =>
      progSum b x (fun n => roughWindow F₀ G₀ ε h₀ x (n + h₀) *
          (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) /
        ((sieveParamB x) ^ (-(3 : ℤ)) * x / (sieveParamW x : ℝ)))
      atTop (𝓝 (κ * (pairConst F₁ G₁ * pairConst F₂ G₂))) := by
  have hsupp : ∀ᶠ x in atTop, ∀ m : ℕ, roughWindow F₀ G₀ ε h₀ x m ≠ 0 →
      x + (h₀ : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x + (h₀ : ℝ) := by
    refine Eventually.of_forall fun x m hm => ?_
    unfold roughWindow at hm
    split_ifs at hm with h
    · exact ⟨h.1, h.2.1⟩
    · exact absurd rfl hm
  have hbound : ∃ C L : ℝ, ∀ᶠ x in atTop, ∀ m : ℕ,
      |roughWindow F₀ G₀ ε h₀ x m| ≤ C * (Real.log x) ^ L := by
    obtain ⟨C, hC⟩ := abs_roughWindow_le hF₀ hG₀ hε h₀
    refine ⟨C, 0, ?_⟩
    filter_upwards [hC] with x hx m
    rw [Real.rpow_zero, mul_one]
    exact hx m
  have hrough : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in atTop, ∀ m : ℕ, roughWindow F₀ G₀ ε h₀ x m ≠ 0 →
      x ^ δ < (Nat.minFac m : ℝ) := by
    refine ⟨ε, hε, Eventually.of_forall fun x m hm => ?_⟩
    unfold roughWindow at hm
    split_ifs at hm with h
    · exact h.2.2
    · exact absurd rfl hm
  have hmean' : Tendsto (fun x : ℝ => windowSum h₀ x (roughWindow F₀ G₀ ε h₀ x) /
      (x / (Real.log x) ^ (1 : ℕ))) atTop (𝓝 κ) := by
    simpa only [pow_one] using hmean
  have key := tendsto_progSum_of_hasLevel hϑ0 hϑ1 hS h₀ h₁ h₂ h01 h02 h12 hadm b hb F₁ G₁ F₂ G₂
    s₁ t₁ s₂ t₂ hF₁ hG₁ hF₂ hG₂ hs₁ ht₁ hs₂ ht₂ hF₁s hG₁s hF₂s hG₂s hsum
    (roughWindow F₀ G₀ ε h₀) 1 κ hsupp hbound hrough (hR F₀ G₀ hF₀ hG₀ ε hε hε2 h₀) hmean'
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [sieve_scale_eq hx]

/-! ### 4. Letting `ε → 0` -/

/-- If `f` is within `C ε` of a family `g ε` with limits `c ε`, and `c ε → l` as `ε → 0⁺`, then
`f → l`. -/
lemma tendsto_of_forall_approx {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {l C ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hc : Tendsto c (𝓝[>] 0) (𝓝 l))
    (hg : ∀ ε, 0 < ε → ε < ε₀ → Tendsto (g ε) atTop (𝓝 (c ε)))
    (hfg : ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ x in atTop, |f x - g ε x| ≤ C * ε) :
    Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη3 : 0 < η / 3 := by positivity
  have hCε : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => C * ε) (𝓝 0) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpick : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε₀ ∧ C * ε < η / 3 ∧ dist (c ε) l < η / 3 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hε₀)
    exact h1.and (h2.and ((hCε.eventually_lt_const hη3).and (Metric.tendsto_nhds.mp hc _ hη3)))
  obtain ⟨ε, hε, hεlt, hCη, hcl⟩ := hpick.exists
  filter_upwards [hfg ε hε hεlt, Metric.tendsto_nhds.mp (hg ε hε hεlt) _ hη3] with x h1 h2
  have h3 : dist (f x) (g ε x) < η / 3 := by
    rw [Real.dist_eq]
    exact h1.trans_lt hCη
  have h4 := dist_triangle4 (f x) (g ε x) (c ε) l
  linarith

/-! ### 5. The theorem -/

/-- **Polymath8b Theorem 3.6 (ii)** for `k = 3`, from the level sieve, (63), (64) and almost
primality. -/
theorem nonPrimeAsymptotic_of_inputs {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hS : SieveSumAsymptotic) (hR : RoughLevel ϑ) (hM : RoughMean) (hAP : AlmostPrimality) :
    NonPrimeAsymptotic ϑ := by
  intro h₀ h₁ h₂ h01 h02 h12 hadm b hb F₀ G₀ F₁ G₁ F₂ G₂ s₁ t₁ s₂ t₂ hF₀ hG₀ hF₁ hG₁ hF₂ hG₂
    hs₁ ht₁ hs₂ ht₂ hF₁s hG₁s hF₂s hG₂s hsum
  obtain ⟨c, hc, hmean⟩ := hM F₀ G₀ hF₀ hG₀
  obtain ⟨C, ε₀, hε₀, hsmall⟩ := hAP h₀ h₁ h₂ h01 h02 h12 hadm b hb F₀ G₀ F₁ G₁ F₂ G₂
    hF₀ hG₀ hF₁ hG₁ hF₂ hG₂
  have hε₁ : (0 : ℝ) < min ε₀ (1 / 2) := lt_min hε₀ (by norm_num)
  refine tendsto_of_forall_approx (C := C) (ε₀ := min ε₀ (1 / 2))
    (g := fun ε x => progSum b x (fun n => roughWindow F₀ G₀ ε h₀ x (n + h₀) *
        (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) /
      ((sieveParamB x) ^ (-(3 : ℤ)) * x / (sieveParamW x : ℝ)))
    (c := fun ε => c ε * (pairConst F₁ G₁ * pairConst F₂ G₂))
    hε₁ (hc.mul_const _) ?_ ?_
  · intro ε hε hεlt
    have hε2 : ε < 1 / 2 := hεlt.trans_le (min_le_right _ _)
    exact tendsto_progSum_roughWindow hϑ0 hϑ1 hS hR h₀ h₁ h₂ h01 h02 h12 hadm b hb
      F₀ G₀ F₁ G₁ F₂ G₂ s₁ t₁ s₂ t₂ hF₀ hG₀ hF₁ hG₁ hF₂ hG₂ hs₁ ht₁ hs₂ ht₂ hF₁s hG₁s
      hF₂s hG₂s hsum ε (c ε) hε hε2 (hmean ε hε hε2 h₀)
  · intro ε hε hεlt
    filter_upwards [hsmall ε hε (hεlt.trans_le (min_le_left _ _)), eventually_gt_atTop (1 : ℝ)]
      with x hx hx1
    have hx0 : (0 : ℝ) < x := by linarith
    have hsc : 0 < (sieveParamB x) ^ (-(3 : ℤ)) * x / (sieveParamW x : ℝ) := by
      have hB : 0 < sieveParamB x := sieveParamB_pos_of_one_lt hx1
      have hW : (0 : ℝ) < (sieveParamW x : ℝ) := by exact_mod_cast sieveParamW_pos x
      exact div_pos (mul_pos (zpow_pos hB _) hx0) hW
    rw [progSum_pairWeight_mul_eq b F₀ G₀ ε h₀ hx0.le, add_div, add_sub_cancel_left, abs_div,
      abs_of_pos hsc, div_le_iff₀ hsc]
    exact (abs_progSum_ite_mul_le b x _ _ _).trans hx

end GEHPrimeGaps
