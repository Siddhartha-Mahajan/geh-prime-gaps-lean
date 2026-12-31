/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PrimeNumberTheoremAnd.MediumPNT
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# PNT and Mertens interval estimates for smooth sieve asymptotics

Deduces from `PrimeNumberTheoremAnd.MediumPNT`:
1. `tendsto_theta_div_self`: `θ(x) / x → 1` as `x → ∞`.
2. `eventually_abs_theta_sub_le`: for `δ > 0`, eventually `|θ(x) - x| ≤ δ * x`.
3. `sum_primes_Ioc_log_mul_eq`: exact 1D partial summation for `∑_{a < p ≤ b} f(p) log p`.
4. `tendsto_prime_dyadic_count`: `(log y / y) * #{p prime : y < p ≤ 2y} → 1`.
5. `exists_prime_dyadic_upper` and `exists_prime_dyadic_Icc_upper`: Chebyshev-type upper bounds.
6. `tendsto_sum_inv_prime_rpow`: `∑_{x^a < p ≤ x^b} 1 / p → log (b / a)` for `0 < a ≤ b`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped Chebyshev

namespace GEHPrimeGaps.Sieve

/-- From `PrimeNumberTheoremAnd.MediumPNT`, `θ(x) / x → 1` as `x → ∞`. -/
theorem tendsto_theta_div_self :
    Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) := by
  obtain ⟨c, hc_pos, hpsi⟩ := MediumPNT
  have hpsi_o : (fun x : ℝ => (ψ x - x) / x) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    rw [Asymptotics.isBigO_iff] at hpsi
    obtain ⟨C, hC⟩ := hpsi
    have hexp_zero : Tendsto (fun x : ℝ => Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <|
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) <|
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp Real.tendsto_log_atTop
    have hCe : ∀ᶠ x : ℝ in atTop,
        |C| * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) ≤ δ := by
      have ht := hexp_zero.const_mul |C|
      rw [mul_zero] at ht
      exact ht.eventually (ge_mem_nhds hδ)
    filter_upwards [hC, hCe, eventually_gt_atTop (0 : ℝ)] with x hx hxe hxpos
    simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, norm_one, mul_one] at hx ⊢
    rw [abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
    calc |ψ x - x|
        ≤ C * |x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))| := hx
      _ = C * (x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) := by
          rw [abs_of_pos (mul_pos hxpos (Real.exp_pos _))]
      _ ≤ |C| * (x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (mul_pos hxpos (Real.exp_pos _)).le
      _ = (|C| * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) * x := by ring
      _ ≤ δ * x := mul_le_mul_of_nonneg_right hxe hxpos.le
  have hdiff_zero : Tendsto (fun x : ℝ => (ψ x - θ x) / x) atTop (𝓝 0) := by
    have hbound : Tendsto (fun x : ℝ => 2 * (Real.log x / Real.sqrt x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
        isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
      have heq : (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) =ᶠ[atTop]
          (fun x : ℝ => Real.log x / Real.sqrt x) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
        rw [Real.sqrt_eq_rpow]
      simpa only [mul_zero] using (h1.congr' heq).const_mul 2
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpos]
    calc |ψ x - θ x| / x
        ≤ (2 * Real.sqrt x * Real.log x) / x :=
          div_le_div_of_nonneg_right (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx) hxpos.le
      _ = 2 * (Real.log x / Real.sqrt x) := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
          have hsne : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxpos)
          have h3 : Real.log x / Real.sqrt x * x = Real.sqrt x * Real.log x := by
            rw [div_mul_eq_mul_div, div_eq_iff hsne]
            linear_combination -(Real.log x) * hsq
          rw [div_eq_iff hxpos.ne']
          linear_combination -2 * h3
  have hpsi_t : Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1) := by
    have h0 := hpsi_o.tendsto_div_nhds_zero
    simp only [div_one] at h0
    have h1 := h0.add_const 1
    simp only [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [ne_of_gt hx]; ring
  have := hpsi_t.sub hdiff_zero
  simp only [sub_zero] at this
  exact this.congr fun x => by ring

/-- Exact `|θ(x) - x| ≤ δ * x` for sufficiently large `x`. -/
lemma eventually_abs_theta_sub_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, |θ x - x| ≤ δ * x := by
  have h := Metric.tendsto_nhds.mp tendsto_theta_div_self δ hδ
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  rw [Real.dist_eq] at hx
  have : |θ x - x| / x < δ := by
    have heq : (θ x - x) / x = θ x / x - 1 := by field_simp [ne_of_gt hxpos]
    have habs : |θ x - x| / x = |(θ x - x) / x| := by rw [abs_div, abs_of_pos hxpos]
    rw [habs, heq]
    exact hx
  exact (div_le_iff₀ hxpos).mp this.le

/-- Piecewise-constant representation of `θ t - θ a` on `[a, b]`. -/
private lemma theta_sub_eq_sum_primes {a b t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc a b) :
    θ t - θ a =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        if (p : ℝ) ≤ t then Real.log (p : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  have hsub : (Finset.Icc 0 ⌊a⌋₊).filter Nat.Prime ⊆ (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono ht.1))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
    zero_le, true_and]
  constructor
  · rintro ⟨⟨hpt, hp⟩, hna⟩
    have hpa : ⌊a⌋₊ < p := by
      by_contra hle; push Not at hle; exact hna ⟨hle, hp⟩
    exact ⟨⟨⟨hpa, hpt.trans (Nat.floor_mono ht.2)⟩, hp⟩,
      (Nat.cast_le.mpr hpt).trans (Nat.floor_le (ha.trans ht.1))⟩
  · rintro ⟨⟨⟨hpa, _⟩, hp⟩, hpt⟩
    exact ⟨⟨Nat.le_floor hpt, hp⟩, fun ⟨hle, _⟩ => not_lt_of_ge hle hpa⟩

/-- Interval integrability of `θ t * g t` on `[a, b]` for any continuous `g` on `[a, b]`. -/
private lemma intervalIntegrable_theta_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t => θ t * g t) volume a b := by
  let P := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have hint_each : ∀ p ∈ P,
      IntervalIntegrable (fun t => if (p : ℝ) ≤ t then Real.log (p : ℝ) * g t else 0)
        volume a b := by
    intro p _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hbase : IntegrableOn (fun t => Real.log (p : ℝ) * g t) (Set.Ioc a b) volume :=
      ((continuousOn_const.mul hg).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hind : (fun t => if (p : ℝ) ≤ t then Real.log (p : ℝ) * g t else 0) =
        (Set.Ici (p : ℝ)).indicator (fun t => Real.log (p : ℝ) * g t) := by
      ext t; by_cases h : (p : ℝ) ≤ t <;> simp [h]
    rw [hind]
    exact hbase.indicator measurableSet_Ici
  have hsum : IntervalIntegrable (fun t => (θ t - θ a) * g t) volume a b := by
    refine (IntervalIntegrable.sum P hint_each).congr fun t ht => ?_
    rw [Set.uIoc_of_le hab] at ht
    simp only [Finset.sum_apply, theta_sub_eq_sum_primes ha ⟨ht.1.le, ht.2⟩, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  have hconst : IntervalIntegrable (fun t => θ a * g t) volume a b :=
    (continuousOn_const.mul hg).intervalIntegrable_of_Icc hab
  exact (hsum.add hconst).congr fun t _ => by ring

/-- Exact 1D partial summation for `∑_{a < p ≤ b} f(p) log p`. -/
lemma sum_primes_Ioc_log_mul_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf'_cont : ContinuousOn (deriv f) (Set.Icc a b)) :
    ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f (p : ℝ) * Real.log (p : ℝ) =
      θ b * f b - θ a * f a - ∫ t in a..b, θ t * deriv f t := by
  let P := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have hP_mem : ∀ p ∈ P, a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
    intro p hp
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    refine ⟨?_, (Nat.cast_le.mpr hIoc.2).trans (Nat.floor_le (ha.trans hab))⟩
    have : (⌊a⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hIoc.1
    linarith [Nat.lt_floor_add_one a]
  have hstep : ∀ p ∈ P,
      Real.log (p : ℝ) * (f b - f (p : ℝ)) =
        ∫ t in a..b, (if (p : ℝ) ≤ t then Real.log (p : ℝ) * deriv f t else 0) := by
    intro p hp
    have ⟨hpa, hpb⟩ := hP_mem p hp
    have hsub_int : IntervalIntegrable (deriv f) volume (p : ℝ) b :=
      (hf'_cont.mono (Set.Icc_subset_Icc hpa.le le_rfl)).intervalIntegrable_of_Icc hpb
    have hftc : ∫ t in (p : ℝ)..b, deriv f t = f b - f (p : ℝ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by
          rw [Set.uIcc_of_le hpb] at ht
          exact (hf_diff t ⟨hpa.le.trans ht.1, ht.2⟩).hasDerivAt)
        hsub_int
    rw [← hftc, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hpb, intervalIntegral.integral_of_le hab]
    have hind : (Set.Ioc a b).indicator
          (fun t => if (p : ℝ) ≤ t then Real.log (p : ℝ) * deriv f t else 0) =
        (Set.Icc (p : ℝ) b).indicator (fun t => Real.log (p : ℝ) * deriv f t) := by
      ext t
      by_cases h1 : t ∈ Set.Icc (p : ℝ) b
      · have h3 : t ∈ Set.Ioc a b := ⟨lt_of_lt_of_le hpa h1.1, h1.2⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h3, if_pos h1.1]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : t ∈ Set.Ioc a b
        · rw [Set.indicator_of_mem h2, if_neg (fun hpt => h1 ⟨hpt, h2.2⟩)]
        · rw [Set.indicator_of_notMem h2]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc, hind,
      MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.integral_indicator measurableSet_Ioc
  have hint_each : ∀ p ∈ P,
      IntervalIntegrable (fun t => if (p : ℝ) ≤ t then Real.log (p : ℝ) * deriv f t else 0)
        volume a b := by
    intro p _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hbase : IntegrableOn (fun t => Real.log (p : ℝ) * deriv f t) (Set.Ioc a b) volume :=
      ((continuousOn_const.mul hf'_cont).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hind : (fun t => if (p : ℝ) ≤ t then Real.log (p : ℝ) * deriv f t else 0) =
        (Set.Ici (p : ℝ)).indicator (fun t => Real.log (p : ℝ) * deriv f t) := by
      ext t; by_cases h : (p : ℝ) ≤ t <;> simp [h]
    rw [hind]
    exact hbase.indicator measurableSet_Ici
  have hsum_int :
      ∑ p ∈ P, Real.log (p : ℝ) * (f b - f (p : ℝ)) =
        ∫ t in a..b, (θ t - θ a) * deriv f t := by
    calc ∑ p ∈ P, Real.log (p : ℝ) * (f b - f (p : ℝ))
        = ∑ p ∈ P, ∫ t in a..b, (if (p : ℝ) ≤ t then Real.log (p : ℝ) * deriv f t else 0) :=
          Finset.sum_congr rfl hstep
      _ = ∫ t in a..b, ∑ p ∈ P, (if (p : ℝ) ≤ t then Real.log (p : ℝ) * deriv f t else 0) :=
          (intervalIntegral.integral_finsetSum hint_each).symm
      _ = ∫ t in a..b, (θ t - θ a) * deriv f t := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hab] at ht
          rw [theta_sub_eq_sum_primes ha ht, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  have hθa_int : IntervalIntegrable (fun t => θ a * deriv f t) volume a b :=
    (continuousOn_const.mul hf'_cont).intervalIntegrable_of_Icc hab
  have hθ_int : IntervalIntegrable (fun t => θ t * deriv f t) volume a b :=
    intervalIntegrable_theta_mul ha hab hf'_cont
  have hftc_full : ∫ t in a..b, θ a * deriv f t = θ a * (f b - f a) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by
          rw [Set.uIcc_of_le hab] at ht
          exact (hf_diff t ht).hasDerivAt)
        (hf'_cont.intervalIntegrable_of_Icc hab)]
  have hsum_fb : ∑ p ∈ P, Real.log (p : ℝ) * f b = (θ b - θ a) * f b := by
    rw [← Finset.sum_mul]
    congr 1
    rw [theta_sub_eq_sum_primes ha ⟨hab, le_rfl⟩]
    exact Finset.sum_congr rfl fun p hp => by rw [if_pos (hP_mem p hp).2]
  have hsplit_lhs : ∑ p ∈ P, Real.log (p : ℝ) * (f b - f (p : ℝ)) =
      (θ b - θ a) * f b - ∑ p ∈ P, f (p : ℝ) * Real.log (p : ℝ) := by
    rw [← hsum_fb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hsplit_rhs : ∫ t in a..b, (θ t - θ a) * deriv f t =
      (∫ t in a..b, θ t * deriv f t) - θ a * (f b - f a) := by
    rw [← hftc_full, ← intervalIntegral.integral_sub hθ_int hθa_int]
    exact intervalIntegral.integral_congr fun t _ => by ring
  linarith [hsum_int, hsplit_lhs, hsplit_rhs]

private lemma integral_one_div_mul_log_eq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / (t * Real.log t) = Real.log (Real.log b / Real.log a) := by
  have hpos_a : 0 < Real.log a := Real.log_pos ha
  have hpos_b : 0 < Real.log b := Real.log_pos (lt_of_lt_of_le ha hab)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => Real.log (Real.log s)) ((1 : ℝ) / (t * Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hc := (Real.hasDerivAt_log (ne_of_gt hlogt)).comp t
      (Real.hasDerivAt_log (ne_of_gt (lt_trans zero_lt_one ht1)))
    refine hc.congr_deriv ?_
    rw [one_div, mul_inv, mul_comm]
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => by
      change t ≠ 0; linarith [ht.1])) fun t ht =>
      mul_ne_zero (by linarith [ht.1]) (ne_of_gt (Real.log_pos (lt_of_lt_of_le ha ht.1)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab),
    ← Real.log_div (ne_of_gt hpos_b) (ne_of_gt hpos_a)]

private lemma integral_one_div_mul_log_sq_eq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / (t * (Real.log t) ^ 2) = 1 / Real.log a - 1 / Real.log b := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => -(1 / Real.log s)) ((1 : ℝ) / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have h1 : HasDerivAt (fun s => -(Real.log s)⁻¹) (-(-t⁻¹ / Real.log t ^ 2)) t :=
      ((Real.hasDerivAt_log (ne_of_gt (lt_trans zero_lt_one ht1))).inv (ne_of_gt hlogt)).neg
    simp only [one_div]
    refine h1.congr_deriv ?_
    rw [mul_inv]; ring
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * (Real.log t) ^ 2)) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht => by
      change t ≠ 0; linarith [ht.1]).pow 2)) fun t ht =>
      mul_ne_zero (by linarith [ht.1])
        (pow_ne_zero 2 (ne_of_gt (Real.log_pos (lt_of_lt_of_le ha ht.1))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
  ring

private lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => (1 : ℝ) / Real.log s) (-(1 : ℝ) / (t * (Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hlogt : 0 < Real.log t := Real.log_pos ht
  have h : HasDerivAt (fun s => (Real.log s)⁻¹) (-t⁻¹ / Real.log t ^ 2) t :=
    (Real.hasDerivAt_log (ne_of_gt ht0)).inv (ne_of_gt hlogt)
  simp only [one_div]
  refine h.congr_deriv ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private lemma hasDerivAt_inv_mul_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => (1 : ℝ) / (s * Real.log s))
      (-(1 / (t ^ 2 * Real.log t) + 1 / (t ^ 2 * (Real.log t) ^ 2))) t := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hlogt : 0 < Real.log t := Real.log_pos ht
  have hprod : HasDerivAt (fun s => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log (ne_of_gt ht0))
  have h : HasDerivAt (fun s => (s * Real.log s)⁻¹)
      (-(1 * Real.log t + t * t⁻¹) / (t * Real.log t) ^ 2) t :=
    hprod.inv (mul_ne_zero (ne_of_gt ht0) (ne_of_gt hlogt))
  have hfun : (fun s : ℝ => (1 : ℝ) / (s * Real.log s)) = fun s => (s * Real.log s)⁻¹ := by
    funext s; rw [one_div]
  rw [hfun]
  refine h.congr_deriv ?_
  rw [mul_inv_cancel₀ ht0.ne']
  field_simp [ne_of_gt ht0, ne_of_gt hlogt]

/-- **Dyadic Prime Number Theorem**: `(log y / y) * #{p prime : y < p ≤ 2y} → 1` as `y → ∞`. -/
theorem tendsto_prime_dyadic_count :
    Tendsto (fun y : ℝ =>
      (Real.log y / y) * (((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := min (η / 16) (1 / 8)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_eta : δ ≤ η / 16 := min_le_left _ _
  have hδ_small : δ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (eventually_abs_theta_sub_le hδ)
  let Y₀ : ℝ := max (max Y₁ (Real.exp (8 / η))) (Real.exp 4)
  refine ⟨Y₀, fun y hy => ?_⟩
  have hy_Y1 : Y₁ ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hy)
  have hy_expη : Real.exp (8 / η) ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hy)
  have hy_exp4 : Real.exp 4 ≤ y := (le_max_right _ _).trans hy
  have hy_gt1 : 1 < y := lt_of_lt_of_le
    (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)) hy_exp4
  have hy_pos : 0 < y := lt_trans zero_lt_one hy_gt1
  have hlogy_ge4 : 4 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hy_exp4
  have hlogy_pos : 0 < Real.log y := by linarith
  have hlogy_eta : 8 / η ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy_expη
  have hlog2_lt1 : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) this
  have hlog2y_le : Real.log (2 * y) ≤ Real.log y + 1 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hy_pos)]; linarith
  have hlog2y_ge : Real.log y ≤ Real.log (2 * y) :=
    Real.log_le_log hy_pos (by linarith)
  have hlog2y_pos : 0 < Real.log (2 * y) := by linarith
  have hdiff_f : ∀ t ∈ Set.Icc y (2 * y), DifferentiableAt ℝ (fun s => (1 : ℝ) / Real.log s) t :=
    fun t ht => (hasDerivAt_inv_log (lt_of_lt_of_le hy_gt1 ht.1)).differentiableAt
  have hderiv_eq : ∀ t ∈ Set.Icc y (2 * y),
      deriv (fun s => (1 : ℝ) / Real.log s) t = -(1 : ℝ) / (t * (Real.log t) ^ 2) :=
    fun t ht => (hasDerivAt_inv_log (lt_of_lt_of_le hy_gt1 ht.1)).deriv
  have hg_cont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * (Real.log t) ^ 2)) (Set.Icc y (2 * y)) :=
    continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht => by
      change t ≠ 0; linarith [ht.1]).pow 2)) fun t ht =>
      mul_ne_zero (by linarith [ht.1])
        (pow_ne_zero 2 (ne_of_gt (Real.log_pos (lt_of_lt_of_le hy_gt1 ht.1))))
  have hcont_f' : ContinuousOn (deriv (fun s => (1 : ℝ) / Real.log s)) (Set.Icc y (2 * y)) :=
    (hg_cont.neg).congr fun t ht => by rw [hderiv_eq t ht]; simp [neg_div]
  have hps := sum_primes_Ioc_log_mul_eq hy_pos.le (by linarith) hdiff_f hcont_f'
  have hcard_eq : (((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ) =
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime, (1 / Real.log (p : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hlogp : Real.log (p : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < p by omega)))
    rw [Nat.cast_one, one_div_mul_cancel hlogp]
  rw [hcard_eq, hps]
  have hInt_rw : ∫ t in y..(2 * y), θ t * deriv (fun s => (1 : ℝ) / Real.log s) t =
      -(∫ t in y..(2 * y), θ t / (t * (Real.log t) ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [hderiv_eq t ht]; ring
  rw [hInt_rw, sub_neg_eq_add]
  have hθ_int_pos : 0 ≤ ∫ t in y..(2 * y), θ t / (t * (Real.log t) ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht =>
      div_nonneg (Chebyshev.theta_nonneg t)
        (mul_nonneg (hy_pos.le.trans ht.1) (sq_nonneg _))
  have hcont_θ_div : IntervalIntegrable (fun t => θ t / (t * (Real.log t) ^ 2)) volume y (2 * y) :=
    (intervalIntegrable_theta_mul hy_pos.le (by linarith) hg_cont).congr fun t _ => by ring
  have hθ_int_bd : ∫ t in y..(2 * y), θ t / (t * (Real.log t) ^ 2) ≤ (1 + δ) * (y / (Real.log y) ^ 2) := by
    calc ∫ t in y..(2 * y), θ t / (t * (Real.log t) ^ 2)
        ≤ ∫ _ in y..(2 * y), (1 + δ) / (Real.log y) ^ 2 := by
          refine intervalIntegral.integral_mono_on (by linarith) hcont_θ_div intervalIntegrable_const fun t ht => ?_
          have hθt : θ t ≤ (1 + δ) * t := by linarith [(abs_le.mp (hY₁ t (hy_Y1.trans ht.1))).2]
          have htpos : 0 < t := lt_of_lt_of_le hy_pos ht.1
          have hlogt : Real.log y ≤ Real.log t := Real.log_le_log hy_pos ht.1
          calc θ t / (t * (Real.log t) ^ 2)
              ≤ ((1 + δ) * t) / (t * (Real.log t) ^ 2) := by gcongr
            _ = (1 + δ) / (Real.log t) ^ 2 := by field_simp [ne_of_gt htpos]
            _ ≤ (1 + δ) / (Real.log y) ^ 2 := by gcongr
      _ = (1 + δ) * (y / (Real.log y) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hθ2y := abs_le.mp (hY₁ (2 * y) (by linarith))
  have hθy := abs_le.mp (hY₁ y hy_Y1)
  have hinv_eta : 1 / Real.log y ≤ η / 8 := by
    rw [div_le_div_iff₀ hlogy_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [(div_le_iff₀ hη).mp hlogy_eta]
  have hlo : 1 - η < (Real.log y / y) * (θ (2 * y) * (1 / Real.log (2 * y)) - θ y * (1 / Real.log y) +
      ∫ t in y..(2 * y), θ t / (t * (Real.log t) ^ 2)) := by
    have h1 : (1 - δ) * (2 * y) / Real.log (2 * y) ≤ θ (2 * y) * (1 / Real.log (2 * y)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith [hθ2y.1]) hlog2y_pos.le
    have h2 : θ y * (1 / Real.log y) ≤ (1 + δ) * y / Real.log y := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith [hθy.2]) hlogy_pos.le
    have hstep : (1 - δ) * 2 * (Real.log y / Real.log (2 * y)) - (1 + δ) ≤
        (Real.log y / y) * (θ (2 * y) * (1 / Real.log (2 * y)) - θ y * (1 / Real.log y) +
          ∫ t in y..(2 * y), θ t / (t * (Real.log t) ^ 2)) := by
      have heq : (1 - δ) * 2 * (Real.log y / Real.log (2 * y)) - (1 + δ) =
          (Real.log y / y) * ((1 - δ) * (2 * y) / Real.log (2 * y) - (1 + δ) * y / Real.log y) := by
        field_simp [ne_of_gt hy_pos, ne_of_gt hlogy_pos]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith [h1, h2, hθ_int_pos]) (div_nonneg hlogy_pos.le hy_pos.le)
    have hrat : 1 - 1 / Real.log y ≤ Real.log y / Real.log (2 * y) := by
      rw [le_div_iff₀ hlog2y_pos]
      have hnn : 0 ≤ 1 - 1 / Real.log y := by
        linarith [(div_le_one hlogy_pos).mpr (show 1 ≤ Real.log y by linarith)]
      have hm := mul_le_mul_of_nonneg_left hlog2y_le hnn
      have heq : (1 - 1 / Real.log y) * (Real.log y + 1) = Real.log y - 1 / Real.log y := by
        field_simp [ne_of_gt hlogy_pos]; ring
      linarith [div_pos one_pos hlogy_pos]
    have hmul := mul_le_mul_of_nonneg_left hrat (show 0 ≤ (1 - δ) * 2 by linarith)
    nlinarith
  have hhi : (Real.log y / y) * (θ (2 * y) * (1 / Real.log (2 * y)) - θ y * (1 / Real.log y) +
      ∫ t in y..(2 * y), θ t / (t * (Real.log t) ^ 2)) < 1 + η := by
    have h1 : θ (2 * y) * (1 / Real.log (2 * y)) ≤ (1 + δ) * (2 * y) / Real.log y := by
      rw [mul_one_div]
      exact (div_le_div_of_nonneg_right (by linarith [hθ2y.2]) hlog2y_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hlogy_pos hlog2y_ge)
    have h2 : (1 - δ) * y / Real.log y ≤ θ y * (1 / Real.log y) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith [hθy.1]) hlogy_pos.le
    have hstep : (Real.log y / y) * (θ (2 * y) * (1 / Real.log (2 * y)) - θ y * (1 / Real.log y) +
          ∫ t in y..(2 * y), θ t / (t * (Real.log t) ^ 2)) ≤
        (1 + δ) * 2 - (1 - δ) + (1 + δ) / Real.log y := by
      calc (Real.log y / y) * (θ (2 * y) * (1 / Real.log (2 * y)) - θ y * (1 / Real.log y) +
              ∫ t in y..(2 * y), θ t / (t * (Real.log t) ^ 2))
          ≤ (Real.log y / y) * ((1 + δ) * (2 * y) / Real.log y - (1 - δ) * y / Real.log y +
              (1 + δ) * (y / (Real.log y) ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith [h1, h2, hθ_int_bd]) (div_nonneg hlogy_pos.le hy_pos.le)
        _ = (1 + δ) * 2 - (1 - δ) + (1 + δ) / Real.log y := by
            field_simp [ne_of_gt hy_pos, ne_of_gt hlogy_pos]
    have h3 : (1 + δ) / Real.log y ≤ (9 / 8) * (η / 8) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (by linarith) hinv_eta (div_nonneg zero_le_one hlogy_pos.le) (by norm_num)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Uniform Chebyshev upper bound on `(y, 2y]` from `tendsto_prime_dyadic_count`. -/
lemma exists_prime_dyadic_upper :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      (((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ) ≤ 2 * y / Real.log y := by
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.mp tendsto_prime_dyadic_count 1 one_pos
  refine ⟨max Y₁ 2, le_max_right _ _, fun y hy => ?_⟩
  have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hY₁ y ((le_max_left _ _).trans hy))).2
  have hy2 : 2 ≤ y := (le_max_right _ _).trans hy
  have hypos : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have h2 : (Real.log y / y) * (((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ) ≤ 1 + 1 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg hypos.le hlogy.le)
  have hcancel : (y / Real.log y) *
      ((Real.log y / y) * (((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ)) =
      (((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ) := by
    field_simp [ne_of_gt hypos, ne_of_gt hlogy]
  rw [hcancel] at hmul
  linarith [show (y / Real.log y) * (1 + 1) = 2 * y / Real.log y by ring]

/-- Uniform Chebyshev upper bound on `[y, 2y]`. -/
lemma exists_prime_dyadic_Icc_upper :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      (((Finset.Icc ⌈y⌉₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ) ≤ 3 * y / Real.log y := by
  obtain ⟨Y₀, hY₀_ge2, hY₀⟩ := exists_prime_dyadic_upper
  refine ⟨Y₀, hY₀_ge2, fun y hy => ?_⟩
  have hy2 : 2 ≤ y := hY₀_ge2.trans hy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hsub : (Finset.Icc ⌈y⌉₊ ⌊2 * y⌋₊).filter Nat.Prime ⊆
      insert ⌊y⌋₊ ((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime) := by
    intro p hp
    have ⟨hIcc, hpp⟩ := Finset.mem_filter.mp hp
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
    have hge : ⌊y⌋₊ ≤ p := Nat.floor_le_of_le (Nat.ceil_le.mp hlo)
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact Finset.mem_insert.mpr (Or.inl heq.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hhi⟩, hpp⟩))
  have hcard : (((Finset.Icc ⌈y⌉₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ) ≤
      (((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h1_le : (1 : ℝ) ≤ y / Real.log y :=
    (one_le_div hlogy).mpr (by linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith)])
  linarith [hY₀ y hy, show 2 * y / Real.log y + y / Real.log y = 3 * y / Real.log y by ring]

/-- **Mertens interval asymptotic from `MediumPNT`**: for `0 < a ≤ b`,
`∑_{x^a < p ≤ x^b} 1 / p → log (b / a)` as `x → ∞`. -/
theorem tendsto_sum_inv_prime_rpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℝ =>
      ∑ p ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (Real.log (b / a))) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let L : ℝ := Real.log (b / a)
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div ha).mpr hab)
  let δ : ℝ := min (η / (4 * (L + 1))) (1 / 2)
  have hδ : 0 < δ := lt_min (div_pos hη (by linarith)) (by norm_num)
  have hδ_eta : δ * L ≤ η / 4 := by
    have h1 : δ ≤ η / (4 * (L + 1)) := min_le_left _ _
    have h2 : δ * L ≤ δ * (L + 1) := by nlinarith
    have h3 : δ * (L + 1) ≤ η / 4 := by
      have := (le_div_iff₀ (show 0 < 4 * (L + 1) by linarith)).mp h1; linarith
    linarith
  have hδ_small : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (eventually_abs_theta_sub_le hδ)
  let X₀ : ℝ := max (max ((max Y₁ 2) ^ (1 / a)) (Real.exp (8 / (a * η)))) (Real.exp (2 / a))
  refine ⟨X₀, fun x hx => ?_⟩
  have hx_exp2 : Real.exp (2 / a) ≤ x := (le_max_right _ _).trans hx
  have hx_expη : Real.exp (8 / (a * η)) ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx_Y1pow : (max Y₁ 2) ^ (1 / a) ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_exp2
  have hx_gt1 : 1 < x := lt_of_lt_of_le
    (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx_exp2
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hlogxa : Real.log (x ^ a) = a * Real.log x := by
    rw [Real.rpow_def_of_pos hx_pos, Real.log_exp, mul_comm]
  have hlogxb : Real.log (x ^ b) = b * Real.log x := by
    rw [Real.rpow_def_of_pos hx_pos, Real.log_exp, mul_comm]
  have hxa_ge : max Y₁ 2 ≤ x ^ a := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hx_Y1pow ha.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one] at h1
  have hxa_gt1 : 1 < x ^ a := lt_of_lt_of_le (by norm_num) ((le_max_right Y₁ 2).trans hxa_ge)
  have hxa_pos : 0 < x ^ a := lt_trans zero_lt_one hxa_gt1
  have hxa_le_xb : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx_gt1.le hab
  have hxb_pos : 0 < x ^ b := lt_of_lt_of_le hxa_pos hxa_le_xb
  have hxa_Y1 : Y₁ ≤ x ^ a := (le_max_left Y₁ 2).trans hxa_ge
  have hlogxa_eta : 8 / η ≤ a * Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_expη
    rw [Real.log_exp] at this
    rw [div_le_iff₀ hη]
    have h2 := (div_le_iff₀ (mul_pos ha hη)).mp this; linarith
  have hinv_eta : 1 / (a * Real.log x) ≤ η / 8 := by
    rw [div_le_div_iff₀ (mul_pos ha hlogx_pos) (by norm_num : (0 : ℝ) < 8)]
    linarith [(div_le_iff₀ hη).mp hlogxa_eta]
  have hdiff_f : ∀ t ∈ Set.Icc (x ^ a) (x ^ b),
      DifferentiableAt ℝ (fun s => (1 : ℝ) / (s * Real.log s)) t :=
    fun t ht => (hasDerivAt_inv_mul_log (lt_of_lt_of_le hxa_gt1 ht.1)).differentiableAt
  let g1 : ℝ → ℝ := fun t => 1 / (t * Real.log t)
  let g2 : ℝ → ℝ := fun t => 1 / (t * (Real.log t) ^ 2)
  have hderiv_eq : ∀ t ∈ Set.Icc (x ^ a) (x ^ b),
      deriv (fun s => (1 : ℝ) / (s * Real.log s)) t =
        -(1 / (t ^ 2 * Real.log t) + 1 / (t ^ 2 * (Real.log t) ^ 2)) :=
    fun t ht => (hasDerivAt_inv_mul_log (lt_of_lt_of_le hxa_gt1 ht.1)).deriv
  have hcont_g : ContinuousOn (fun t : ℝ => 1 / (t ^ 2 * Real.log t) + 1 / (t ^ 2 * (Real.log t) ^ 2))
      (Set.Icc (x ^ a) (x ^ b)) :=
    (continuousOn_const.div ((continuousOn_id.pow 2).mul (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc (x ^ a) (x ^ b)) => by
      change t ≠ 0; linarith [ht.1])) fun t (ht : t ∈ Set.Icc (x ^ a) (x ^ b)) =>
        mul_ne_zero (pow_ne_zero 2 (show t ≠ 0 by linarith [ht.1]))
          (ne_of_gt (Real.log_pos (lt_of_lt_of_le hxa_gt1 ht.1)))).add
    (continuousOn_const.div ((continuousOn_id.pow 2).mul ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc (x ^ a) (x ^ b)) => by
      change t ≠ 0; linarith [ht.1]).pow 2)) fun t (ht : t ∈ Set.Icc (x ^ a) (x ^ b)) =>
        mul_ne_zero (pow_ne_zero 2 (show t ≠ 0 by linarith [ht.1]))
          (pow_ne_zero 2 (ne_of_gt (Real.log_pos (lt_of_lt_of_le hxa_gt1 ht.1)))))
  have hcont_f' : ContinuousOn (deriv (fun s => (1 : ℝ) / (s * Real.log s))) (Set.Icc (x ^ a) (x ^ b)) :=
    hcont_g.neg.congr fun t ht => hderiv_eq t ht
  have hps := sum_primes_Ioc_log_mul_eq hxa_pos.le hxa_le_xb hdiff_f hcont_f'
  have hsum_eq : ∑ p ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        (1 / ((p : ℝ) * Real.log (p : ℝ))) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hlogp : Real.log (p : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < p by omega)))
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hlogp, hpne]
  rw [hsum_eq, hps]
  have hInt_rw : ∫ t in (x ^ a)..(x ^ b), θ t * deriv (fun s => (1 : ℝ) / (s * Real.log s)) t =
      -(∫ t in (x ^ a)..(x ^ b), θ t * (1 / (t ^ 2 * Real.log t) + 1 / (t ^ 2 * (Real.log t) ^ 2))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hxa_le_xb] at ht
    rw [hderiv_eq t ht]; ring
  rw [hInt_rw, sub_neg_eq_add]
  have hg1_cont : ContinuousOn g1 (Set.Icc (x ^ a) (x ^ b)) :=
    continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => by
      change t ≠ 0; linarith [ht.1])) fun t ht =>
        mul_ne_zero (by linarith [ht.1]) (ne_of_gt (Real.log_pos (lt_of_lt_of_le hxa_gt1 ht.1)))
  have hg2_cont : ContinuousOn g2 (Set.Icc (x ^ a) (x ^ b)) :=
    continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht => by
      change t ≠ 0; linarith [ht.1]).pow 2)) fun t ht =>
        mul_ne_zero (by linarith [ht.1])
          (pow_ne_zero 2 (ne_of_gt (Real.log_pos (lt_of_lt_of_le hxa_gt1 ht.1))))
  have hg1_int : ∫ t in (x ^ a)..(x ^ b), g1 t = L := by
    rw [integral_one_div_mul_log_eq hxa_gt1 hxa_le_xb, hlogxa, hlogxb]
    congr 1; field_simp [ne_of_gt hlogx_pos]
  have hg2_int_bd : ∫ t in (x ^ a)..(x ^ b), g2 t ≤ 1 / (a * Real.log x) := by
    rw [integral_one_div_mul_log_sq_eq hxa_gt1 hxa_le_xb, hlogxa, hlogxb]
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have : 0 ≤ 1 / (b * Real.log x) := div_nonneg zero_le_one (mul_pos hb hlogx_pos).le
    linarith
  have hg2_int_nn : 0 ≤ ∫ t in (x ^ a)..(x ^ b), g2 t :=
    intervalIntegral.integral_nonneg hxa_le_xb fun t ht => by
      have : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hxa_gt1 ht.1)
      have : 0 < t := lt_of_lt_of_le hxa_pos ht.1
      positivity
  have hθ_int_eq : IntervalIntegrable
      (fun t => θ t * (1 / (t ^ 2 * Real.log t) + 1 / (t ^ 2 * (Real.log t) ^ 2)))
      volume (x ^ a) (x ^ b) :=
    intervalIntegrable_theta_mul hxa_pos.le hxa_le_xb hcont_g
  have hG_int : IntervalIntegrable (fun t => g1 t + g2 t) volume (x ^ a) (x ^ b) :=
    (hg1_cont.add hg2_cont).intervalIntegrable_of_Icc hxa_le_xb
  have hG_eq : ∫ t in (x ^ a)..(x ^ b), (g1 t + g2 t) = L + ∫ t in (x ^ a)..(x ^ b), g2 t := by
    rw [intervalIntegral.integral_add (hg1_cont.intervalIntegrable_of_Icc hxa_le_xb)
      (hg2_cont.intervalIntegrable_of_Icc hxa_le_xb), hg1_int]
  have hInt_lo : (1 - δ) * (L + ∫ t in (x ^ a)..(x ^ b), g2 t) ≤
      ∫ t in (x ^ a)..(x ^ b), θ t * (1 / (t ^ 2 * Real.log t) + 1 / (t ^ 2 * (Real.log t) ^ 2)) := by
    rw [← hG_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxa_le_xb (hG_int.const_mul _) hθ_int_eq fun t ht => ?_
    have hθt : (1 - δ) * t ≤ θ t := by linarith [(abs_le.mp (hY₁ t (hxa_Y1.trans ht.1))).1]
    have htpos : 0 < t := lt_of_lt_of_le hxa_pos ht.1
    have hlogt : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hxa_gt1 ht.1)
    have hfac : t * (1 / (t ^ 2 * Real.log t) + 1 / (t ^ 2 * (Real.log t) ^ 2)) = g1 t + g2 t := by
      dsimp only [g1, g2]; field_simp [ne_of_gt htpos, ne_of_gt hlogt]
    rw [← hfac, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hθt (by positivity)
  have hInt_hi : ∫ t in (x ^ a)..(x ^ b), θ t * (1 / (t ^ 2 * Real.log t) + 1 / (t ^ 2 * (Real.log t) ^ 2)) ≤
      (1 + δ) * (L + ∫ t in (x ^ a)..(x ^ b), g2 t) := by
    rw [← hG_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxa_le_xb hθ_int_eq (hG_int.const_mul _) fun t ht => ?_
    have hθt : θ t ≤ (1 + δ) * t := by linarith [(abs_le.mp (hY₁ t (hxa_Y1.trans ht.1))).2]
    have htpos : 0 < t := lt_of_lt_of_le hxa_pos ht.1
    have hlogt : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hxa_gt1 ht.1)
    have hfac : t * (1 / (t ^ 2 * Real.log t) + 1 / (t ^ 2 * (Real.log t) ^ 2)) = g1 t + g2 t := by
      dsimp only [g1, g2]; field_simp [ne_of_gt htpos, ne_of_gt hlogt]
    rw [← hfac, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hθt (by positivity)
  have hbd_b : 0 ≤ θ (x ^ b) * (1 / (x ^ b * Real.log (x ^ b))) ∧
      θ (x ^ b) * (1 / (x ^ b * Real.log (x ^ b))) ≤ 2 / (a * Real.log x) := by
    have hθb := abs_le.mp (hY₁ (x ^ b) (hxa_Y1.trans hxa_le_xb))
    have hlogxb_pos : 0 < Real.log (x ^ b) := by rw [hlogxb]; nlinarith
    refine ⟨mul_nonneg (Chebyshev.theta_nonneg _) (by positivity), ?_⟩
    calc θ (x ^ b) * (1 / (x ^ b * Real.log (x ^ b)))
        ≤ ((1 + δ) * x ^ b) * (1 / (x ^ b * Real.log (x ^ b))) :=
          mul_le_mul_of_nonneg_right (by linarith [hθb.2]) (by positivity)
      _ = (1 + δ) / (b * Real.log x) := by rw [hlogxb]; field_simp [ne_of_gt hxb_pos]
      _ ≤ 2 / (a * Real.log x) :=
          div_le_div₀ (by norm_num) (by linarith) (mul_pos ha hlogx_pos) (by nlinarith)
  have hbd_a : 0 ≤ θ (x ^ a) * (1 / (x ^ a * Real.log (x ^ a))) ∧
      θ (x ^ a) * (1 / (x ^ a * Real.log (x ^ a))) ≤ 2 / (a * Real.log x) := by
    have hθa := abs_le.mp (hY₁ (x ^ a) hxa_Y1)
    have hlogxa_pos : 0 < Real.log (x ^ a) := by rw [hlogxa]; positivity
    refine ⟨mul_nonneg (Chebyshev.theta_nonneg _) (by positivity), ?_⟩
    calc θ (x ^ a) * (1 / (x ^ a * Real.log (x ^ a)))
        ≤ ((1 + δ) * x ^ a) * (1 / (x ^ a * Real.log (x ^ a))) :=
          mul_le_mul_of_nonneg_right (by linarith [hθa.2]) (by positivity)
      _ = (1 + δ) / (a * Real.log x) := by rw [hlogxa]; field_simp [ne_of_gt hxa_pos]
      _ ≤ 2 / (a * Real.log x) := by gcongr; linarith
  have h2η : 2 / (a * Real.log x) ≤ η / 4 := by
    rw [div_eq_mul_one_div]; linarith
  have hJ : ∫ t in (x ^ a)..(x ^ b), g2 t ≤ η / 8 := hg2_int_bd.trans hinv_eta
  have hδJ : δ * (∫ t in (x ^ a)..(x ^ b), g2 t) ≤ 1 / 2 * (η / 8) :=
    mul_le_mul hδ_small hJ hg2_int_nn (by norm_num)
  have hδJ0 : 0 ≤ δ * (∫ t in (x ^ a)..(x ^ b), g2 t) := mul_nonneg hδ.le hg2_int_nn
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hbd_a.2, hbd_b.1]
  · linarith [hbd_a.1, hbd_b.2]

end GEHPrimeGaps.Sieve
