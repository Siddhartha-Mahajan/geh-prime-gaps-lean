/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.PrimePNTBounds
public import GEHPrimeGaps.Sieve.Interfaces

/-!
# The prime number theorem on shifted dyadic windows

Proves `ChebyshevWindow`, that is `∑_{x + h ≤ p ≤ 2x + h} log p ∼ x` for every fixed `h`, from
`θ(y) / y → 1`.
-/

@[expose] public section

open Filter Finset Topology
open scoped Chebyshev

namespace GEHPrimeGaps

/-- If `u x / x → c` and `u x → ∞`, then `θ (u x) / x → c`. -/
private lemma tendsto_theta_comp_div {u : ℝ → ℝ} {c : ℝ} (hu : Tendsto u atTop atTop)
    (huc : Tendsto (fun x => u x / x) atTop (𝓝 c)) :
    Tendsto (fun x => θ (u x) / x) atTop (𝓝 c) := by
  have h := (Sieve.tendsto_theta_div_self.comp hu).mul huc
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with x hx
  exact div_mul_div_cancel₀ hx.ne'

/-- `(x + c) / x → 1` as `x → ∞`. -/
private lemma tendsto_add_const_div_self (c : ℝ) :
    Tendsto (fun x : ℝ => (x + c) / x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 + c * x⁻¹) atTop (𝓝 (1 + c * 0)) :=
    (tendsto_inv_atTop_zero.const_mul c).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  rw [add_div, div_self hx, div_eq_mul_inv]

/-- A sum of `chebyshevTheta` over `(a, b]` is a difference of values of `θ`. -/
private lemma sum_Ioc_chebyshevTheta {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ioc a b, chebyshevTheta m = θ b - θ a := by
  have key : ∀ n : ℕ, θ n = ∑ m ∈ Finset.Ioc 0 n, chebyshevTheta m := by
    intro n
    rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
    rfl
  rw [key a, key b, ← Finset.sum_Ioc_consecutive chebyshevTheta (Nat.zero_le a) hab,
    add_sub_cancel_left]

/-- The window sum as a difference of values of `θ`. -/
private lemma windowSum_chebyshevTheta (h : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    windowSum h x chebyshevTheta =
      θ (2 * x + h) - θ ((⌈x + (h : ℝ)⌉₊ - 1 : ℕ) : ℝ) := by
  have hpos : 0 < x + (h : ℝ) := by positivity
  have hN : 1 ≤ ⌈x + (h : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hNM : ⌈x + (h : ℝ)⌉₊ - 1 ≤ ⌊2 * x + (h : ℝ)⌋₊ := by
    have h1 : ⌈x + (h : ℝ)⌉₊ ≤ ⌊x + (h : ℝ)⌋₊ + 1 := Nat.ceil_le_floor_add_one _
    have h2 : ⌊x + (h : ℝ)⌋₊ ≤ ⌊2 * x + (h : ℝ)⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hset : Finset.Icc ⌈x + (h : ℝ)⌉₊ ⌊2 * x + (h : ℝ)⌋₊ =
      Finset.Ioc (⌈x + (h : ℝ)⌉₊ - 1) ⌊2 * x + (h : ℝ)⌋₊ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [windowSum, hset, sum_Ioc_chebyshevTheta hNM,
    ← Chebyshev.theta_eq_theta_coe_floor]

/-- **The prime number theorem on shifted dyadic windows.** -/
theorem chebyshevWindow : ChebyshevWindow := by
  intro h
  have hupper : Tendsto (fun x : ℝ => θ (2 * x + h) / x) atTop (𝓝 2) := by
    refine tendsto_theta_comp_div
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop two_pos)) ?_
    have h1 : Tendsto (fun x : ℝ => 2 * ((x + (h : ℝ) / 2) / x)) atTop (𝓝 (2 * 1)) :=
      (tendsto_add_const_div_self _).const_mul 2
    rw [mul_one] at h1
    exact h1.congr fun x => by ring
  have hlower : Tendsto (fun x : ℝ => θ ((⌈x + (h : ℝ)⌉₊ - 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
    have hbounds : ∀ x : ℝ, 1 ≤ x →
        x + ((h : ℝ) - 1) ≤ ((⌈x + (h : ℝ)⌉₊ - 1 : ℕ) : ℝ) ∧
          ((⌈x + (h : ℝ)⌉₊ - 1 : ℕ) : ℝ) ≤ x + (h : ℝ) := by
      intro x hx
      have hpos : 0 < x + (h : ℝ) := by positivity
      have hN : 1 ≤ ⌈x + (h : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
      rw [Nat.cast_sub hN, Nat.cast_one]
      constructor
      · linarith [Nat.le_ceil (x + (h : ℝ))]
      · linarith [Nat.ceil_lt_add_one hpos.le]
    refine tendsto_theta_comp_div ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_
        (tendsto_atTop_add_const_right _ ((h : ℝ) - 1) tendsto_id)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact (hbounds x hx).1
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_add_const_div_self ((h : ℝ) - 1)) (tendsto_add_const_div_self (h : ℝ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_le_div_of_nonneg_right (hbounds x hx).1 (by linarith)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_le_div_of_nonneg_right (hbounds x hx).2 (by linarith)
  have hsub := hupper.sub hlower
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [windowSum_chebyshevTheta h hx, sub_div]

end GEHPrimeGaps
