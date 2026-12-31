/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces2
public import GEHPrimeGaps.Arithmetic.DivisorBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Polymath8b Proposition 2.7: `GEH[ϑ]` implies `EH[ϑ]`

`GEHPrimeGaps.thetaLevelU_of_cutoff` derives `ThetaLevelU ϑ` from `GEHCutoff ϑ` and the
Siegel–Walfisz theorem.

With `u = x^ε₀`, `ε₀ = (1 - ϑ) / 4`, Vaughan's identity reads
`Λ = Λ_{≤u} + μ_{≤u} ⋆ log - Λ_{≤u} ⋆ μ_{≤u} ⋆ 1 + (Λ_{>u} ⋆ 1) ⋆ μ_{>u}`.
On the window `[x, 3x]` the first term vanishes, the next two are sums of fewer than `x^(2ε₀)`
monotone progressions, and the last is the convolution handled by `GEHCutoff`. The difference
`Λ - θ` lives on proper prime powers, and is bounded by counting pairs of `i`-th powers in the
same residue class.
-/

@[expose] public section

open Filter Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace GEHPrimeGaps

namespace ThetaLevelProof

/-! ### 0. Powers of `log x` against powers of `x` -/

lemma eventually_log_rpow_le (k : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop k hδ).bound one_pos
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have h1 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h2 : 0 ≤ x := le_trans zero_le_one hx1
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg h1 _),
    Real.norm_of_nonneg (Real.rpow_nonneg h2 _), one_mul] at hx

lemma eventually_rpow_mul_log_le {σ : ℝ} (hσ : σ < 1) (k A : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ σ * (Real.log x) ^ k ≤ x * (Real.log x) ^ (-A) := by
  filter_upwards [eventually_log_rpow_le (k + A) (sub_pos.mpr hσ),
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have h := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0.le σ)
  rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one, Real.rpow_add hl, ← mul_assoc] at h
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
  exact h

/-! ### 1. Residue classes -/

/-- Multiplication by a unit moves a residue class to a residue class. -/
lemma exists_mul_mod_eq_iff {q j a : ℕ} (hq : 0 < q) (hj : Nat.Coprime j q)
    (ha : Nat.Coprime a q) :
    ∃ b : ℕ, Nat.Coprime b q ∧ ∀ d : ℕ, (j * d) % q = a % q ↔ d % q = b % q := by
  haveI : NeZero q := ⟨hq.ne'⟩
  set v : (ZMod q)ˣ := ZMod.unitOfCoprime j hj with hv
  set w : (ZMod q)ˣ := ZMod.unitOfCoprime a ha * v⁻¹ with hw
  refine ⟨(w : ZMod q).val, ZMod.val_coe_unit_coprime w, fun d => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val,
    Nat.cast_mul]
  have hvj : (v : ZMod q) = (j : ZMod q) := ZMod.coe_unitOfCoprime j hj
  have hwa : (w : ZMod q) = (a : ZMod q) * ((v⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    rw [hw, Units.val_mul, ZMod.coe_unitOfCoprime]
  rw [hwa, ← hvj]
  constructor
  · intro h
    rw [← h, mul_comm (v : ZMod q), mul_assoc, Units.mul_inv, mul_one]
  · intro h
    rw [h, mul_left_comm, Units.mul_inv, mul_one]

/-- Sums of a nonnegative monotone function over two residue classes in an interval differ by at
most one term. -/
lemma residue_sum_le {g : ℕ → ℝ} (hg : Monotone g) (h0 : ∀ k, 0 ≤ g k) {K₁ K₂ q : ℕ}
    (hq : 0 < q) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k ∈ Icc K₁ K₂, g k ≤ M) (r s : ℕ) :
    ∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = r % q), g k ≤
      (∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = s % q), g k) + M := by
  haveI : NeZero q := ⟨hq.ne'⟩
  set R := (Icc K₁ K₂).filter (fun k => k % q = r % q) with hR
  set S := (Icc K₁ K₂).filter (fun k => k % q = s % q) with hS
  rcases R.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    exact add_nonneg (sum_nonneg fun k _ => h0 k) hM0
  set m := R.max' h with hm
  have hmR : m ∈ R := R.max'_mem h
  have hmR' : (K₁ ≤ m ∧ m ≤ K₂) ∧ m % q = r % q := by
    simpa only [hR, mem_filter, mem_Icc] using hmR
  set d : ℕ := ((s : ZMod q) - (r : ZMod q)).val with hd
  have hdq : d < q := ZMod.val_lt _
  have hsub : (R.erase m).image (fun k => k + d) ⊆ S := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    obtain ⟨hkm, hkR⟩ := mem_erase.mp hk
    have hlt : k < m := lt_of_le_of_ne (R.le_max' k hkR) hkm
    have hkR' : (K₁ ≤ k ∧ k ≤ K₂) ∧ k % q = r % q := by
      simpa only [hR, mem_filter, mem_Icc] using hkR
    have hmod : k % q = m % q := hkR'.2.trans hmR'.2.symm
    have hdvd : q ∣ m - k := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    have hle : q ≤ m - k := Nat.le_of_dvd (by omega) hdvd
    rw [hS, mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    have hkr : (k : ZMod q) = (r : ZMod q) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hkR'.2
    rw [Nat.cast_add, hd, ZMod.natCast_zmod_val, hkr]
    ring
  have h1 : ∑ k ∈ R.erase m, g k ≤ ∑ j ∈ S, g j := by
    calc ∑ k ∈ R.erase m, g k ≤ ∑ k ∈ R.erase m, g (k + d) :=
          sum_le_sum fun k _ => hg (Nat.le_add_right _ _)
      _ = ∑ j ∈ (R.erase m).image (fun k => k + d), g j := by
          rw [sum_image]
          intro a _ b _ hab
          exact Nat.add_right_cancel hab
      _ ≤ ∑ j ∈ S, g j := sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => h0 j
  have h2 : g m ≤ M := hM m (mem_Icc.mpr hmR'.1)
  rw [← sum_erase_add R g hmR]
  linarith

/-- A monotone progression differs from its average over the reduced classes by at most one term. -/
lemma abs_residue_sub_average_le {g : ℕ → ℝ} (hg : Monotone g) (h0 : ∀ k, 0 ≤ g k)
    {K₁ K₂ q : ℕ} (hq : 0 < q) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k ∈ Icc K₁ K₂, g k ≤ M) (a : ℕ) :
    |(∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = a % q), g k) -
      (1 / (q.totient : ℝ)) * ∑ k ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k q), g k| ≤ M := by
  set U := (range q).filter (fun u => q.Coprime u) with hU
  have hUcard : U.card = q.totient := by rw [Nat.totient_eq_card_coprime]
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfib : ∑ k ∈ (Icc K₁ K₂).filter (fun k => Nat.Coprime k q), g k =
      ∑ u ∈ U, ∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = u % q), g k := by
    rw [← sum_fiberwise_of_maps_to (s := (Icc K₁ K₂).filter (fun k => Nat.Coprime k q))
      (t := U) (g := fun k => k % q)]
    · refine sum_congr rfl fun u hu => sum_congr ?_ fun _ _ => rfl
      rw [hU, mem_filter, mem_range] at hu
      ext k
      simp only [mem_filter]
      rw [Nat.mod_eq_of_lt hu.1]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        have h4 : Nat.gcd q k = 1 := by
          rw [Nat.gcd_rec, h3]
          exact Nat.Coprime.symm hu.2
        exact Nat.Coprime.symm h4
    · intro k hk
      rw [mem_filter] at hk
      rw [hU, mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hq, ?_⟩
      have h4 : Nat.gcd (k % q) q = 1 := by
        rw [← Nat.gcd_rec]
        exact Nat.Coprime.symm hk.2
      exact Nat.Coprime.symm h4
  set Sa := ∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = a % q), g k with hSa
  have h1 : (q.totient : ℝ) * Sa ≤
      (∑ u ∈ U, ∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = u % q), g k) + q.totient * M := by
    have := sum_le_sum (s := U) (f := fun _ => Sa)
      (g := fun u => (∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = u % q), g k) + M)
      fun u _ => residue_sum_le hg h0 hq hM0 hM a u
    simpa only [sum_const, sum_add_distrib, nsmul_eq_mul, hUcard] using this
  have h2 : (∑ u ∈ U, ∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = u % q), g k) ≤
      q.totient * Sa + q.totient * M := by
    have := sum_le_sum (s := U) (g := fun _ => Sa + M)
      (f := fun u => ∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = u % q), g k)
      fun u _ => residue_sum_le hg h0 hq hM0 hM u a
    simpa only [sum_const, nsmul_eq_mul, hUcard, mul_add] using this
  rw [hfib]
  set T := ∑ u ∈ U, ∑ k ∈ (Icc K₁ K₂).filter (fun k => k % q = u % q), g k
  have key : Sa - 1 / (q.totient : ℝ) * T = ((q.totient : ℝ) * Sa - T) / q.totient := by
    field_simp
  rw [key, abs_div, abs_of_pos hφ, div_le_iff₀ hφ, abs_le]
  constructor <;> linarith

/-! ### 2. Type I sums -/

/-- The convolution of coefficients supported on `[1, D]` with a smooth factor, cut to a
window. -/
noncomputable def typeI (c : ℕ → ℝ) (D : ℕ) (g : ℕ → ℝ) (X₁ X₂ : ℝ) (n : ℕ) : ℝ :=
  if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then ∑ d ∈ Icc 1 D, if d ∣ n then c d * g (n / d) else 0
  else 0

/-- The multiples of `d` in a window, weighted by `g (n / d)`. -/
noncomputable def typeIPiece (g : ℕ → ℝ) (X₁ X₂ : ℝ) (d n : ℕ) : ℝ :=
  if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ ∧ d ∣ n then g (n / d) else 0

lemma mem_Icc_of_window {n : ℕ} {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (h1 : X₁ ≤ (n : ℝ))
    (h2 : (n : ℝ) ≤ X₂) : n ∈ Icc 1 ⌊X₂⌋₊ := by
  have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hX₁ h1
  have hn' : 0 < n := by exact_mod_cast hn
  exact mem_Icc.mpr ⟨hn', Nat.le_floor h2⟩

lemma typeIPiece_supp {g : ℕ → ℝ} {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (d n : ℕ)
    (h : typeIPiece g X₁ X₂ d n ≠ 0) : n ∈ Icc 1 ⌊X₂⌋₊ := by
  unfold typeIPiece at h
  split_ifs at h with hw
  · exact mem_Icc_of_window hX₁ hw.1 hw.2.1
  · exact absurd rfl h

lemma abs_discrepancy_typeIPiece_le {g : ℕ → ℝ} (hg : Monotone g) (h0 : ∀ k, 0 ≤ g k)
    {X₁ X₂ M : ℝ} (hX₁ : 0 < X₁) (hM0 : 0 ≤ M) (hM : ∀ k ≤ ⌊X₂⌋₊, g k ≤ M)
    {d q a : ℕ} (hd : 1 ≤ d) (hq : 0 < q) (ha : Nat.Coprime a q) :
    |discrepancy (typeIPiece g X₁ X₂ d) q a| ≤ M := by
  rw [discrepancy_eq_finset_sum (S := Icc 1 ⌊X₂⌋₊) (fun n hn => typeIPiece_supp hX₁ d n hn)]
  by_cases hdq : Nat.Coprime d q
  swap
  · have h1 : ∑ n ∈ Icc 1 ⌊X₂⌋₊, (if n % q = a % q then typeIPiece g X₁ X₂ d n else 0) = 0 := by
      refine sum_eq_zero fun n _ => ?_
      split_ifs with h
      swap
      · rfl
      unfold typeIPiece
      rw [if_neg]
      rintro ⟨_, _, hdn⟩
      have hn : Nat.Coprime n q := (Nat.ModEq.gcd_eq h).trans ha
      exact hdq (hn.coprime_dvd_left hdn)
    have h2 : ∑ n ∈ Icc 1 ⌊X₂⌋₊, (if Nat.Coprime n q then typeIPiece g X₁ X₂ d n else 0) = 0 := by
      refine sum_eq_zero fun n _ => ?_
      split_ifs with h
      swap
      · rfl
      unfold typeIPiece
      rw [if_neg]
      rintro ⟨_, _, hdn⟩
      exact hdq (h.coprime_dvd_left hdn)
    rw [h1, h2]
    simpa using hM0
  obtain ⟨b, _, hb⟩ := exists_mul_mod_eq_iff hq hdq ha
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hwin : ∀ k : ℕ, k ∈ Icc ⌈X₁ / d⌉₊ ⌊X₂ / d⌋₊ ↔
      X₁ ≤ ((d * k : ℕ) : ℝ) ∧ ((d * k : ℕ) : ℝ) ≤ X₂ := by
    intro k
    rw [mem_Icc, Nat.ceil_le, Nat.cast_mul]
    have e1 : X₁ / d ≤ (k : ℝ) ↔ X₁ ≤ (d : ℝ) * k := by
      rw [div_le_iff₀ hd0, mul_comm]
    rw [e1]
    refine and_congr_right fun h1 => ?_
    have hk : k ≠ 0 := by
      rintro rfl
      simp at h1
      linarith
    rw [Nat.le_floor_iff' hk, le_div_iff₀ hd0, mul_comm]
  have hsum : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q], (∀ k, P (d * k) ↔ Q k) →
      ∑ n ∈ Icc 1 ⌊X₂⌋₊, (if P n then typeIPiece g X₁ X₂ d n else 0) =
        ∑ k ∈ (Icc ⌈X₁ / d⌉₊ ⌊X₂ / d⌋₊).filter Q, g k := by
    intro P Q _ _ hPQ
    have hsub : ((Icc ⌈X₁ / d⌉₊ ⌊X₂ / d⌋₊).filter Q).image (fun k => d * k) ⊆ Icc 1 ⌊X₂⌋₊ := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      have hw := (hwin k).mp (mem_filter.mp hk).1
      exact mem_Icc_of_window hX₁ hw.1 hw.2
    rw [← sum_subset hsub, sum_image]
    · refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      have hw := (hwin k).mp hk1
      rw [if_pos ((hPQ k).mpr hk2)]
      unfold typeIPiece
      rw [if_pos ⟨hw.1, hw.2, dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hd]
    · intro k₁ _ k₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hd h
    · intro n _ hn
      split_ifs with hP
      swap
      · rfl
      unfold typeIPiece
      rw [if_neg]
      rintro ⟨h1, h2, ⟨k, rfl⟩⟩
      exact hn (mem_image.mpr ⟨k, mem_filter.mpr ⟨(hwin k).mpr ⟨h1, h2⟩, (hPQ k).mp hP⟩, rfl⟩)
  rw [hsum (fun n => n % q = a % q) (fun k => k % q = b % q) hb,
    hsum (fun n => Nat.Coprime n q) (fun k => Nat.Coprime k q)
      (fun k => by rw [Nat.coprime_mul_iff_left]; exact and_iff_right hdq)]
  refine abs_residue_sub_average_le hg h0 hq hM0 (fun k hk => hM k ?_) b
  have hkd : (k : ℝ) ≤ ((d * k : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left k hd
  exact Nat.le_floor (hkd.trans ((hwin k).mp hk).2)

lemma abs_discrepancy_typeI_le (c : ℕ → ℝ) (D : ℕ) {g : ℕ → ℝ} (hg : Monotone g)
    (h0 : ∀ k, 0 ≤ g k) {X₁ X₂ M : ℝ} (hX₁ : 0 < X₁) (hM0 : 0 ≤ M)
    (hM : ∀ k ≤ ⌊X₂⌋₊, g k ≤ M) {q a : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q) :
    |discrepancy (typeI c D g X₁ X₂) q a| ≤ M * ∑ d ∈ Icc 1 D, |c d| := by
  have heq : typeI c D g X₁ X₂ = fun n => ∑ d ∈ Icc 1 D, c d * typeIPiece g X₁ X₂ d n := by
    funext n
    unfold typeI typeIPiece
    by_cases hw : X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂
    · rw [if_pos hw]
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : d ∣ n
      · rw [if_pos hd, if_pos ⟨hw.1, hw.2, hd⟩]
      · rw [if_neg hd, if_neg (fun h => hd h.2.2), mul_zero]
    · rw [if_neg hw]
      symm
      refine sum_eq_zero fun d _ => ?_
      rw [if_neg (fun h => hw ⟨h.1, h.2.1⟩), mul_zero]
  rw [heq, discrepancy_sum (Icc 1 D) (fun d n => c d * typeIPiece g X₁ X₂ d n) (Icc 1 ⌊X₂⌋₊)
    (fun d _ n hn => typeIPiece_supp hX₁ d n (right_ne_zero_of_mul hn))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [discrepancy_smul, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left
    (abs_discrepancy_typeIPiece_le hg h0 hX₁ hM0 hM (mem_Icc.mp hd).1 hq ha) (abs_nonneg _)

/-! ### 3. Vaughan's identity -/

/-- The part of an arithmetic function on `[1, u]`. -/
noncomputable def truncLE (f : ArithmeticFunction ℝ) (u : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ u then f n else 0, by simp⟩

/-- The part of an arithmetic function above `u`. -/
noncomputable def truncGT (f : ArithmeticFunction ℝ) (u : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if u < (n : ℝ) then f n else 0, by simp⟩

lemma truncLE_apply (f : ArithmeticFunction ℝ) (u : ℝ) (n : ℕ) :
    truncLE f u n = if (n : ℝ) ≤ u then f n else 0 := rfl

lemma truncGT_apply (f : ArithmeticFunction ℝ) (u : ℝ) (n : ℕ) :
    truncGT f u n = if u < (n : ℝ) then f n else 0 := rfl

lemma truncLE_add_truncGT (f : ArithmeticFunction ℝ) (u : ℝ) : truncLE f u + truncGT f u = f := by
  ext n
  rw [ArithmeticFunction.add_apply, truncLE_apply, truncGT_apply]
  by_cases h : (n : ℝ) ≤ u
  · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
  · rw [if_neg h, if_pos (not_le.mp h), zero_add]

/-- **Vaughan's identity.** -/
lemma vaughan (u v : ℝ) :
    (Λ : ArithmeticFunction ℝ) =
      truncLE Λ u + truncLE (μ : ArithmeticFunction ℝ) v * ArithmeticFunction.log
        - truncLE Λ u * truncLE (μ : ArithmeticFunction ℝ) v * (ζ : ArithmeticFunction ℝ)
        + truncGT Λ u * (ζ : ArithmeticFunction ℝ) * truncGT (μ : ArithmeticFunction ℝ) v := by
  have h1 := truncLE_add_truncGT Λ u
  have h2 := truncLE_add_truncGT (μ : ArithmeticFunction ℝ) v
  have h3 : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have h4 : (Λ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log :=
    ArithmeticFunction.vonMangoldt_mul_zeta
  generalize truncLE Λ u = a at h1 ⊢
  generalize truncGT Λ u = b at h1 ⊢
  generalize truncLE (μ : ArithmeticFunction ℝ) v = c at h2 ⊢
  generalize truncGT (μ : ArithmeticFunction ℝ) v = e at h2 ⊢
  rw [← h4, ← h1]
  rw [← h2] at h3
  linear_combination (-b) * h3

lemma mul_apply_eq_dirichletConv (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f * g) n = dirichletConv (fun k => f k) (fun k => g k) n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
  rfl

lemma mul_apply_eq_sum_Icc (C G : ArithmeticFunction ℝ) (g : ℕ → ℝ) (D : ℕ)
    (hC : ∀ d, D < d → C d = 0) (hG : ∀ m, m ≠ 0 → G m = g m) {n : ℕ} (hn : n ≠ 0) :
    (C * G) n = ∑ d ∈ Icc 1 D, if d ∣ n then C d * g (n / d) else 0 := by
  rw [mul_apply_eq_dirichletConv]
  unfold dirichletConv
  have h1 : ∑ d ∈ n.divisors, C d * G (n / d) = ∑ d ∈ n.divisors, C d * g (n / d) := by
    refine sum_congr rfl fun d hd => ?_
    rw [hG]
    exact (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  rw [h1, ← sum_filter]
  symm
  refine sum_subset ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn⟩
  · intro d hd hnot
    have : D < d := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, not_lt.mp h⟩,
        Nat.dvd_of_mem_divisors hd⟩)
    rw [hC d this, zero_mul]

/-- The coefficients of the first Type I term. -/
noncomputable def coefI (v : ℝ) : ArithmeticFunction ℝ := truncLE (μ : ArithmeticFunction ℝ) v

/-- The coefficients of the second Type I term. -/
noncomputable def coefII (u : ℝ) : ArithmeticFunction ℝ :=
  truncLE Λ u * truncLE (μ : ArithmeticFunction ℝ) u

lemma abs_truncLE_moebius_le (v : ℝ) (d : ℕ) : |truncLE (μ : ArithmeticFunction ℝ) v d| ≤ 1 := by
  rw [truncLE_apply]
  split_ifs
  · rw [ArithmeticFunction.intCoe_apply]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · simp

lemma coefI_eq_zero {v : ℝ} (hv : 0 ≤ v) {d : ℕ} (hd : ⌊v⌋₊ < d) : coefI v d = 0 := by
  have : v < (d : ℝ) := (Nat.floor_lt hv).mp hd
  rw [coefI, truncLE_apply, if_neg (not_le.mpr this)]

lemma sum_abs_coefI_le {v : ℝ} (hv : 0 ≤ v) : ∑ d ∈ Icc 1 ⌊v⌋₊, |coefI v d| ≤ v := by
  calc ∑ d ∈ Icc 1 ⌊v⌋₊, |coefI v d| ≤ ∑ _d ∈ Icc 1 ⌊v⌋₊, (1 : ℝ) :=
        sum_le_sum fun d _ => abs_truncLE_moebius_le v d
    _ = (⌊v⌋₊ : ℝ) := by simp
    _ ≤ v := Nat.floor_le hv

lemma coefII_eq_zero {u : ℝ} (hu : 0 ≤ u) {d : ℕ} (hd : ⌊u * u⌋₊ < d) : coefII u d = 0 := by
  have hlt : u * u < (d : ℝ) := (Nat.floor_lt (mul_nonneg hu hu)).mp hd
  rw [coefII, ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hp1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  rw [truncLE_apply, truncLE_apply]
  split_ifs with h1 h2
  · exfalso
    have h : (p.1 : ℝ) * (p.2 : ℝ) ≤ u * u := mul_le_mul h1 h2 (Nat.cast_nonneg _) hu
    have h' : (p.1 : ℝ) * (p.2 : ℝ) = (d : ℝ) := by exact_mod_cast hp1
    linarith
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

lemma abs_coefII_le (u : ℝ) (d : ℕ) : |coefII u d| ≤ Real.log d := by
  rw [coefII, mul_apply_eq_dirichletConv, ← ArithmeticFunction.vonMangoldt_sum]
  unfold dirichletConv
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  have h1 : |truncLE Λ u e| ≤ Λ e := by
    rw [truncLE_apply]
    split_ifs
    · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    · simp
  have h2 := abs_truncLE_moebius_le u (d / e)
  calc |truncLE Λ u e| * |truncLE (μ : ArithmeticFunction ℝ) u (d / e)|
      ≤ Λ e * 1 := mul_le_mul h1 h2 (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
    _ = Λ e := mul_one _

lemma sum_abs_coefII_le {u : ℝ} (hu : 1 ≤ u) :
    ∑ d ∈ Icc 1 ⌊u * u⌋₊, |coefII u d| ≤ u * u * Real.log (u * u) := by
  have huu : 1 ≤ u * u := one_le_mul_of_one_le_of_one_le hu hu
  have hfl : (⌊u * u⌋₊ : ℝ) ≤ u * u := Nat.floor_le (by linarith)
  calc ∑ d ∈ Icc 1 ⌊u * u⌋₊, |coefII u d| ≤ ∑ _d ∈ Icc 1 ⌊u * u⌋₊, Real.log (u * u) := by
        refine sum_le_sum fun d hd => (abs_coefII_le u d).trans ?_
        obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
        refine Real.log_le_log (by exact_mod_cast hd1) (le_trans ?_ hfl)
        exact_mod_cast hd2
    _ = (⌊u * u⌋₊ : ℝ) * Real.log (u * u) := by simp
    _ ≤ u * u * Real.log (u * u) := mul_le_mul_of_nonneg_right hfl (Real.log_nonneg huu)

/-! ### 4. The Type II sequences -/

/-- `μ` cut to `(x^ε₀, x^(1 - ε₀/2)]`. -/
noncomputable def alphaII (ε₀ x : ℝ) (e : ℕ) : ℝ :=
  if x ^ ε₀ < (e : ℝ) ∧ (e : ℝ) ≤ x ^ (1 - ε₀ / 2) then (ArithmeticFunction.moebius e : ℝ) else 0

/-- `Λ_{>x^ε₀} ⋆ 1`, cut to `[1, 3x]`. -/
noncomputable def betaII (ε₀ x : ℝ) (k : ℕ) : ℝ :=
  if (k : ℝ) ≤ 3 * x then ∑ d ∈ k.divisors, truncGT Λ (x ^ ε₀) d else 0

lemma abs_alphaII_le (ε₀ x : ℝ) (e : ℕ) : |alphaII ε₀ x e| ≤ 1 := by
  unfold alphaII
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
  · simp

lemma truncGT_vonMangoldt_nonneg (u : ℝ) (d : ℕ) : 0 ≤ truncGT Λ u d := by
  rw [truncGT_apply]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · rfl

lemma betaII_nonneg (ε₀ x : ℝ) (k : ℕ) : 0 ≤ betaII ε₀ x k := by
  unfold betaII
  split_ifs
  · exact sum_nonneg fun d _ => truncGT_vonMangoldt_nonneg _ d
  · rfl

lemma betaII_le {ε₀ x : ℝ} (hx : 1 ≤ x) (k : ℕ) : betaII ε₀ x k ≤ Real.log (3 * x) := by
  have h3 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  unfold betaII
  split_ifs with hk
  swap
  · exact h3
  have h1 : ∑ d ∈ k.divisors, truncGT Λ (x ^ ε₀) d ≤ Real.log k := by
    rw [← ArithmeticFunction.vonMangoldt_sum]
    refine sum_le_sum fun d _ => ?_
    rw [truncGT_apply]
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using h3
  exact Real.log_le_log (by exact_mod_cast hk0) hk

/-- On `[1, 3x]` the Type II term of Vaughan's identity is `alphaII ⋆ betaII`. -/
lemma typeII_eq {ε₀ x : ℝ} (hx : 1 ≤ x) (hbig : 3 ≤ x ^ (ε₀ / 2)) {n : ℕ}
    (hn : (n : ℝ) ≤ 3 * x) :
    (truncGT Λ (x ^ ε₀) * (ζ : ArithmeticFunction ℝ) *
        truncGT (μ : ArithmeticFunction ℝ) (x ^ ε₀)) n =
      dirichletConv (alphaII ε₀ x) (betaII ε₀ x) n := by
  have hx0 : 0 < x := by linarith
  rw [mul_comm, mul_apply_eq_dirichletConv]
  unfold dirichletConv
  refine sum_congr rfl fun e _ => ?_
  dsimp only
  have hk3 : ((n / e : ℕ) : ℝ) ≤ 3 * x :=
    le_trans (by exact_mod_cast Nat.div_le_self n e) hn
  have hβ : betaII ε₀ x (n / e) =
      (truncGT Λ (x ^ ε₀) * (ζ : ArithmeticFunction ℝ)) (n / e) := by
    unfold betaII
    rw [if_pos hk3, ArithmeticFunction.coe_mul_zeta_apply]
  by_cases hv : x ^ ε₀ < (e : ℝ)
  swap
  · have h0 : alphaII ε₀ x e = 0 := by
      unfold alphaII
      rw [if_neg (fun h => hv h.1)]
    rw [h0, truncGT_apply, if_neg hv, zero_mul, zero_mul]
  by_cases hw : (e : ℝ) ≤ x ^ (1 - ε₀ / 2)
  · have h0 : alphaII ε₀ x e = truncGT (μ : ArithmeticFunction ℝ) (x ^ ε₀) e := by
      unfold alphaII
      rw [if_pos ⟨hv, hw⟩, truncGT_apply, if_pos hv, ArithmeticFunction.intCoe_apply]
    rw [h0, hβ]
  have h0 : alphaII ε₀ x e = 0 := by
    unfold alphaII
    rw [if_neg (fun h => hw h.2)]
  have hk : ((n / e : ℕ) : ℝ) ≤ x ^ ε₀ := by
    have hwpos : 0 < x ^ (1 - ε₀ / 2) := Real.rpow_pos_of_pos hx0 _
    refine le_of_mul_le_mul_right ?_ hwpos
    have h1 : ((n / e : ℕ) : ℝ) * (e : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n e
    have h2 : x ^ ε₀ * x ^ (1 - ε₀ / 2) = x ^ (ε₀ / 2) * x := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add_one hx0.ne']
      congr 1
      ring
    calc ((n / e : ℕ) : ℝ) * x ^ (1 - ε₀ / 2)
        ≤ ((n / e : ℕ) : ℝ) * (e : ℝ) :=
          mul_le_mul_of_nonneg_left (not_le.mp hw).le (Nat.cast_nonneg _)
      _ ≤ 3 * x := h1.trans hn
      _ ≤ x ^ (ε₀ / 2) * x := mul_le_mul_of_nonneg_right hbig hx0.le
      _ = x ^ ε₀ * x ^ (1 - ε₀ / 2) := h2.symm
  have hz : (truncGT Λ (x ^ ε₀) * (ζ : ArithmeticFunction ℝ)) (n / e) = 0 := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine sum_eq_zero fun d hd => ?_
    rw [truncGT_apply, if_neg]
    rw [not_lt]
    exact le_trans (by exact_mod_cast Nat.divisor_le hd) hk
  rw [h0, hz, mul_zero, zero_mul]

/-! ### 5. Proper prime powers -/

/-- `Λ - θ`, supported on proper prime powers. -/
noncomputable def ppErr (n : ℕ) : ℝ := Λ n - chebyshevTheta n

lemma ppErr_nonneg (n : ℕ) : 0 ≤ ppErr n := by
  unfold ppErr chebyshevTheta
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
  · rw [sub_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg

lemma ppErr_le_log (n : ℕ) : ppErr n ≤ Real.log n := by
  unfold ppErr
  have h1 : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  linarith [chebyshevTheta_nonneg n]

lemma exists_pow_of_ppErr_ne_zero {n : ℕ} (h : ppErr n ≠ 0) :
    ∃ p i : ℕ, p.Prime ∧ 2 ≤ i ∧ p ^ i = n := by
  have hnp : ¬ n.Prime := by
    intro hp
    apply h
    unfold ppErr chebyshevTheta
    rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
  have hpp : IsPrimePow n := by
    rw [← ArithmeticFunction.vonMangoldt_ne_zero_iff]
    intro h0
    apply h
    unfold ppErr chebyshevTheta
    rw [if_neg hnp, sub_zero]
    exact h0
  obtain ⟨p, i, hp, hi, hpi⟩ := (isPrimePow_nat_iff n).mp hpp
  refine ⟨p, i, hp, ?_, hpi⟩
  by_contra hlt
  have : i = 1 := by omega
  rw [this, pow_one] at hpi
  exact hnp (hpi ▸ hp)

lemma sum_ppErr_eq (N : ℕ) : ∑ n ∈ Icc 1 N, ppErr n = Chebyshev.psi N - Chebyshev.theta N := by
  have h : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold ppErr Chebyshev.psi Chebyshev.theta
  rw [sum_sub_distrib, Nat.floor_natCast, sum_filter, h]
  rfl

lemma psi_sub_theta_nat_le {N : ℕ} (hN : 1 ≤ N) :
    Chebyshev.psi N - Chebyshev.theta N ≤ 2 * Real.sqrt N * Real.log N :=
  (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast hN))

/-- The bases `m` with `m^i ≤ N`. -/
def powSet (N i : ℕ) : Finset ℕ := (Icc 1 N).filter (fun m => m ^ i ≤ N)

/-- The number of pairs `m₁ < m₂` in `powSet N i` with `m₁^i ≡ m₂^i (mod q)`. -/
def powPairs (N i q : ℕ) : ℕ :=
  ((powSet N i ×ˢ powSet N i).filter (fun p => p.1 < p.2 ∧ q ∣ p.2 ^ i - p.1 ^ i)).card

lemma card_powClass_le (N i q a : ℕ) :
    (((powSet N i).filter (fun m => m ^ i % q = a % q)).card : ℝ) ≤
      1 + 2 * Real.sqrt (powPairs N i q) := by
  set T := (powSet N i).filter (fun m => m ^ i % q = a % q) with hT
  set R := (powSet N i ×ˢ powSet N i).filter (fun p => p.1 < p.2 ∧ q ∣ p.2 ^ i - p.1 ^ i) with hR
  have hmem : ∀ m₁ ∈ T, ∀ m₂ ∈ T, m₁ < m₂ → (m₁, m₂) ∈ R := by
    intro m₁ h1 m₂ h2 hlt
    rw [hT, mem_filter] at h1 h2
    rw [hR, mem_filter, mem_product]
    refine ⟨⟨h1.1, h2.1⟩, hlt, ?_⟩
    exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hlt.le i)).mp (h1.2.trans h2.2.symm)
  have hsub : T.offDiag ⊆ R ∪ R.image Prod.swap := by
    rintro ⟨m₁, m₂⟩ h
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact mem_union_left _ (hmem _ h1 _ h2 hlt)
    · exact mem_union_right _ (mem_image.mpr ⟨(m₂, m₁), hmem _ h2 _ h1 hlt, rfl⟩)
  have hcard : T.card * T.card - T.card ≤ R.card + R.card := by
    rw [← offDiag_card]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  have hP : powPairs N i q = R.card := rfl
  rw [hP]
  have hsq : Real.sqrt R.card * Real.sqrt R.card = R.card :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs0 : 0 ≤ Real.sqrt R.card := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · rw [h0, Nat.cast_zero]
    positivity
  have h1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h0
  have h2 : (T.card : ℝ) * T.card ≤ T.card + 2 * R.card := by
    have : T.card * T.card ≤ T.card + 2 * R.card := by omega
    exact_mod_cast this
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

lemma sum_powPairs_le {N i Q : ℕ} (hi : 2 ≤ i) {C δ : ℝ} (hC0 : 0 ≤ C) (hδ : 0 ≤ δ)
    (hC : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ) :
    ∑ q ∈ Icc 1 Q, (powPairs N i q : ℝ) ≤ N * (C * (N : ℝ) ^ δ) := by
  set R := (powSet N i ×ˢ powSet N i).filter (fun p => p.1 < p.2) with hR
  have hswap : ∑ q ∈ Icc 1 Q, powPairs N i q =
      ∑ p ∈ R, ((Icc 1 Q).filter (fun q => q ∣ p.2 ^ i - p.1 ^ i)).card := by
    have h1 : ∀ q, powPairs N i q = ∑ p ∈ R, if q ∣ p.2 ^ i - p.1 ^ i then 1 else 0 := by
      intro q
      rw [powPairs, ← filter_filter, ← hR, card_filter]
    simp_rw [h1, card_filter]
    exact sum_comm
  have hcard : R.card ≤ N := by
    have h1 : powSet N i ⊆ Icc 1 (Nat.sqrt N) := by
      intro m hm
      rw [powSet, mem_filter, mem_Icc] at hm
      refine mem_Icc.mpr ⟨hm.1.1, ?_⟩
      rw [Nat.le_sqrt']
      exact (Nat.pow_le_pow_right hm.1.1 hi).trans hm.2
    have h2 : (powSet N i).card ≤ Nat.sqrt N := by simpa using card_le_card h1
    calc R.card ≤ (powSet N i ×ˢ powSet N i).card := card_filter_le _ _
      _ = (powSet N i).card * (powSet N i).card := card_product _ _
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h2 h2
      _ ≤ N := Nat.sqrt_le N
  have hbound : ∀ p ∈ R, (((Icc 1 Q).filter (fun q => q ∣ p.2 ^ i - p.1 ^ i)).card : ℝ) ≤
      C * (N : ℝ) ^ δ := by
    intro p hp
    rw [hR, mem_filter, mem_product] at hp
    obtain ⟨⟨_, h2⟩, hlt⟩ := hp
    rw [powSet, mem_filter] at h2
    have hpow : p.1 ^ i < p.2 ^ i := Nat.pow_lt_pow_left hlt (by omega)
    set n := p.2 ^ i - p.1 ^ i with hn
    have hn1 : 1 ≤ n := by omega
    have hnN : n ≤ N := (Nat.sub_le _ _).trans h2.2
    have hsub : (Icc 1 Q).filter (fun q => q ∣ n) ⊆ n.divisors := by
      intro q hq
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, by omega⟩
    calc (((Icc 1 Q).filter (fun q => q ∣ n)).card : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ C * (n : ℝ) ^ δ := hC n hn1
      _ ≤ C * (N : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnN) hδ) hC0
  calc ∑ q ∈ Icc 1 Q, (powPairs N i q : ℝ)
      = ∑ p ∈ R, (((Icc 1 Q).filter (fun q => q ∣ p.2 ^ i - p.1 ^ i)).card : ℝ) := by
        exact_mod_cast hswap
    _ ≤ ∑ _p ∈ R, C * (N : ℝ) ^ δ := sum_le_sum hbound
    _ = (R.card : ℝ) * (C * (N : ℝ) ^ δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (C * (N : ℝ) ^ δ) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ?_
        exact mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma sum_ppErr_class_le (N q a : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => n % q = a % q), ppErr n ≤
      Real.log N * ∑ i ∈ Icc 2 (Nat.log 2 N),
        (((powSet N i).filter (fun m => m ^ i % q = a % q)).card : ℝ) := by
  set S := (Icc 1 N).filter (fun n => n % q = a % q ∧ ppErr n ≠ 0) with hS
  have h1 : ∑ n ∈ (Icc 1 N).filter (fun n => n % q = a % q), ppErr n = ∑ n ∈ S, ppErr n := by
    rw [hS, ← filter_filter]
    exact (sum_filter_ne_zero _).symm
  have h2 : ∑ n ∈ S, ppErr n ≤ (S.card : ℝ) * Real.log N := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun n hn => (ppErr_le_log n).trans ?_
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
  have h3 : S ⊆ (Icc 2 (Nat.log 2 N)).biUnion (fun i =>
      ((powSet N i).filter (fun m => m ^ i % q = a % q)).image (fun m => m ^ i)) := by
    intro n hn
    rw [hS, mem_filter, mem_Icc] at hn
    obtain ⟨⟨_, hnN⟩, hmod, hne⟩ := hn
    obtain ⟨p, i, hp, hi, hpi⟩ := exists_pow_of_ppErr_ne_zero hne
    have h2i : 2 ^ i ≤ N := by
      have : 2 ^ i ≤ p ^ i := Nat.pow_le_pow_left hp.two_le i
      omega
    have hpN : p ≤ N := (Nat.le_self_pow (by omega) p).trans (hpi ▸ hnN)
    refine mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi, Nat.le_log_of_pow_le one_lt_two h2i⟩, ?_⟩
    refine mem_image.mpr ⟨p, mem_filter.mpr ⟨?_, by rw [hpi]; exact hmod⟩, hpi⟩
    rw [powSet, mem_filter, mem_Icc]
    exact ⟨⟨hp.one_le, hpN⟩, hpi ▸ hnN⟩
  have h4 : S.card ≤ ∑ i ∈ Icc 2 (Nat.log 2 N),
      ((powSet N i).filter (fun m => m ^ i % q = a % q)).card :=
    (card_le_card h3).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le))
  rw [h1, mul_comm (Real.log N)]
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg N))
  exact_mod_cast h4

lemma sum_inv_totient_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log Q) ^ 2 := by
  have hlQ : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
  have h1 : ∀ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤
      2 * (1 + Real.log Q) * (1 / (q : ℝ)) := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h2 := nat_div_totient_le hq1
    have h3 : Real.log q ≤ Real.log Q := Real.log_le_log hq0 (by exact_mod_cast hqQ)
    have h4 : (1 : ℝ) / (q.totient : ℝ) = (q : ℝ) / (q.totient : ℝ) * (1 / (q : ℝ)) := by
      field_simp
    rw [h4]
    refine mul_le_mul_of_nonneg_right (h2.trans ?_) (by positivity)
    linarith
  calc ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Icc 1 Q, 2 * (1 + Real.log Q) * (1 / (q : ℝ)) := sum_le_sum h1
    _ = 2 * (1 + Real.log Q) * ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) := by rw [mul_sum]
    _ ≤ 2 * (1 + Real.log Q) * (1 + Real.log Q) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le hQ) (by positivity)
    _ = 2 * (1 + Real.log Q) ^ 2 := by ring

/-- The discrepancy of `Λ - θ` on a window inside `[1, N]`. -/
lemma abs_discrepancy_ppErr_le {N q a : ℕ} (hN : 1 ≤ N) {X₁ X₂ : ℝ}
    (hX : ∀ n : ℕ, X₁ ≤ (n : ℝ) → (n : ℝ) ≤ X₂ → n ≤ N) (hX₁ : 0 < X₁) :
    |discrepancy (fun n => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then ppErr n else 0) q a| ≤
      Real.log N * ∑ i ∈ Icc 2 (Nat.log 2 N), (1 + 2 * Real.sqrt (powPairs N i q)) +
        1 / (q.totient : ℝ) * (2 * Real.sqrt N * Real.log N) := by
  set f : ℕ → ℝ := fun n => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then ppErr n else 0 with hf
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    rw [hf]
    dsimp only
    split_ifs
    · exact ppErr_nonneg n
    · rfl
  have hfle : ∀ n, f n ≤ ppErr n := by
    intro n
    rw [hf]
    dsimp only
    split_ifs
    · exact le_rfl
    · exact ppErr_nonneg n
  have hS : ∀ n, f n ≠ 0 → n ∈ Icc 1 N := by
    intro n hn
    rw [hf] at hn
    dsimp only at hn
    split_ifs at hn with hw
    · have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hX₁ hw.1
      exact mem_Icc.mpr ⟨by exact_mod_cast hn0, hX n hw.1 hw.2⟩
    · exact absurd rfl hn
  rw [discrepancy_eq_finset_sum hS]
  have hφ : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
  set A := ∑ n ∈ Icc 1 N, (if n % q = a % q then f n else 0) with hA
  set B := ∑ n ∈ Icc 1 N, (if Nat.Coprime n q then f n else 0) with hB
  have hA0 : 0 ≤ A := sum_nonneg fun n _ => by
    split_ifs
    · exact hf0 n
    · rfl
  have hB0 : 0 ≤ B := sum_nonneg fun n _ => by
    split_ifs
    · exact hf0 n
    · rfl
  have hA1 : A ≤ Real.log N * ∑ i ∈ Icc 2 (Nat.log 2 N), (1 + 2 * Real.sqrt (powPairs N i q)) := by
    have h1 : A ≤ ∑ n ∈ (Icc 1 N).filter (fun n => n % q = a % q), ppErr n := by
      rw [hA, sum_filter]
      refine sum_le_sum fun n _ => ?_
      split_ifs
      · exact hfle n
      · rfl
    refine h1.trans ((sum_ppErr_class_le N q a).trans ?_)
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => card_powClass_le N i q a)
      (Real.log_natCast_nonneg N)
  have hB1 : B ≤ 2 * Real.sqrt N * Real.log N := by
    have h1 : B ≤ ∑ n ∈ Icc 1 N, ppErr n := by
      refine sum_le_sum fun n _ => ?_
      split_ifs
      · exact hfle n
      · exact ppErr_nonneg n
    rw [sum_ppErr_eq] at h1
    exact h1.trans (psi_sub_theta_nat_le hN)
  calc |A - 1 / (q.totient : ℝ) * B| ≤ |A| + |1 / (q.totient : ℝ) * B| := abs_sub _ _
    _ = A + 1 / (q.totient : ℝ) * B := by
        rw [abs_of_nonneg hA0, abs_of_nonneg (mul_nonneg hφ hB0)]
    _ ≤ _ := add_le_add hA1 (mul_le_mul_of_nonneg_left hB1 hφ)

/-- `Λ - θ` has every level of distribution below `1`. -/
theorem primePow_level {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    HasLevelUniform ϑ (fun _ n => ppErr n) := by
  intro A _
  set δ : ℝ := (1 - ϑ) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  set σ : ℝ := (3 + ϑ) / 4 with hσ
  have hσ1 : σ < 1 := by rw [hσ]; linarith
  obtain ⟨C, hC0, hC⟩ := divisor_bound_rpow δ hδ0
  set K : ℝ := 8 * (1 + 6 * Real.sqrt C) + 64 with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨K, hK0, ?_⟩
  filter_upwards [eventually_rpow_mul_log_le hσ1 3 A, eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (3 : ℝ)] with x hx hxe hx3 X₁ X₂ hX₁ hX₂
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hl1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hl0 : 0 ≤ Real.log x := le_trans zero_le_one hl1
  set N : ℕ := ⌊3 * x⌋₊ with hNdef
  set Q : ℕ := ⌊x ^ ϑ⌋₊ with hQdef
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hNle : (N : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx1 hϑ0.le)
  have hQle : (Q : ℝ) ≤ x ^ ϑ := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hlogN : Real.log N ≤ 2 * Real.log x := by
    have h1 : Real.log N ≤ Real.log (x * x) :=
      Real.log_le_log (by exact_mod_cast hN1) (hNle.trans (mul_le_mul_of_nonneg_right hx3 hx0.le))
    rw [Real.log_mul hx0.ne' hx0.ne'] at h1
    linarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hlogQ : Real.log Q ≤ Real.log x := by
    have h1 : Real.log Q ≤ Real.log (x ^ ϑ) := Real.log_le_log (by exact_mod_cast hQ1) hQle
    rw [Real.log_rpow hx0] at h1
    exact h1.trans (mul_le_of_le_one_left hl0 hϑ1.le)
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
  -- the number of exponents
  set I := Icc 2 (Nat.log 2 N) with hI
  have hIcard : (I.card : ℝ) ≤ 4 * Real.log x := by
    have h1 : I.card ≤ Nat.log 2 N := by
      rw [hI, Nat.card_Icc]
      omega
    have h2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h3 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
    have h4 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h5 : (I.card : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  -- the sum over moduli for a fixed exponent
  have hxσ : x ^ ϑ ≤ x ^ σ := Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hσ]; linarith)
  have hmain : ∀ i ∈ I, ∑ q ∈ Icc 1 Q, (1 + 2 * Real.sqrt (powPairs N i q)) ≤
      (1 + 6 * Real.sqrt C) * x ^ σ := by
    intro i hi
    have hi2 : 2 ≤ i := (mem_Icc.mp hi).1
    have h1 : ∑ q ∈ Icc 1 Q, Real.sqrt (powPairs N i q) ≤
        Real.sqrt Q * Real.sqrt (∑ q ∈ Icc 1 Q, (powPairs N i q : ℝ)) := by
      have := Real.sum_sqrt_mul_sqrt_le (Icc 1 Q) (f := fun _ => (1 : ℝ))
        (g := fun q => (powPairs N i q : ℝ)) (fun _ => zero_le_one) (fun _ => Nat.cast_nonneg _)
      simpa using this
    have h2 : (N : ℝ) ^ δ ≤ 3 * x ^ δ := by
      calc (N : ℝ) ^ δ ≤ (3 * x) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hNle hδ0.le
        _ = 3 ^ δ * x ^ δ := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 3 * x ^ δ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
            calc (3 : ℝ) ^ δ ≤ 3 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
              _ = 3 := Real.rpow_one _
    have h3 : (Q : ℝ) * ∑ q ∈ Icc 1 Q, (powPairs N i q : ℝ) ≤ 9 * C * (x ^ σ) ^ 2 := by
      have h4 := sum_powPairs_le (N := N) (Q := Q) hi2 hC0.le hδ0.le hC
      have h5 : (x ^ σ) ^ 2 = x ^ ϑ * x * x ^ δ := by
        rw [sq, ← Real.rpow_add hx0, ← Real.rpow_add_one hx0.ne', ← Real.rpow_add hx0]
        congr 1
        rw [hσ, hδ]
        ring
      calc (Q : ℝ) * ∑ q ∈ Icc 1 Q, (powPairs N i q : ℝ)
          ≤ x ^ ϑ * ((3 * x) * (C * (3 * x ^ δ))) := by
            refine mul_le_mul hQle (h4.trans ?_) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
              (Real.rpow_nonneg hx0.le _)
            exact mul_le_mul hNle (mul_le_mul_of_nonneg_left h2 hC0.le)
              (mul_nonneg hC0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by linarith)
        _ = 9 * C * (x ^ σ) ^ 2 := by rw [h5]; ring
    have h6 : Real.sqrt Q * Real.sqrt (∑ q ∈ Icc 1 Q, (powPairs N i q : ℝ)) ≤
        3 * Real.sqrt C * x ^ σ := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
      · rw [mul_pow, mul_pow, Real.sq_sqrt hC0.le]
        refine h3.trans (le_of_eq ?_)
        ring
    rw [sum_add_distrib, ← mul_sum]
    have h7 : ∑ _q ∈ Icc 1 Q, (1 : ℝ) = (Q : ℝ) := by simp
    rw [h7]
    calc (Q : ℝ) + 2 * ∑ q ∈ Icc 1 Q, Real.sqrt (powPairs N i q)
        ≤ x ^ σ + 2 * (3 * Real.sqrt C * x ^ σ) :=
          add_le_add (hQle.trans hxσ) (mul_le_mul_of_nonneg_left (h1.trans h6) (by norm_num))
      _ = (1 + 6 * Real.sqrt C) * x ^ σ := by ring
  have hsqrtN : Real.sqrt N ≤ 2 * x ^ σ := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ σ :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hσ]; linarith)
    have h2 : Real.sqrt N ≤ 2 * Real.sqrt x := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hx0.le]
      linarith
    rw [Real.sqrt_eq_rpow x] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have hsup : ∀ q ∈ Icc 1 Q,
      (⨆ a : (ZMod q)ˣ, |discrepancy
        (fun n => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then ppErr n else 0) q a.val.val|) ≤
      Real.log N * ∑ i ∈ I, (1 + 2 * Real.sqrt (powPairs N i q)) +
        1 / (q.totient : ℝ) * (2 * Real.sqrt N * Real.log N) := by
    intro q hq
    haveI : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
    refine ciSup_le fun a => ?_
    exact abs_discrepancy_ppErr_le hN1
      (fun n _ h2 => Nat.le_floor (h2.trans hX₂)) (lt_of_lt_of_le hx0 hX₁)
  have hfirst : ∑ q ∈ Icc 1 Q, ∑ i ∈ I, (1 + 2 * Real.sqrt (powPairs N i q)) ≤
      (I.card : ℝ) * ((1 + 6 * Real.sqrt C) * x ^ σ) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hmain
  have hsecond : ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤ 8 * (Real.log x) ^ 2 := by
    refine (sum_inv_totient_le hQ1).trans ?_
    have h1 : 1 + Real.log Q ≤ 2 * Real.log x := by linarith
    have h2 : (1 + Real.log Q) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    linarith
  have hxσ0 : 0 ≤ x ^ σ := Real.rpow_nonneg hx0.le _
  have hsqC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hT1 : Real.log N * ∑ q ∈ Icc 1 Q, ∑ i ∈ I, (1 + 2 * Real.sqrt (powPairs N i q)) ≤
      8 * (1 + 6 * Real.sqrt C) * x ^ σ * (Real.log x) ^ 2 := by
    calc Real.log N * ∑ q ∈ Icc 1 Q, ∑ i ∈ I, (1 + 2 * Real.sqrt (powPairs N i q))
        ≤ (2 * Real.log x) * ((4 * Real.log x) * ((1 + 6 * Real.sqrt C) * x ^ σ)) := by
          refine mul_le_mul hlogN (hfirst.trans ?_)
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hIcard (mul_nonneg (by positivity) hxσ0)
      _ = 8 * (1 + 6 * Real.sqrt C) * x ^ σ * (Real.log x) ^ 2 := by ring
  have hT2 : (∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) * (2 * Real.sqrt N * Real.log N) ≤
      64 * x ^ σ * (Real.log x) ^ 3 := by
    calc (∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) * (2 * Real.sqrt N * Real.log N)
        ≤ (8 * (Real.log x) ^ 2) * (2 * (2 * x ^ σ) * (2 * Real.log x)) := by
          refine mul_le_mul hsecond ?_ (mul_nonneg (by positivity) hlogN0) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrtN (by norm_num)) hlogN hlogN0
            (by positivity)
      _ = 64 * x ^ σ * (Real.log x) ^ 3 := by ring
  have hlog23 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := pow_le_pow_right₀ hl1 (by norm_num)
  have hrpow3 : (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ 3 := by
    exact_mod_cast Real.rpow_natCast (Real.log x) 3
  rw [hrpow3] at hx
  calc ∑ q ∈ Icc 1 Q, (⨆ a : (ZMod q)ˣ, |discrepancy
        (fun n => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then ppErr n else 0) q a.val.val|)
      ≤ ∑ q ∈ Icc 1 Q, (Real.log N * ∑ i ∈ I, (1 + 2 * Real.sqrt (powPairs N i q)) +
          1 / (q.totient : ℝ) * (2 * Real.sqrt N * Real.log N)) := sum_le_sum hsup
    _ = Real.log N * ∑ q ∈ Icc 1 Q, ∑ i ∈ I, (1 + 2 * Real.sqrt (powPairs N i q)) +
          (∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) * (2 * Real.sqrt N * Real.log N) := by
        rw [sum_add_distrib, mul_sum, sum_mul]
    _ ≤ 8 * (1 + 6 * Real.sqrt C) * x ^ σ * (Real.log x) ^ 2 + 64 * x ^ σ * (Real.log x) ^ 3 :=
        add_le_add hT1 hT2
    _ ≤ 8 * (1 + 6 * Real.sqrt C) * x ^ σ * (Real.log x) ^ 3 + 64 * x ^ σ * (Real.log x) ^ 3 := by
        refine add_le_add (mul_le_mul_of_nonneg_left hlog23 ?_) le_rfl
        exact mul_nonneg (by positivity) hxσ0
    _ = K * (x ^ σ * (Real.log x) ^ 3) := by rw [hK]; ring
    _ ≤ K * (x * (Real.log x) ^ (-A)) := mul_le_mul_of_nonneg_left hx hK0.le
    _ = K * x * (Real.log x) ^ (-A) := by ring

/-! ### 6. The Siegel–Walfisz condition for `betaII` -/

/-- The error of `θ` in the class `b (mod q)` on `[1, y]`. -/
noncomputable def thetaErr (q b y : ℕ) : ℝ :=
  (∑ n ∈ (Icc 1 y).filter (fun n => n % q = b % q), chebyshevTheta n) -
    (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 y, chebyshevTheta n

lemma sum_not_coprime_theta_le {s : Finset ℕ} {m U : ℕ} (hm : m ≠ 0)
    (hs : ∀ d ∈ s, d ≤ U) :
    ∑ d ∈ s.filter (fun d => ¬ Nat.Coprime d m), chebyshevTheta d ≤
      (m.divisors.card : ℝ) * Real.log U := by
  have hlU : 0 ≤ Real.log U := Real.log_natCast_nonneg U
  have h1 : ∀ d ∈ s.filter (fun d => ¬ Nat.Coprime d m),
      chebyshevTheta d ≤ if d ∣ m then Real.log U else 0 := by
    intro d hd
    obtain ⟨hds, hcop⟩ := mem_filter.mp hd
    unfold chebyshevTheta
    by_cases hp : d.Prime
    · have hdm : d ∣ m := by
        by_contra h
        exact hcop (hp.coprime_iff_not_dvd.mpr h)
      rw [if_pos hp, if_pos hdm]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hs d hds)
    · rw [if_neg hp]
      split_ifs
      · exact hlU
      · rfl
  refine (sum_le_sum h1).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hlU
  refine Nat.cast_le.mpr (card_le_card fun d hd => ?_)
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hm⟩

/-- `Λ` in a class on `(L, U]`, with a coprimality condition, against its average. -/
lemma interval_bound {L U q r b : ℕ} (hLU : L ≤ U) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    |(∑ d ∈ (Ioc L U).filter (fun d => Nat.Coprime d r ∧ d % q = b % q), (Λ d : ℝ)) -
        (1 / (q.totient : ℝ)) *
          ∑ d ∈ (Ioc L U).filter (fun d => Nat.Coprime d (q * r)), (Λ d : ℝ)| ≤
      |thetaErr q b U| + |thetaErr q b L| +
        2 * (((q * r).divisors.card : ℝ) * Real.log U) +
        2 * (Chebyshev.psi U - Chebyshev.theta U) := by
  have hqr : q * r ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hrτ : (r.divisors.card : ℝ) ≤ ((q * r).divisors.card : ℝ) := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hqr (dvd_mul_left r q))
  have hlU : 0 ≤ Real.log U := Real.log_natCast_nonneg U
  -- proper prime powers
  have hpp : ∀ s : Finset ℕ, s ⊆ Ioc L U →
      0 ≤ ∑ d ∈ s, ppErr d ∧ ∑ d ∈ s, ppErr d ≤ Chebyshev.psi U - Chebyshev.theta U := by
    intro s hs
    refine ⟨sum_nonneg fun d _ => ppErr_nonneg d, ?_⟩
    rw [← sum_ppErr_eq]
    refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ => ppErr_nonneg d
    have := mem_Ioc.mp (hs hd)
    exact mem_Icc.mpr ⟨by omega, this.2⟩
  have hsplit : ∀ s : Finset ℕ, ∑ d ∈ s, (Λ d : ℝ) =
      ∑ d ∈ s, chebyshevTheta d + ∑ d ∈ s, ppErr d := by
    intro s
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold ppErr
    ring
  -- coprimality
  set I := Ioc L U with hI
  set Ib := I.filter (fun d => d % q = b % q) with hIb
  have hIU : ∀ d ∈ I, d ≤ U := fun d hd => (mem_Ioc.mp hd).2
  have hR1 : ∑ d ∈ I.filter (fun d => Nat.Coprime d r ∧ d % q = b % q), chebyshevTheta d +
      ∑ d ∈ Ib.filter (fun d => ¬ Nat.Coprime d r), chebyshevTheta d =
      ∑ d ∈ Ib, chebyshevTheta d := by
    have h1 : I.filter (fun d => Nat.Coprime d r ∧ d % q = b % q) =
        Ib.filter (fun d => Nat.Coprime d r) := by
      rw [hIb, filter_filter]
      exact filter_congr fun d _ => and_comm
    rw [h1]
    exact sum_filter_add_sum_filter_not _ _ _
  have hR2 : ∑ d ∈ I.filter (fun d => Nat.Coprime d (q * r)), chebyshevTheta d +
      ∑ d ∈ I.filter (fun d => ¬ Nat.Coprime d (q * r)), chebyshevTheta d =
      ∑ d ∈ I, chebyshevTheta d := sum_filter_add_sum_filter_not _ _ _
  have hR1le : ∑ d ∈ Ib.filter (fun d => ¬ Nat.Coprime d r), chebyshevTheta d ≤
      ((q * r).divisors.card : ℝ) * Real.log U := by
    refine (sum_not_coprime_theta_le (U := U) (by omega)
      (fun d hd => hIU d (mem_filter.mp hd).1)).trans ?_
    exact mul_le_mul_of_nonneg_right hrτ hlU
  have hR2le : ∑ d ∈ I.filter (fun d => ¬ Nat.Coprime d (q * r)), chebyshevTheta d ≤
      ((q * r).divisors.card : ℝ) * Real.log U := sum_not_coprime_theta_le hqr hIU
  have hR10 : 0 ≤ ∑ d ∈ Ib.filter (fun d => ¬ Nat.Coprime d r), chebyshevTheta d :=
    sum_nonneg fun d _ => chebyshevTheta_nonneg d
  have hR20 : 0 ≤ ∑ d ∈ I.filter (fun d => ¬ Nat.Coprime d (q * r)), chebyshevTheta d :=
    sum_nonneg fun d _ => chebyshevTheta_nonneg d
  -- the interval as a difference of initial segments
  have hunion : ∀ f : ℕ → ℝ, ∑ d ∈ Icc 1 L, f d + ∑ d ∈ I, f d = ∑ d ∈ Icc 1 U, f d := by
    intro f
    have h1 : ∀ n : ℕ, Icc 1 n = Ioc 0 n := by
      intro n
      ext m
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [h1, h1, hI]
    exact sum_Ioc_consecutive f (Nat.zero_le L) hLU
  have hmain : ∑ d ∈ Ib, chebyshevTheta d -
      (1 / (q.totient : ℝ)) * ∑ d ∈ I, chebyshevTheta d =
      thetaErr q b U - thetaErr q b L := by
    have h1 := hunion chebyshevTheta
    have h2 := hunion (fun d => if d % q = b % q then chebyshevTheta d else 0)
    rw [← sum_filter, ← sum_filter, ← sum_filter, ← hIb] at h2
    unfold thetaErr
    rw [← h1, ← h2]
    ring
  set φ : ℝ := 1 / (q.totient : ℝ) with hφ
  have hφ0 : 0 ≤ φ := by positivity
  have hφ1 : φ ≤ 1 := by
    have : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    rw [hφ, div_le_one (by positivity)]
    exact this
  have hP1 := hpp (I.filter (fun d => Nat.Coprime d r ∧ d % q = b % q)) (filter_subset _ _)
  have hP2 := hpp (I.filter (fun d => Nat.Coprime d (q * r))) (filter_subset _ _)
  rw [hsplit, hsplit]
  set A1 := ∑ d ∈ I.filter (fun d => Nat.Coprime d r ∧ d % q = b % q), chebyshevTheta d
  set B1 := ∑ d ∈ I.filter (fun d => Nat.Coprime d (q * r)), chebyshevTheta d
  set P1 := ∑ d ∈ I.filter (fun d => Nat.Coprime d r ∧ d % q = b % q), ppErr d
  set P2 := ∑ d ∈ I.filter (fun d => Nat.Coprime d (q * r)), ppErr d
  set R1 := ∑ d ∈ Ib.filter (fun d => ¬ Nat.Coprime d r), chebyshevTheta d
  set R2 := ∑ d ∈ I.filter (fun d => ¬ Nat.Coprime d (q * r)), chebyshevTheta d
  set Tb := ∑ d ∈ Ib, chebyshevTheta d
  set T := ∑ d ∈ I, chebyshevTheta d
  have key : A1 + P1 - φ * (B1 + P2) =
      (thetaErr q b U - thetaErr q b L) - R1 + φ * R2 + P1 - φ * P2 := by
    rw [← hmain]
    have e1 : A1 = Tb - R1 := by linarith
    have e2 : B1 = T - R2 := by linarith
    rw [e1, e2]
    ring
  rw [key]
  have hφR2 : φ * R2 ≤ R2 := mul_le_of_le_one_left hR20 hφ1
  have hφP2 : φ * P2 ≤ P2 := mul_le_of_le_one_left hP2.1 hφ1
  have hφR20 : 0 ≤ φ * R2 := mul_nonneg hφ0 hR20
  have hφP20 : 0 ≤ φ * P2 := mul_nonneg hφ0 hP2.1
  have hE1 := le_abs_self (thetaErr q b U)
  have hE2 := neg_abs_le (thetaErr q b U)
  have hE3 := le_abs_self (thetaErr q b L)
  have hE4 := neg_abs_le (thetaErr q b L)
  rw [abs_le]
  constructor <;> linarith [hP1.1, hP1.2, hP2.2]

/-- The `j`-th piece of `betaII`: the terms `m = j d` with `d > u`. -/
noncomputable def betaPiece (u M₁ Y : ℝ) (r j m : ℕ) : ℝ :=
  if j ∣ m ∧ M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ Y ∧ Nat.Coprime m r ∧ u < ((m / j : ℕ) : ℝ) then
    Λ (m / j)
  else 0

lemma betaPiece_supp {u M₁ Y : ℝ} (hM₁ : 0 < M₁) {r j m : ℕ} (h : betaPiece u M₁ Y r j m ≠ 0) :
    m ∈ Icc 1 ⌊Y⌋₊ := by
  unfold betaPiece at h
  split_ifs at h with hw
  · exact mem_Icc_of_window hM₁ hw.2.1 hw.2.2.1
  · exact absurd rfl h

lemma betaII_eq_sum_betaPiece {ε₀ x M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hx : 0 < x) {r m : ℕ} :
    (if M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ M₂ ∧ Nat.Coprime m r then betaII ε₀ x m else 0) =
      ∑ j ∈ Icc 1 ⌊min M₂ (3 * x) / x ^ ε₀⌋₊,
        betaPiece (x ^ ε₀) M₁ (min M₂ (3 * x)) r j m := by
  have hu : 0 < x ^ ε₀ := Real.rpow_pos_of_pos hx _
  set u := x ^ ε₀ with hudef
  set Y := min M₂ (3 * x) with hY
  by_cases hw : M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ Y ∧ Nat.Coprime m r
  swap
  · have h0 : ∑ j ∈ Icc 1 ⌊Y / u⌋₊, betaPiece u M₁ Y r j m = 0 := by
      refine sum_eq_zero fun j _ => ?_
      unfold betaPiece
      rw [if_neg (fun h => hw ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)]
    rw [h0]
    split_ifs with h
    swap
    · rfl
    unfold betaII
    rw [if_neg]
    intro h3
    exact hw ⟨h.1, le_min h.2.1 h3, h.2.2⟩
  obtain ⟨h1, h2, h3⟩ := hw
  have hm3 : (m : ℝ) ≤ 3 * x := h2.trans (min_le_right _ _)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at h1
    linarith
  rw [if_pos ⟨h1, h2.trans (min_le_left _ _), h3⟩]
  unfold betaII
  rw [if_pos hm3, ← hudef, ← Nat.sum_div_divisors m (fun d => truncGT Λ u d)]
  have hterm : ∀ j : ℕ, betaPiece u M₁ Y r j m =
      if j ∣ m then truncGT Λ u (m / j) else 0 := by
    intro j
    unfold betaPiece
    by_cases hj : j ∣ m
    · rw [if_pos hj, truncGT_apply]
      by_cases hlt : u < ((m / j : ℕ) : ℝ)
      · rw [if_pos hlt, if_pos ⟨hj, h1, h2, h3, hlt⟩]
      · rw [if_neg hlt, if_neg (fun h => hlt h.2.2.2.2)]
    · rw [if_neg hj, if_neg (fun h => hj h.1)]
  simp_rw [hterm]
  rw [← sum_filter]
  symm
  refine sum_subset (fun j hj => ?_) (fun j hj hnot => ?_)
  · exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hj).2, hm0⟩
  · have hjm : j ∣ m := Nat.dvd_of_mem_divisors hj
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors hj
    rw [truncGT_apply, if_neg]
    intro hlt
    refine hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, ?_⟩, hjm⟩)
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hu]
    have h4 : (j : ℝ) * ((m / j : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hjm
    calc (j : ℝ) * u ≤ (j : ℝ) * ((m / j : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
      _ = (m : ℝ) := h4
      _ ≤ Y := h2

/-- Reindexing a piece by `m = j d`. -/
lemma sum_betaPiece_eq {u M₁ Y : ℝ} (hu : 0 ≤ u) (hM₁ : 0 < M₁) (hY : 0 ≤ Y) {r j : ℕ}
    (hj : 1 ≤ j) (hjr : Nat.Coprime j r) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ d, P (j * d) ↔ Q d) :
    ∑ m ∈ Icc 1 ⌊Y⌋₊, (if P m then betaPiece u M₁ Y r j m else 0) =
      ∑ d ∈ (Ioc (max ⌊u⌋₊ (⌈M₁ / j⌉₊ - 1)) ⌊Y / j⌋₊).filter
        (fun d => Nat.Coprime d r ∧ Q d), (Λ d : ℝ) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hwin : ∀ d : ℕ, d ∈ Ioc (max ⌊u⌋₊ (⌈M₁ / j⌉₊ - 1)) ⌊Y / j⌋₊ ↔
      u < (d : ℝ) ∧ M₁ ≤ ((j * d : ℕ) : ℝ) ∧ ((j * d : ℕ) : ℝ) ≤ Y := by
    intro d
    have e1 : M₁ / j ≤ (d : ℝ) ↔ M₁ ≤ ((j * d : ℕ) : ℝ) := by
      rw [div_le_iff₀ hj0, Nat.cast_mul, mul_comm]
    have e2 : d ≤ ⌊Y / j⌋₊ ↔ ((j * d : ℕ) : ℝ) ≤ Y := by
      rw [Nat.le_floor_iff (div_nonneg hY hj0.le), le_div_iff₀ hj0, Nat.cast_mul, mul_comm]
    rw [mem_Ioc, max_lt_iff, Nat.floor_lt hu, e2]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hd0 : 0 < d := by
        have : (0 : ℝ) < (d : ℝ) := lt_of_le_of_lt hu h1
        exact_mod_cast this
      refine ⟨h1, e1.mp (Nat.ceil_le.mp (by omega)), h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hd0 : 0 < d := by
        have : (0 : ℝ) < (d : ℝ) := lt_of_le_of_lt hu h1
        exact_mod_cast this
      have h4 := Nat.ceil_le.mpr (e1.mpr h2)
      exact ⟨⟨h1, by omega⟩, h3⟩
  set I := Ioc (max ⌊u⌋₊ (⌈M₁ / j⌉₊ - 1)) ⌊Y / j⌋₊ with hI
  have hsub : (I.filter (fun d => Nat.Coprime d r ∧ Q d)).image (fun d => j * d) ⊆
      Icc 1 ⌊Y⌋₊ := by
    intro m hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    have hw := (hwin d).mp (mem_filter.mp hd).1
    exact mem_Icc_of_window hM₁ hw.2.1 hw.2.2
  rw [← sum_subset hsub, sum_image]
  · refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hd2, hd3⟩ := mem_filter.mp hd
    have hw := (hwin d).mp hd1
    rw [if_pos ((hPQ d).mpr hd3)]
    have hdiv : j * d / j = d := Nat.mul_div_cancel_left d hj
    unfold betaPiece
    rw [hdiv, if_pos ⟨dvd_mul_right j d, hw.2.1, hw.2.2,
      Nat.coprime_mul_iff_left.mpr ⟨hjr, hd2⟩, hw.1⟩]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hj h
  · intro m _ hm
    split_ifs with hP
    swap
    · rfl
    unfold betaPiece
    rw [if_neg]
    rintro ⟨⟨d, rfl⟩, h1, h2, h3, h4⟩
    rw [Nat.mul_div_cancel_left d hj] at h4
    refine hm (mem_image.mpr ⟨d, mem_filter.mpr ⟨(hwin d).mpr ⟨h4, h1, h2⟩, ?_, (hPQ d).mp hP⟩,
      rfl⟩)
    exact (Nat.coprime_mul_iff_left.mp h3).2

lemma betaII_siegelWalfisz (hSW : SiegelWalfiszTheta) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ A' : ℝ, 1 ≤ A' → ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ᶠ x in atTop, ∀ M₁ M₂ : ℝ, x ^ (ε₀ / 2 / 2) ≤ M₁ → M₁ ≤ M₂ →
        ∀ q ≥ 1, ∀ r ≥ 1, ∀ a : ℕ, Nat.Coprime a q →
          |discrepancy (fun m => if M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ M₂ ∧ Nat.Coprime m r then
              betaII ε₀ x m else 0) q a| ≤
            C * (((q * r).divisors.card : ℝ) ^ K) * M₂ * (Real.log x) ^ (-A') := by
  intro A' hA'
  obtain ⟨C₀, hC₀, hE⟩ := hSW (A' + 1) (by linarith)
  set κ : ℝ := (ε₀ / 2) ^ (-(A' + 1)) with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (by linarith) _
  refine ⟨4 * (2 * C₀ * κ + 12), 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (3 : ℝ),
    eventually_log_rpow_le (1 + (A' + 1)) (δ := ε₀ / 4) (by linarith),
    (tendsto_rpow_atTop (show (0 : ℝ) < ε₀ / 2 by linarith)).eventually_ge_atTop 6]
    with x hxe hx3 hlog hbig
  intro M₁ M₂ hM₁ hM₁₂ q hq r hr a ha
  have hx0 : 0 < x := by linarith
  have hl1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hl0 : 0 < Real.log x := lt_of_lt_of_le one_pos hl1
  have hM₁0 : 0 < M₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hM₁
  have hu : 0 < x ^ ε₀ := Real.rpow_pos_of_pos hx0 _
  set u := x ^ ε₀ with hudef
  set Y := min M₂ (3 * x) with hY
  have hY0 : 0 ≤ Y := le_min (le_trans hM₁0.le hM₁₂) (by linarith)
  have hY3 : Y ≤ 3 * x := min_le_right _ _
  set τ : ℝ := ((q * r).divisors.card : ℝ) with hτ
  have hqr : q * r ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hτ1 : 1 ≤ τ := by
    rw [hτ]
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hqr⟩
  set L : ℝ := (Real.log x) ^ (-(A' + 1)) with hLdef
  have hL0 : 0 ≤ L := Real.rpow_nonneg hl0.le _
  set t : ℝ := x ^ (ε₀ / 4) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx0 _
  have htsq : t * t = x ^ (ε₀ / 2) := by
    rw [ht, ← Real.rpow_add hx0]
    congr 1
    ring
  have htt : t ≤ x ^ (ε₀ / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsu : x ^ (ε₀ / 2) * x ^ (ε₀ / 2) = u := by
    rw [hudef, ← Real.rpow_add hx0]
    congr 1
    ring
  have hlogL : Real.log x ≤ t * L := by
    have h1 : Real.log x * (Real.log x) ^ (A' + 1) ≤ t := by
      have h2 : (Real.log x) ^ (1 + (A' + 1)) = Real.log x * (Real.log x) ^ (A' + 1) := by
        rw [Real.rpow_add hl0, Real.rpow_one]
      rw [← h2]
      exact hlog
    have h3 : (Real.log x) ^ (A' + 1) * L = 1 := by
      rw [hLdef, ← Real.rpow_add hl0, add_neg_cancel, Real.rpow_zero]
    calc Real.log x = Real.log x * (Real.log x) ^ (A' + 1) * L := by rw [mul_assoc, h3, mul_one]
      _ ≤ t * L := mul_le_mul_of_nonneg_right h1 hL0
  have hlog3 : Real.log (3 * x) ≤ 2 * Real.log x := by
    have h1 : Real.log (3 * x) ≤ Real.log (x * x) :=
      Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right hx3 hx0.le)
    rw [Real.log_mul hx0.ne' hx0.ne'] at h1
    linarith
  set J : ℕ := ⌊Y / u⌋₊ with hJ
  have hfun : (fun m : ℕ => if M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ M₂ ∧ Nat.Coprime m r then
      betaII ε₀ x m else 0) = fun m : ℕ => ∑ j ∈ Icc 1 J, betaPiece u M₁ Y r j m := by
    funext m
    exact betaII_eq_sum_betaPiece hM₁0 hx0
  rw [hfun, discrepancy_sum (Icc 1 J) (fun j m => betaPiece u M₁ Y r j m) (Icc 1 ⌊Y⌋₊)
    (fun j _ m hm => betaPiece_supp hM₁0 hm)]
  -- the bound for one piece
  have hpiece : ∀ j ∈ Icc 1 J, |discrepancy (betaPiece u M₁ Y r j) q a| ≤
      (2 * C₀ * κ + 12) * τ * L * Y * (1 / (j : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hbound0 : 0 ≤ (2 * C₀ * κ + 12) * τ * L * Y * (1 / (j : ℝ)) := by
      have : 0 ≤ 2 * C₀ * κ + 12 := by positivity
      have : 0 ≤ τ := le_trans zero_le_one hτ1
      positivity
    rw [discrepancy_eq_finset_sum (S := Icc 1 ⌊Y⌋₊) (fun m hm => betaPiece_supp hM₁0 hm)]
    by_cases hjqr : Nat.Coprime j (q * r)
    swap
    · have hvan : ∀ m : ℕ, Nat.Coprime m q → betaPiece u M₁ Y r j m = 0 := by
        intro m hm
        unfold betaPiece
        rw [if_neg]
        rintro ⟨hjm, _, _, hmr, _⟩
        exact hjqr (Nat.Coprime.mul_right (hm.coprime_dvd_left hjm) (hmr.coprime_dvd_left hjm))
      have h1 : ∑ m ∈ Icc 1 ⌊Y⌋₊, (if m % q = a % q then betaPiece u M₁ Y r j m else 0) = 0 := by
        refine sum_eq_zero fun m _ => ?_
        split_ifs with h
        · exact hvan m ((Nat.ModEq.gcd_eq h).trans ha)
        · rfl
      have h2 : ∑ m ∈ Icc 1 ⌊Y⌋₊, (if Nat.Coprime m q then betaPiece u M₁ Y r j m else 0) = 0 := by
        refine sum_eq_zero fun m _ => ?_
        split_ifs with h
        · exact hvan m h
        · rfl
      rw [h1, h2]
      simpa using hbound0
    obtain ⟨hjq, hjr⟩ := Nat.coprime_mul_iff_right.mp hjqr
    obtain ⟨b, hbq, hb⟩ := exists_mul_mod_eq_iff (by omega : 0 < q) hjq ha
    rw [sum_betaPiece_eq hu.le hM₁0 hY0 hj1 hjr (fun m => m % q = a % q)
        (fun d => d % q = b % q) hb,
      sum_betaPiece_eq hu.le hM₁0 hY0 hj1 hjr (fun m => Nat.Coprime m q)
        (fun d => Nat.Coprime d q)
        (fun d => by rw [Nat.coprime_mul_iff_left]; exact and_iff_right hjq)]
    have hcop : ∀ I : Finset ℕ, I.filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d q) =
        I.filter (fun d => Nat.Coprime d (q * r)) := by
      intro I
      refine filter_congr fun d _ => ?_
      rw [Nat.coprime_mul_iff_right, and_comm]
    rw [hcop]
    set l : ℕ := max ⌊u⌋₊ (⌈M₁ / j⌉₊ - 1) with hl
    set U : ℕ := ⌊Y / j⌋₊ with hU
    by_cases hlU : l ≤ U
    swap
    · rw [Ioc_eq_empty (fun h => hlU h.le)]
      simpa using hbound0
    refine (interval_bound hlU hq hr).trans ?_
    -- sizes
    have hUY : (U : ℝ) ≤ Y / j := Nat.floor_le (div_nonneg hY0 hj0.le)
    have hsl : x ^ (ε₀ / 2) ≤ (l : ℝ) := by
      have h1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      have h2 : (⌊u⌋₊ : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_max_left _ _
      have h3 : 6 * x ^ (ε₀ / 2) ≤ u := by
        rw [← hsu]
        exact mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hx0.le _)
      linarith
    have hl3 : (3 : ℝ) ≤ (l : ℝ) := le_trans (le_trans (by norm_num) hbig) hsl
    have hlUR : (l : ℝ) ≤ (U : ℝ) := by exact_mod_cast hlU
    have hsU : x ^ (ε₀ / 2) ≤ (U : ℝ) := hsl.trans hlUR
    have hsY : x ^ (ε₀ / 2) ≤ Y / j := hsU.trans hUY
    have hU3 : (U : ℝ) ≤ 3 * x := by
      refine hUY.trans (le_trans ?_ hY3)
      exact div_le_self hY0 (by exact_mod_cast hj1)
    have hUpos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le (by linarith) (hl3.trans hlUR)
    have hlogU : Real.log U ≤ 2 * Real.log x := (Real.log_le_log hUpos hU3).trans hlog3
    have hlogU0 : 0 ≤ Real.log U := Real.log_natCast_nonneg U
    -- Siegel–Walfisz at the two ends
    have hSWn : ∀ n : ℕ, x ^ (ε₀ / 2) ≤ (n : ℝ) → (3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ Y / j →
        |thetaErr q b n| ≤ C₀ * κ * L * (Y / j) := by
      intro n hsn h3n hnY
      have h := hE (n : ℝ) h3n q hq b hbq
      rw [Nat.floor_natCast] at h
      refine le_trans h ?_
      have h1 : ε₀ / 2 * Real.log x ≤ Real.log n := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx0 (ε₀ / 2)) hsn
        rwa [Real.log_rpow hx0] at this
      have h2 : (Real.log n) ^ (-(A' + 1)) ≤ κ * L := by
        have h3 := Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith : (0 : ℝ) < ε₀ / 2) hl0) h1
          (by linarith : -(A' + 1) ≤ 0)
        rwa [Real.mul_rpow (by linarith : (0 : ℝ) ≤ ε₀ / 2) hl0.le] at h3
      have h4 : 0 ≤ (Real.log n) ^ (-(A' + 1)) :=
        Real.rpow_nonneg (Real.log_natCast_nonneg n) _
      calc C₀ * (n : ℝ) * (Real.log n) ^ (-(A' + 1))
          ≤ C₀ * (Y / j) * (κ * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnY hC₀.le) h2 h4
              (mul_nonneg hC₀.le (div_nonneg hY0 hj0.le))
        _ = C₀ * κ * L * (Y / j) := by ring
    have hEU := hSWn U hsU (hl3.trans hlUR) hUY
    have hEl := hSWn l hsl hl3 (hlUR.trans hUY)
    -- coprimality terms
    have hcopterm : Real.log U ≤ 2 * (L * (Y / j)) := by
      refine hlogU.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine hlogL.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (htt.trans hsY) hL0
    -- prime powers
    have hppterm : Chebyshev.psi U - Chebyshev.theta U ≤ 4 * (L * (Y / j)) := by
      have hU1 : 1 ≤ U := by exact_mod_cast hUpos
      refine (psi_sub_theta_nat_le hU1).trans ?_
      have hYj0 : 0 ≤ Y / j := div_nonneg hY0 hj0.le
      have hsq : Real.sqrt U * t ≤ Y / j := by
        have h1 : t ≤ Real.sqrt (Y / j) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [sq, htsq]
          exact hsY
        calc Real.sqrt U * t ≤ Real.sqrt (Y / j) * Real.sqrt (Y / j) :=
              mul_le_mul (Real.sqrt_le_sqrt hUY) h1 ht0.le (Real.sqrt_nonneg _)
          _ = Y / j := Real.mul_self_sqrt hYj0
      have h2 : Real.sqrt U * Real.log x ≤ L * (Y / j) := by
        calc Real.sqrt U * Real.log x ≤ Real.sqrt U * (t * L) :=
              mul_le_mul_of_nonneg_left hlogL (Real.sqrt_nonneg _)
          _ = L * (Real.sqrt U * t) := by ring
          _ ≤ L * (Y / j) := mul_le_mul_of_nonneg_left hsq hL0
      calc 2 * Real.sqrt U * Real.log U ≤ 2 * Real.sqrt U * (2 * Real.log x) :=
            mul_le_mul_of_nonneg_left hlogU (by positivity)
        _ = 4 * (Real.sqrt U * Real.log x) := by ring
        _ ≤ 4 * (L * (Y / j)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    -- assembly
    have hW0 : 0 ≤ L * (Y / j) := mul_nonneg hL0 (div_nonneg hY0 hj0.le)
    have hτ0 : 0 ≤ τ := le_trans zero_le_one hτ1
    have h5 : τ * Real.log U ≤ τ * (2 * (L * (Y / j))) := mul_le_mul_of_nonneg_left hcopterm hτ0
    have hCκ : 0 ≤ 2 * C₀ * κ := by positivity
    have h6 : (2 * C₀ * κ) * (L * (Y / j)) ≤ (2 * C₀ * κ) * (τ * (L * (Y / j))) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW0 hτ1) hCκ
    have h7 : L * (Y / j) ≤ τ * (L * (Y / j)) := le_mul_of_one_le_left hW0 hτ1
    have h8 : (2 * C₀ * κ + 12) * τ * L * Y * (1 / (j : ℝ)) =
        (2 * C₀ * κ) * (τ * (L * (Y / j))) + 12 * (τ * (L * (Y / j))) := by ring
    have h9 : C₀ * κ * L * (Y / j) + C₀ * κ * L * (Y / j) = (2 * C₀ * κ) * (L * (Y / j)) := by ring
    rw [h8]
    linarith
  -- sum over `j`
  have hharm : ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) ≤ 4 * Real.log x := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h]
      simp
      linarith
    have h1 : (J : ℝ) ≤ Y / u := Nat.floor_le (div_nonneg hY0 hu.le)
    have hu1 : 1 ≤ u := Real.one_le_rpow (by linarith) hε₀.le
    have h2 : (J : ℝ) ≤ 3 * x := h1.trans ((div_le_self hY0 hu1).trans hY3)
    have h3 : Real.log J ≤ Real.log (3 * x) := Real.log_le_log (by exact_mod_cast h) h2
    have h4 := harmonic_sum_le h
    linarith
  have hτ0 : 0 ≤ τ := le_trans zero_le_one hτ1
  have hconst : 0 ≤ (2 * C₀ * κ + 12) * τ * L * Y := by
    have : 0 ≤ 2 * C₀ * κ + 12 := by positivity
    positivity
  have hLlog : L * Real.log x = (Real.log x) ^ (-A') := by
    rw [hLdef, ← Real.rpow_add_one hl0.ne']
    congr 1
    ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpiece).trans ?_)
  rw [← mul_sum, pow_one]
  refine (mul_le_mul_of_nonneg_left hharm hconst).trans ?_
  have hfinal : (2 * C₀ * κ + 12) * τ * L * Y * (4 * Real.log x) =
      4 * (2 * C₀ * κ + 12) * τ * Y * (Real.log x) ^ (-A') := by
    rw [← hLlog]
    ring
  rw [hfinal]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hl0.le _)
  refine mul_le_mul_of_nonneg_left (min_le_left _ _) ?_
  have : 0 ≤ 2 * C₀ * κ + 12 := by positivity
  positivity

/-! ### 7. Assembly -/

/-- Vaughan's identity for `θ` on a window inside `[x, 3x]`. -/
lemma theta_window_decomposition {ε₀ x X₁ X₂ : ℝ} (hx : 1 < x) (hε₀1 : ε₀ < 1)
    (hbig : 3 ≤ x ^ (ε₀ / 2)) (hε₀ : 0 < ε₀) (hX₁ : x ≤ X₁) (hX₂ : X₂ ≤ 3 * x) (n : ℕ) :
    (if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then chebyshevTheta n else 0) =
      typeI (fun d => coefI (x ^ ε₀) d) ⌊x ^ ε₀⌋₊ (fun k => Real.log k) X₁ X₂ n -
        typeI (fun d => coefII (x ^ ε₀) d) ⌊x ^ ε₀ * x ^ ε₀⌋₊ (fun _ => 1) X₁ X₂ n +
        (if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then
          dirichletConv (alphaII ε₀ x) (betaII ε₀ x) n else 0) -
        (if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then ppErr n else 0) := by
  unfold typeI
  by_cases hw : X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂
  swap
  · simp only [if_neg hw]
    ring
  simp only [if_pos hw]
  have hx0 : 0 < x := by linarith
  have hn3 : (n : ℝ) ≤ 3 * x := hw.2.trans hX₂
  have hnx : x ≤ (n : ℝ) := hX₁.trans hw.1
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hnx
    linarith
  have hu0 : 0 ≤ x ^ ε₀ := Real.rpow_nonneg hx0.le _
  have hux : x ^ ε₀ < x := by
    calc x ^ ε₀ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx hε₀1
      _ = x := Real.rpow_one x
  have h1 : (coefI (x ^ ε₀) * ArithmeticFunction.log) n =
      ∑ d ∈ Icc 1 ⌊x ^ ε₀⌋₊, if d ∣ n then coefI (x ^ ε₀) d * Real.log ((n / d : ℕ) : ℝ)
        else 0 :=
    mul_apply_eq_sum_Icc _ _ (fun k => Real.log k) _ (fun d hd => coefI_eq_zero hu0 hd)
      (fun m _ => ArithmeticFunction.log_apply) hn0
  have h2 : (coefII (x ^ ε₀) * (ζ : ArithmeticFunction ℝ)) n =
      ∑ d ∈ Icc 1 ⌊x ^ ε₀ * x ^ ε₀⌋₊, if d ∣ n then coefII (x ^ ε₀) d * 1 else 0 :=
    mul_apply_eq_sum_Icc _ _ (fun _ => 1) _ (fun d hd => coefII_eq_zero hu0 hd)
      (fun m hm => by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hm, Nat.cast_one]) hn0
  have h3 := typeII_eq (ε₀ := ε₀) hx.le hbig hn3
  have hv := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan (x ^ ε₀) (x ^ ε₀))
  simp only [ArithmeticFunction.add_apply] at hv
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply] at hv
  have h0 : truncLE Λ (x ^ ε₀) n = 0 := by
    rw [truncLE_apply, if_neg]
    exact not_le.mpr (lt_of_lt_of_le hux hnx)
  have h1' : (truncLE (μ : ArithmeticFunction ℝ) (x ^ ε₀) * ArithmeticFunction.log) n =
      ∑ d ∈ Icc 1 ⌊x ^ ε₀⌋₊, if d ∣ n then coefI (x ^ ε₀) d * Real.log ((n / d : ℕ) : ℝ)
        else 0 := h1
  have h2' : (truncLE Λ (x ^ ε₀) * truncLE (μ : ArithmeticFunction ℝ) (x ^ ε₀) *
        (ζ : ArithmeticFunction ℝ)) n =
      ∑ d ∈ Icc 1 ⌊x ^ ε₀ * x ^ ε₀⌋₊, if d ∣ n then coefII (x ^ ε₀) d * 1 else 0 := h2
  rw [h0, h1', h2', h3] at hv
  unfold ppErr
  linarith

end ThetaLevelProof

open ThetaLevelProof

/-- **Polymath8b Proposition 2.7.** `GEH[ϑ]`, in the windowed form `GEHCutoff ϑ`, implies `EH[ϑ]`
for the prime weight `θ`, given the Siegel–Walfisz theorem. -/
theorem thetaLevelU_of_cutoff {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hC : GEHCutoff ϑ) (hSW : SiegelWalfiszTheta) : ThetaLevelU ϑ := by
  intro A hA
  set ε₀ : ℝ := (1 - ϑ) / 4 with hε₀def
  have hε₀ : 0 < ε₀ := by rw [hε₀def]; linarith
  have hε₀1 : ε₀ < 1 := by rw [hε₀def]; linarith
  -- the Type II term
  have hII : HasLevelUniform ϑ (fun x n => dirichletConv (alphaII ε₀ x) (betaII ε₀ x) n) := by
    refine hC (alphaII ε₀) (betaII ε₀) (ε₀ / 2) (by linarith) ?_ ?_ ?_
      (betaII_siegelWalfisz hSW hε₀)
    · refine ⟨1, 0, Eventually.of_forall fun x n => ?_⟩
      rw [Real.rpow_zero, mul_one]
      exact abs_alphaII_le ε₀ x n
    · refine ⟨2, 1, ?_⟩
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx m
      have hx0 : 0 < x := by linarith
      refine ⟨betaII_nonneg ε₀ x m, (betaII_le (by linarith) m).trans ?_⟩
      rw [Real.rpow_one]
      have h1 : Real.log (3 * x) ≤ Real.log (x * x) :=
        Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right hx hx0.le)
      rw [Real.log_mul hx0.ne' hx0.ne'] at h1
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx n hn
      unfold alphaII at hn
      split_ifs at hn with h
      · refine ⟨le_trans ?_ h.1.le, h.2⟩
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      · exact absurd rfl hn
  obtain ⟨C₂, hC₂, hev₂⟩ := hII A hA
  obtain ⟨C₃, hC₃, hev₃⟩ := primePow_level hϑ0 hϑ1 A hA
  have hσ : ϑ + 2 * ε₀ < 1 := by rw [hε₀def]; linarith
  refine ⟨3 + C₂ + C₃, by linarith, ?_⟩
  filter_upwards [hev₂, hev₃, eventually_rpow_mul_log_le hσ 1 A, eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (3 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < ε₀ / 2 by linarith)).eventually_ge_atTop 3]
    with x hx₂ hx₃ hx₁ hxe hx3 hbig X₁ X₂ hX₁ hX₂
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hl1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hl0 : 0 ≤ Real.log x := le_trans zero_le_one hl1
  have hX₁0 : 0 < X₁ := lt_of_lt_of_le hx0 hX₁
  set u := x ^ ε₀ with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1.le hε₀.le
  have hu0 : 0 ≤ u := le_trans zero_le_one hu1
  set Q : ℕ := ⌊x ^ ϑ⌋₊ with hQ
  have hQle : (Q : ℝ) ≤ x ^ ϑ := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  set N : ℕ := ⌊3 * x⌋₊ with hN
  -- the two Type I bounds
  set B₁ : ℝ := Real.log (3 * x) * ∑ d ∈ Icc 1 ⌊u⌋₊, |coefI u d| with hB₁
  set B₂ : ℝ := 1 * ∑ d ∈ Icc 1 ⌊u * u⌋₊, |coefII u d| with hB₂
  have hlog30 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hlog3 : Real.log (3 * x) ≤ 2 * Real.log x := by
    have h1 : Real.log (3 * x) ≤ Real.log (x * x) :=
      Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right hx3 hx0.le)
    rw [Real.log_mul hx0.ne' hx0.ne'] at h1
    linarith
  have hlogmono : Monotone (fun k : ℕ => Real.log k) := by
    intro a b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simpa using Real.log_natCast_nonneg b
    exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)
  have hlogM : ∀ k ≤ ⌊X₂⌋₊, Real.log k ≤ Real.log (3 * x) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hlog30
    have h1 : (k : ℝ) ≤ X₂ := (Nat.le_floor_iff' hk0.ne').mp hk
    exact Real.log_le_log (by exact_mod_cast hk0) (h1.trans hX₂)
  -- supports
  have hsupp : ∀ f : ℕ → ℝ, (∀ n : ℕ, ¬ (X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂) → f n = 0) →
      ∀ n, f n ≠ 0 → n ∈ Icc 0 N := by
    intro f hf n hn
    have hw : X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ := by
      by_contra h
      exact hn (hf n h)
    exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (hw.2.trans hX₂)⟩
  set f₁ := typeI (fun d => coefI u d) ⌊u⌋₊ (fun k => Real.log k) X₁ X₂ with hf₁
  set f₂ := typeI (fun d => coefII u d) ⌊u * u⌋₊ (fun _ => 1) X₁ X₂ with hf₂
  set f₃ : ℕ → ℝ := fun n => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then
    dirichletConv (alphaII ε₀ x) (betaII ε₀ x) n else 0 with hf₃
  set f₄ : ℕ → ℝ := fun n => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then ppErr n else 0 with hf₄
  have s₁ : ∀ n, f₁ n ≠ 0 → n ∈ Icc 0 N := hsupp f₁ fun n h => by
    rw [hf₁]; unfold typeI; rw [if_neg h]
  have s₂ : ∀ n, f₂ n ≠ 0 → n ∈ Icc 0 N := hsupp f₂ fun n h => by
    rw [hf₂]; unfold typeI; rw [if_neg h]
  have s₃ : ∀ n, f₃ n ≠ 0 → n ∈ Icc 0 N := hsupp f₃ fun n h => by
    rw [hf₃]; exact if_neg h
  have s₄ : ∀ n, f₄ n ≠ 0 → n ∈ Icc 0 N := hsupp f₄ fun n h => by
    rw [hf₄]; exact if_neg h
  have s₁₂ : ∀ n, f₁ n - f₂ n ≠ 0 → n ∈ Icc 0 N := by
    intro n hn
    by_contra h
    have e1 : f₁ n = 0 := by_contra fun h1 => h (s₁ n h1)
    have e2 : f₂ n = 0 := by_contra fun h2 => h (s₂ n h2)
    exact hn (by rw [e1, e2, sub_zero])
  have s₁₂₃ : ∀ n, f₁ n - f₂ n + f₃ n ≠ 0 → n ∈ Icc 0 N := by
    intro n hn
    by_contra h
    have e1 : f₁ n - f₂ n = 0 := by_contra fun h1 => h (s₁₂ n h1)
    have e2 : f₃ n = 0 := by_contra fun h2 => h (s₃ n h2)
    exact hn (by rw [e1, e2, add_zero])
  have hdec : (fun n : ℕ => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then chebyshevTheta n else 0) =
      fun n : ℕ => f₁ n - f₂ n + f₃ n - f₄ n := by
    funext n
    exact theta_window_decomposition hx1 hε₀1 hbig hε₀ hX₁ hX₂ n
  have hdisc : ∀ q a : ℕ,
      discrepancy (fun n : ℕ => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then chebyshevTheta n else 0)
          q a =
        discrepancy f₁ q a - discrepancy f₂ q a + discrepancy f₃ q a - discrepancy f₄ q a := by
    intro q a
    rw [hdec, discrepancy_sub s₁₂₃ s₄, discrepancy_add s₁₂ s₃, discrepancy_sub s₁ s₂]
  have hsup : ∀ q ∈ Icc 1 Q,
      (⨆ a : (ZMod q)ˣ, |discrepancy
        (fun n => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then chebyshevTheta n else 0) q a.val.val|) ≤
      (B₁ + B₂) + (⨆ a : (ZMod q)ˣ, |discrepancy f₃ q a.val.val|) +
        (⨆ a : (ZMod q)ˣ, |discrepancy f₄ q a.val.val|) := by
    intro q hq
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    haveI : NeZero q := ⟨hq0.ne'⟩
    refine ciSup_le fun a => ?_
    have ha : Nat.Coprime a.val.val q := ZMod.val_coe_unit_coprime a
    have h1 : |discrepancy f₁ q a.val.val| ≤ B₁ :=
      abs_discrepancy_typeI_le _ _ hlogmono (fun k => Real.log_natCast_nonneg k) hX₁0 hlog30
        hlogM hq0 ha
    have h2 : |discrepancy f₂ q a.val.val| ≤ B₂ :=
      abs_discrepancy_typeI_le _ _ monotone_const (fun _ => zero_le_one) hX₁0 zero_le_one
        (fun _ _ => le_rfl) hq0 ha
    have h3 : |discrepancy f₃ q a.val.val| ≤
        ⨆ a : (ZMod q)ˣ, |discrepancy f₃ q a.val.val| :=
      le_ciSup (f := fun a : (ZMod q)ˣ => |discrepancy f₃ q a.val.val|)
        (Set.finite_range _).bddAbove a
    have h4 : |discrepancy f₄ q a.val.val| ≤
        ⨆ a : (ZMod q)ˣ, |discrepancy f₄ q a.val.val| :=
      le_ciSup (f := fun a : (ZMod q)ˣ => |discrepancy f₄ q a.val.val|)
        (Set.finite_range _).bddAbove a
    rw [hdisc]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add h1 h2)) h3)) h4)
  -- size of the Type I contribution
  have hB₁0 : 0 ≤ B₁ := mul_nonneg hlog30 (sum_nonneg fun _ _ => abs_nonneg _)
  have hB₂0 : 0 ≤ B₂ := mul_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)
  have huu : u * u = x ^ (2 * ε₀) := by
    rw [hu, ← Real.rpow_add hx0, two_mul]
  have hule : u ≤ u * u := le_mul_of_one_le_left hu0 hu1
  have hB : B₁ + B₂ ≤ 3 * x ^ (2 * ε₀) * Real.log x := by
    have h1 : B₁ ≤ (2 * Real.log x) * (u * u) :=
      mul_le_mul hlog3 ((sum_abs_coefI_le hu0).trans hule)
        (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have h2 : B₂ ≤ u * u * Real.log x := by
      rw [hB₂, one_mul]
      refine (sum_abs_coefII_le hu1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [huu, Real.log_rpow hx0]
      refine mul_le_of_le_one_left hl0 ?_
      rw [hε₀def]
      linarith
    rw [← huu]
    linarith
  have hI : (Q : ℝ) * (B₁ + B₂) ≤ 3 * (x * (Real.log x) ^ (-A)) := by
    rw [Real.rpow_one] at hx₁
    calc (Q : ℝ) * (B₁ + B₂) ≤ x ^ ϑ * (3 * x ^ (2 * ε₀) * Real.log x) :=
          mul_le_mul hQle hB (add_nonneg hB₁0 hB₂0) (Real.rpow_nonneg hx0.le _)
      _ = 3 * (x ^ (ϑ + 2 * ε₀) * Real.log x) := by
          rw [Real.rpow_add hx0]
          ring
      _ ≤ 3 * (x * (Real.log x) ^ (-A)) := mul_le_mul_of_nonneg_left hx₁ (by norm_num)
  have hII' := hx₂ X₁ X₂ hX₁ hX₂
  have hIII := hx₃ X₁ X₂ hX₁ hX₂
  refine (sum_le_sum hsup).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hfinal : (3 + C₂ + C₃) * x * (Real.log x) ^ (-A) =
      3 * (x * (Real.log x) ^ (-A)) + C₂ * x * (Real.log x) ^ (-A) +
        C₃ * x * (Real.log x) ^ (-A) := by ring
  rw [hfinal]
  exact add_le_add (add_le_add hI hII') hIII

end GEHPrimeGaps
