/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces2
public import GEHPrimeGaps.Arithmetic.DivisorBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `GEH` with the convolution cut to a window

`GEHAt ϑ` (Polymath8b, Claim 2.6) concerns `α ⋆ β` with both sequences supported on dyadic blocks
and no restriction on `n`. This file derives `GEHCutoff ϑ`, where `α` lives on the long range
`[x^ε, x^(1-ε)]` and `n` is cut to a window `[X₁, X₂] ⊆ [x, 3x]`, uniformly in the window.

The range of `α` is split into blocks of ratio `1 + (log x)^(-k)`. On each block the window is
replaced by a condition on the cofactor alone; the error is at most a sum of two convolutions of the
same shape, which are again handled by `GEHAt`, plus their means, which are bounded through a
divisor bound on short intervals.

## Main result

* `GEHPrimeGaps.gehCutoff_of_GEHAt`: `GEHAt ϑ` implies `GEHCutoff ϑ`.
-/

@[expose] public section

open Filter Finset Topology

namespace GEHPrimeGaps

namespace CutoffProof

/-! ### 1. Divisor sums over short intervals -/

/-- Divisors come in pairs, one of which is at most the square root. -/
lemma card_divisors_le_two_mul {n b : ℕ} (hn : n ≤ b) :
    n.divisors.card ≤ 2 * ((Icc 1 (Nat.sqrt b)).filter (fun d => d ∣ n)).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  set S := (Icc 1 (Nat.sqrt b)).filter (fun d => d ∣ n) with hS
  have hsub : n.divisors ⊆ S ∪ S.image (fun d => n / d) := by
    intro d hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hsq : Nat.sqrt n ≤ Nat.sqrt b := Nat.sqrt_le_sqrt hn
    rcases le_or_gt d (Nat.sqrt n) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, h.trans hsq⟩, hdvd⟩)
    · have hm : n / d ≤ Nat.sqrt n := by
        by_contra hc
        have h1 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ d * (n / d) :=
          Nat.mul_le_mul h (not_le.mp hc)
        have h2 := Nat.lt_succ_sqrt n
        rw [hmul] at h1
        simp only [Nat.succ_eq_add_one] at h2
        omega
      have hm0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hdvd) hd0
      refine mem_union_right _ (mem_image.mpr ⟨n / d, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hm0, hm.trans hsq⟩, Nat.div_dvd_of_dvd hdvd⟩, ?_⟩)
      exact Nat.div_div_self hdvd hn0.ne'
  calc n.divisors.card ≤ (S ∪ S.image (fun d => n / d)).card := card_le_card hsub
    _ ≤ S.card + (S.image (fun d => n / d)).card := card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left card_image_le _
    _ = 2 * S.card := by ring

/-- The number of multiples of `d` in `(a, b]` is at most `(b - a) / d + 1`. -/
lemma card_Ioc_filter_dvd_le {a b : ℕ} (hab : a ≤ b) {d : ℕ} (hd : 1 ≤ d) :
    (((Ioc a b).filter (fun n => d ∣ n)).card : ℝ) ≤ ((b : ℝ) - a) / d + 1 := by
  have hsplit : ((Ioc 0 a).filter (fun n => d ∣ n)).card +
      ((Ioc a b).filter (fun n => d ∣ n)).card = ((Ioc 0 b).filter (fun n => d ∣ n)).card := by
    rw [← card_union_of_disjoint, ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab]
    refine disjoint_filter_filter (disjoint_left.mpr fun n h1 h2 => ?_)
    have h3 := (mem_Ioc.mp h1).2
    have h4 := (mem_Ioc.mp h2).1
    omega
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hsplit
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((b / d : ℕ) : ℝ) ≤ (b : ℝ) / d := Nat.cast_div_le
  have h2 : (a : ℝ) / d ≤ ((a / d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hdR]
    have h3 : a ≤ (a / d + 1) * d := by
      rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add hd).le
    exact_mod_cast h3
  have h4 : ((b / d : ℕ) : ℝ) =
      ((a / d : ℕ) : ℝ) + (((Ioc a b).filter (fun n => d ∣ n)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [sub_div]
  linarith

/-- The divisor function summed over a short interval. -/
lemma sum_card_divisors_Ioc_le {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) :
    ∑ n ∈ Ioc a b, (n.divisors.card : ℝ) ≤
      2 * ((b : ℝ) - a) * (1 + Real.log b) + 2 * Real.sqrt b := by
  set s := Nat.sqrt b with hs
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by simpa using hb)
  have hba : (0 : ℝ) ≤ (b : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
  have h1 : ∑ n ∈ Ioc a b, (n.divisors.card : ℝ) ≤
      ∑ n ∈ Ioc a b, 2 * (((Icc 1 s).filter (fun d => d ∣ n)).card : ℝ) := by
    refine sum_le_sum fun n hn => ?_
    exact_mod_cast card_divisors_le_two_mul (mem_Ioc.mp hn).2
  have h2 : ∑ n ∈ Ioc a b, (((Icc 1 s).filter (fun d => d ∣ n)).card : ℝ) =
      ∑ d ∈ Icc 1 s, (((Ioc a b).filter (fun n => d ∣ n)).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    exact sum_comm
  have h3 : ∑ d ∈ Icc 1 s, (((Ioc a b).filter (fun n => d ∣ n)).card : ℝ) ≤
      ((b : ℝ) - a) * (1 + Real.log b) + Real.sqrt b := by
    calc ∑ d ∈ Icc 1 s, (((Ioc a b).filter (fun n => d ∣ n)).card : ℝ)
        ≤ ∑ d ∈ Icc 1 s, (((b : ℝ) - a) * (1 / (d : ℝ)) + 1) := by
          refine sum_le_sum fun d hd => ?_
          rw [mul_one_div]
          exact card_Ioc_filter_dvd_le hab (mem_Icc.mp hd).1
      _ = ((b : ℝ) - a) * (∑ d ∈ Icc 1 s, 1 / (d : ℝ)) + s := by
          rw [sum_add_distrib, ← mul_sum]
          simp
      _ ≤ ((b : ℝ) - a) * (1 + Real.log b) + Real.sqrt b := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hba) Real.nat_sqrt_le_real_sqrt
          refine (harmonic_sum_le hs1).trans ?_
          have : Real.log s ≤ Real.log b :=
            Real.log_le_log (by exact_mod_cast hs1) (by exact_mod_cast Nat.sqrt_le_self b)
          linarith
  rw [← mul_sum, h2] at h1
  linarith

/-- `∑_{q ≤ Q} 1 / φ(q) ≪ (log Q)^2`. -/
lemma sum_inv_totient_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log Q) ^ 2 := by
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  calc ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Icc 1 Q, 2 * (1 + Real.log Q) * (1 / (q : ℝ)) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
        have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
        have h1 := nat_div_totient_le hq1
        have h2 : Real.log q ≤ Real.log Q := Real.log_le_log hqR (by exact_mod_cast hqQ)
        have h3 : (1 : ℝ) / q.totient = ((q : ℝ) / q.totient) * (1 / q) := by field_simp
        rw [h3]
        exact mul_le_mul_of_nonneg_right (h1.trans (by linarith)) (by positivity)
    _ = 2 * (1 + Real.log Q) * ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) := by rw [mul_sum]
    _ ≤ 2 * (1 + Real.log Q) * (1 + Real.log Q) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le hQ) (by positivity)
    _ = 2 * (1 + Real.log Q) ^ 2 := by ring

/-! ### 2. Sums of discrepancies -/

/-- `sup_{(a, q) = 1} |Δ(f; a (q))|`. -/
noncomputable def unitSup (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |discrepancy f q a.val.val|

/-- `∑_{q ≤ x^ϑ} sup_{(a, q) = 1} |Δ(f; a (q))|`. -/
noncomputable def discSum (ϑ x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ ϑ⌋₊, unitSup f q

lemma abs_discrepancy_le_unitSup (f : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) (a : (ZMod q)ˣ) :
    |discrepancy f q a.val.val| ≤ unitSup f q := by
  have : NeZero q := ⟨by omega⟩
  exact le_ciSup (f := fun a : (ZMod q)ˣ => |discrepancy f q a.val.val|)
    (Finite.bddAbove_range _) a

/-- The discrepancy of a sequence with a majorant is controlled by that of the majorant and by
the total mass of the majorant. -/
lemma abs_discrepancy_le_of_abs_le {E U : ℕ → ℝ} {S : Finset ℕ} (hEU : ∀ n, |E n| ≤ U n)
    (hU : ∀ n, U n ≠ 0 → n ∈ S) (q a : ℕ) :
    |discrepancy E q a| ≤ |discrepancy U q a| + 2 / (q.totient : ℝ) * ∑ n ∈ S, U n := by
  have hE : ∀ n, E n ≠ 0 → n ∈ S := fun n hn => by
    refine hU n fun h0 => hn ?_
    have := hEU n
    rw [h0] at this
    exact abs_nonpos_iff.mp this
  have hU0 : ∀ n, 0 ≤ U n := fun n => (abs_nonneg _).trans (hEU n)
  rw [discrepancy_eq_finset_sum hE, discrepancy_eq_finset_sum hU]
  have h2c : 2 / (q.totient : ℝ) = 2 * (1 / (q.totient : ℝ)) := by ring
  rw [h2c]
  have hc0 : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
  generalize 1 / (q.totient : ℝ) = c at hc0 ⊢
  have h1 : |∑ n ∈ S, if n % q = a % q then E n else 0| ≤
      ∑ n ∈ S, if n % q = a % q then U n else 0 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    split_ifs
    · exact hEU n
    · simp
  have h2 : |∑ n ∈ S, if Nat.Coprime n q then E n else 0| ≤ ∑ n ∈ S, U n := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    split_ifs
    · exact hEU n
    · simpa using hU0 n
  have h3 : ∑ n ∈ S, (if Nat.Coprime n q then U n else 0) ≤ ∑ n ∈ S, U n := by
    refine sum_le_sum fun n _ => ?_
    split_ifs
    · exact le_rfl
    · exact hU0 n
  generalize ∑ n ∈ S, (if n % q = a % q then E n else 0) = P₁ at h1 ⊢
  generalize ∑ n ∈ S, (if Nat.Coprime n q then E n else 0) = P₂ at h2 ⊢
  generalize ∑ n ∈ S, (if n % q = a % q then U n else 0) = Q₁ at h1 ⊢
  generalize ∑ n ∈ S, (if Nat.Coprime n q then U n else 0) = Q₂ at h3 ⊢
  generalize ∑ n ∈ S, U n = T at h2 h3 ⊢
  have h4 : |P₁ - c * P₂| ≤ |P₁| + c * |P₂| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hc0]
  have h5 := mul_le_mul_of_nonneg_left h2 hc0
  have h6 := mul_le_mul_of_nonneg_left h3 hc0
  have h7 := le_abs_self (Q₁ - c * Q₂)
  linarith

/-! ### 3. `GEH` uniformly over a finite family that grows with `x` -/

/-- `GEHAt` applies to one family of sequences. Choosing at each `x` the worst member of a finite
set of candidates gives the bound uniformly over the set. -/
lemma geh_uniform {ϑ : ℝ} (hGEH : GEHAt ϑ) {εG : ℝ} (hε0 : 0 < εG) (hε1 : εG ≤ 1 / 2)
    {A : ℝ} (hA : 1 ≤ A) {ι : Type*} (I : ℝ → Finset ι)
    (N M : ℝ → ι → ℝ) (a b : ℝ → ι → ℕ → ℝ)
    (hrange : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ x in atTop, ∀ i ∈ I x,
        x ^ εG ≤ N x i ∧ N x i ≤ x ^ (1 - εG) ∧
        x ^ εG ≤ M x i ∧ M x i ≤ x ^ (1 - εG) ∧
        c₁ * x ≤ N x i * M x i ∧ N x i * M x i ≤ c₂ * x)
    (hsupp : ∀ᶠ x in atTop, ∀ i ∈ I x,
      (∀ n : ℕ, a x i n ≠ 0 → N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N x i) ∧
      (∀ m : ℕ, b x i m ≠ 0 → M x i ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M x i))
    (hsize : ∃ (Cα Cβ : ℝ) (Lα Lβ : ℕ), 0 ≤ Cα ∧ 0 ≤ Cβ ∧ ∀ᶠ x in atTop, ∀ i ∈ I x,
        (∀ n : ℕ, |a x i n| ≤ Cα * (Real.log x) ^ Lα) ∧
        (∀ m : ℕ, |b x i m| ≤ Cβ * (Real.log x) ^ Lβ))
    (hsw : ∀ A' : ℝ, 1 ≤ A' → ∃ (Csw : ℝ) (Ksw : ℕ), 0 ≤ Csw ∧
      ∀ᶠ x in atTop, ∀ i ∈ I x, ∀ q ≥ 1, ∀ r ≥ 1, ∀ c : ℕ, Nat.Coprime c q →
        |discrepancy (fun m ↦ if Nat.Coprime m r then b x i m else 0) q c| ≤
          Csw * (((q * r).divisors.card : ℝ) ^ Ksw) * M x i * (Real.log x) ^ (-A')) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ i ∈ I x,
      discSum ϑ x (dirichletConv (a x i) (b x i)) ≤ C * x * (Real.log x) ^ (-A) := by
  classical
  have hsel : ∀ x : ℝ, ∃ s : Option ι, ∀ i ∈ I x, ∃ j ∈ I x, s = some j ∧
      discSum ϑ x (dirichletConv (a x i) (b x i)) ≤
        discSum ϑ x (dirichletConv (a x j) (b x j)) := by
    intro x
    by_cases h : (I x).Nonempty
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (I x)
        (fun i => discSum ϑ x (dirichletConv (a x i) (b x i))) h
      exact ⟨some j, fun i hi => ⟨j, hj, rfl, hmax i hi⟩⟩
    · exact ⟨none, fun i hi => absurd ⟨i, hi⟩ h⟩
  choose s hs using hsel
  -- the selected family, with a harmless default when there is no candidate
  have hsmem : ∀ x : ℝ, ∀ j, s x = some j → (I x).Nonempty → j ∈ I x := by
    intro x j hj ⟨i, hi⟩
    obtain ⟨j', hj', hsj', -⟩ := hs x i hi
    rw [hj] at hsj'
    cases hsj'
    exact hj'
  set t : ℝ → Option ι := fun x => if (I x).Nonempty then s x else none with ht
  have htmem : ∀ x : ℝ, ∀ j, t x = some j → j ∈ I x := by
    intro x j hj
    simp only [ht] at hj
    split_ifs at hj with hne
    exact hsmem x j hj hne
  set N' : ℝ → ℝ := fun x => (t x).elim (x ^ (1 / 2 : ℝ)) (N x) with hN'
  set M' : ℝ → ℝ := fun x => (t x).elim (x ^ (1 / 2 : ℝ)) (M x) with hM'
  set a' : ℝ → ℕ → ℝ := fun x => (t x).elim (fun _ => 0) (a x) with ha'
  set b' : ℝ → ℕ → ℝ := fun x => (t x).elim (fun _ => 0) (b x) with hb'
  obtain ⟨c₁, c₂, hc₁, hc₂, hrange⟩ := hrange
  have H1 : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ x in atTop,
      x ^ εG ≤ N' x ∧ N' x ≤ x ^ (1 - εG) ∧ x ^ εG ≤ M' x ∧ M' x ≤ x ^ (1 - εG) ∧
        c₁ * x ≤ N' x * M' x ∧ N' x * M' x ≤ c₂ * x := by
    refine ⟨min c₁ 1, max c₂ 1, lt_min hc₁ one_pos, lt_max_of_lt_left hc₂, ?_⟩
    filter_upwards [hrange, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx0 : (0 : ℝ) < x := by linarith
    have hmin : min c₁ 1 * x ≤ c₁ * x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le
    have hmax : c₂ * x ≤ max c₂ 1 * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
    rcases hcase : t x with _ | j
    · simp only [hN', hM', hcase, Option.elim_none]
      have h1 : x ^ εG ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hε1
      have h2 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 - εG) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have h3 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add hx0]
        norm_num
      refine ⟨h1, h2, h1, h2, ?_, ?_⟩
      · rw [h3]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le).trans (one_mul x).le
      · rw [h3]
        exact (one_mul x).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le)
    · simp only [hN', hM', hcase, Option.elim_some]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx j (htmem x j hcase)
      exact ⟨h1, h2, h3, h4, hmin.trans h5, h6.trans hmax⟩
  have H2 : ∀ᶠ x in atTop,
      (∀ n : ℕ, a' x n ≠ 0 → N' x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N' x) ∧
      (∀ m : ℕ, b' x m ≠ 0 → M' x ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M' x) := by
    filter_upwards [hsupp] with x hx
    rcases hcase : t x with _ | j
    · simp [ha', hb', hcase]
    · simp only [ha', hb', hN', hM', hcase, Option.elim_some]
      exact hx j (htmem x j hcase)
  have H3 : ∃ (Cα Cβ : ℝ) (Kα Lα Kβ Lβ : ℕ), 0 ≤ Cα ∧ 0 ≤ Cβ ∧ ∀ᶠ x in atTop,
      (∀ n : ℕ, |a' x n| ≤ Cα * ((n.divisors.card : ℝ) ^ Kα) * (Real.log x) ^ Lα) ∧
      (∀ m : ℕ, |b' x m| ≤ Cβ * ((m.divisors.card : ℝ) ^ Kβ) * (Real.log x) ^ Lβ) := by
    obtain ⟨Cα, Cβ, Lα, Lβ, hCα, hCβ, hsize⟩ := hsize
    refine ⟨Cα, Cβ, 0, Lα, 0, Lβ, hCα, hCβ, ?_⟩
    filter_upwards [hsize, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    simp only [pow_zero, mul_one]
    rcases hcase : t x with _ | j
    · simp only [ha', hb', hcase, Option.elim_none, abs_zero]
      exact ⟨fun _ => mul_nonneg hCα (pow_nonneg hlog _),
        fun _ => mul_nonneg hCβ (pow_nonneg hlog _)⟩
    · simp only [ha', hb', hcase, Option.elim_some]
      exact hx j (htmem x j hcase)
  have H4 : ∀ A' : ℝ, 1 ≤ A' → ∃ (Csw : ℝ) (Ksw : ℕ), 0 ≤ Csw ∧
      ∀ᶠ x in atTop, ∀ q ≥ 1, ∀ r ≥ 1, ∀ c : ℕ, Nat.Coprime c q →
        |discrepancy (fun m ↦ if Nat.Coprime m r then b' x m else 0) q c| ≤
          Csw * (((q * r).divisors.card : ℝ) ^ Ksw) * M' x * (Real.log x) ^ (-A') := by
    intro A' hA'
    obtain ⟨Csw, Ksw, hCsw, hev⟩ := hsw A' hA'
    refine ⟨Csw, Ksw, hCsw, ?_⟩
    filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with x hx hx1 q hq r hr c hc
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    rcases hcase : t x with _ | j
    · simp only [hb', hM', hcase, Option.elim_none, ite_self, discrepancy_const_zero, abs_zero]
      have : (0 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      have : (0 : ℝ) ≤ (Real.log x) ^ (-A') := Real.rpow_nonneg hlog _
      positivity
    · simp only [hb', hM', hcase, Option.elim_some]
      exact hx j (htmem x j hcase) q hq r hr c hc
  obtain ⟨C, hC, hev⟩ := hGEH εG hε0 A hA N' M' a' b' H1 H2 H3 H4
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with x hx i hi
  obtain ⟨j, -, hsj, hle⟩ := hs x i hi
  have htx : t x = some j := by
    simp only [ht, if_pos (show (I x).Nonempty from ⟨i, hi⟩), hsj]
  refine hle.trans ?_
  have e1 : a' x = a x j := by simp only [ha', htx, Option.elim_some]
  have e2 : b' x = b x j := by simp only [hb', htx, Option.elim_some]
  rw [e1, e2] at hx
  exact hx

/-! ### 4. Blocks -/

/-- The block ratio is `1 + lam k x`, with `lam k x = (log x)^(-k)`. -/
noncomputable def lam (k : ℕ) (x : ℝ) : ℝ := ((Real.log x) ^ k)⁻¹

/-- The left end of the `j`-th block. -/
noncomputable def node (ε : ℝ) (k : ℕ) (x : ℝ) (j : ℕ) : ℝ := x ^ ε * (1 + lam k x) ^ j

/-- `f` restricted to the `j`-th block. -/
noncomputable def blockSeq (ε : ℝ) (k : ℕ) (x : ℝ) (j : ℕ) (f : ℕ → ℝ) (e : ℕ) : ℝ :=
  if node ε k x j ≤ (e : ℝ) ∧ (e : ℝ) < node ε k x (j + 1) then f e else 0

/-- `f` restricted to the integers of `[u, v]`. -/
def cutSeq (u v : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ := if u ≤ m ∧ m ≤ v then f m else 0

/-- `f` restricted to the window `[n₁, n₂]`. -/
def win (n₁ n₂ : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ := if n₁ ≤ n ∧ n ≤ n₂ then f n else 0

/-- The last block index needed. -/
noncomputable def numBlocks (k : ℕ) (x : ℝ) : ℕ := ⌊Real.log x / Real.log (1 + lam k x)⌋₊

/-- The blocks which meet the range `[x^ε, x^(1-ε)]`. -/
noncomputable def blocks (ε : ℝ) (k : ℕ) (x : ℝ) : Finset ℕ :=
  (range (numBlocks k x + 1)).filter (fun j => node ε k x j ≤ x ^ (1 - ε))

lemma lam_pos {k : ℕ} {x : ℝ} (hlog : 1 ≤ Real.log x) : 0 < lam k x :=
  inv_pos.mpr (pow_pos (by linarith) _)

lemma lam_le_one {k : ℕ} {x : ℝ} (hlog : 1 ≤ Real.log x) : lam k x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ hlog)

lemma node_succ (ε : ℝ) (k : ℕ) (x : ℝ) (j : ℕ) :
    node ε k x (j + 1) = node ε k x j * (1 + lam k x) := by
  unfold node
  rw [pow_succ, mul_assoc]

lemma rpow_le_node {ε x : ℝ} {k : ℕ} (hx : 0 ≤ x) (hlog : 1 ≤ Real.log x) (j : ℕ) :
    x ^ ε ≤ node ε k x j := by
  unfold node
  have h1 : 1 ≤ (1 + lam k x) ^ j := one_le_pow₀ (by linarith [lam_pos (k := k) hlog])
  exact le_mul_of_one_le_right (Real.rpow_nonneg hx _) h1

lemma node_pos {ε x : ℝ} {k : ℕ} (hx : 0 < x) (hlog : 1 ≤ Real.log x) (j : ℕ) :
    0 < node ε k x j :=
  (Real.rpow_pos_of_pos hx ε).trans_le (rpow_le_node hx.le hlog j)

lemma blockSeq_ne {ε x : ℝ} {k j e : ℕ} {f : ℕ → ℝ} (h : blockSeq ε k x j f e ≠ 0) :
    (node ε k x j ≤ (e : ℝ) ∧ (e : ℝ) < node ε k x (j + 1)) ∧ f e ≠ 0 := by
  unfold blockSeq at h
  split_ifs at h with hc
  · exact ⟨hc, h⟩
  · exact absurd rfl h

lemma cutSeq_ne {u v m : ℕ} {f : ℕ → ℝ} (h : cutSeq u v f m ≠ 0) :
    (u ≤ m ∧ m ≤ v) ∧ f m ≠ 0 := by
  unfold cutSeq at h
  split_ifs at h with hc
  · exact ⟨hc, h⟩
  · exact absurd rfl h

lemma blockSeq_abs (ε : ℝ) (k : ℕ) (x : ℝ) (j : ℕ) (f : ℕ → ℝ) :
    blockSeq ε k x j (fun n => |f n|) = fun e => |blockSeq ε k x j f e| := by
  funext e
  unfold blockSeq
  split_ifs <;> simp

lemma abs_blockSeq_le (ε : ℝ) (k : ℕ) (x : ℝ) (j : ℕ) (f : ℕ → ℝ) (e : ℕ) :
    |blockSeq ε k x j f e| ≤ |f e| := by
  unfold blockSeq
  split_ifs <;> simp

lemma abs_cutSeq_le (u v : ℕ) (f : ℕ → ℝ) (m : ℕ) : |cutSeq u v f m| ≤ |f m| := by
  unfold cutSeq
  split_ifs <;> simp

/-- A block which meets the range has index at most `numBlocks`. -/
lemma le_numBlocks {ε x : ℝ} {k j : ℕ} (hε : 0 < ε) (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    (hj : node ε k x j ≤ x ^ (1 - ε)) : j ≤ numBlocks k x := by
  have hx0 : 0 < x := by linarith
  have hl := lam_pos (k := k) hlog
  have hl1 : 0 < Real.log (1 + lam k x) := Real.log_pos (by linarith)
  have h1 : x ^ (1 - ε) ≤ x ^ ε * x := by
    conv_rhs => arg 2; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : (1 + lam k x) ^ j ≤ x :=
    le_of_mul_le_mul_left (hj.trans h1) (Real.rpow_pos_of_pos hx0 ε)
  have h3 := Real.log_le_log (pow_pos (by linarith) _) h2
  rw [Real.log_pow] at h3
  exact Nat.le_floor ((le_div_iff₀ hl1).mpr h3)

lemma rpow_lt_node_numBlocks {ε x : ℝ} {k : ℕ} (hε : 0 < ε) (hx : 1 ≤ x)
    (hlog : 1 ≤ Real.log x) : x ^ (1 - ε) < node ε k x (numBlocks k x + 1) := by
  have hx0 : 0 < x := by linarith
  have hl := lam_pos (k := k) hlog
  have hl1 : 0 < Real.log (1 + lam k x) := Real.log_pos (by linarith)
  have h1 : x ^ (1 - ε) ≤ x ^ ε * x := by
    conv_rhs => arg 2; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : Real.log x / Real.log (1 + lam k x) < ((numBlocks k x + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hl1, ← Real.log_pow] at h2
  have h3 : x < (1 + lam k x) ^ (numBlocks k x + 1) :=
    (Real.log_lt_log_iff hx0 (pow_pos (by linarith) _)).mp h2
  exact h1.trans_lt (mul_lt_mul_of_pos_left h3 (Real.rpow_pos_of_pos hx0 ε))

lemma card_blocks_le {ε x : ℝ} {k : ℕ} (hlog : 1 ≤ Real.log x) :
    ((blocks ε k x).card : ℝ) ≤ 3 * (Real.log x) ^ (k + 1) := by
  have hl := lam_pos (k := k) hlog
  have hl2 := lam_le_one (k := k) hlog
  have hl1 : 0 < Real.log (1 + lam k x) := Real.log_pos (by linarith)
  have h1 : lam k x / 2 ≤ Real.log (1 + lam k x) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
    have h2 : (1 : ℝ) - (1 + lam k x)⁻¹ = lam k x / (1 + lam k x) := by
      have : (1 : ℝ) + lam k x ≠ 0 := by linarith
      field_simp
      ring
    rw [h2]
    exact div_le_div_of_nonneg_left hl.le (by linarith) (by linarith)
  have h3 : (numBlocks k x : ℝ) ≤ 2 * (Real.log x) ^ (k + 1) := by
    refine (Nat.floor_le (div_nonneg (by linarith) hl1.le)).trans ?_
    rw [div_le_iff₀ hl1]
    have h4 : (Real.log x) ^ k * lam k x = 1 := by
      unfold lam
      exact mul_inv_cancel₀ (pow_ne_zero _ (by linarith))
    have h5 : Real.log x = 2 * (Real.log x) ^ (k + 1) * (lam k x / 2) := by
      calc Real.log x = Real.log x * ((Real.log x) ^ k * lam k x) := by rw [h4, mul_one]
        _ = 2 * (Real.log x) ^ (k + 1) * (lam k x / 2) := by ring
    calc Real.log x = 2 * (Real.log x) ^ (k + 1) * (lam k x / 2) := h5
      _ ≤ 2 * (Real.log x) ^ (k + 1) * Real.log (1 + lam k x) := by
          refine mul_le_mul_of_nonneg_left h1 ?_
          have : 0 ≤ Real.log x := by linarith
          positivity
  have h6 : (blocks ε k x).card ≤ numBlocks k x + 1 :=
    (card_filter_le _ _).trans (card_range _).le
  have h7 : (1 : ℝ) ≤ (Real.log x) ^ (k + 1) := one_le_pow₀ hlog
  have h8 : ((blocks ε k x).card : ℝ) ≤ (numBlocks k x : ℝ) + 1 := by exact_mod_cast h6
  linarith

/-- Telescoping of the indicators of consecutive half-open intervals. -/
lemma sum_range_ite_Ico (g : ℕ → ℝ) (hg : Monotone g) (t : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (if g j ≤ t ∧ t < g (j + 1) then (1 : ℝ) else 0) =
      if g 0 ≤ t ∧ t < g n then 1 else 0 := by
  induction n with
  | zero =>
    have h : ¬ (g 0 ≤ t ∧ t < g 0) := fun h => absurd (h.1.trans_lt h.2) (lt_irrefl _)
    rw [sum_range_zero, if_neg h]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 : g n ≤ g (n + 1) := hg (Nat.le_succ n)
    have h2 : g 0 ≤ g n := hg (Nat.zero_le n)
    by_cases h : t < g n
    · have h3 : ¬ g n ≤ t := not_le.mpr h
      have h4 : t < g (n + 1) := h.trans_le h1
      simp [h, h3, h4]
    · have h3 : g n ≤ t := not_lt.mp h
      have h4 : g 0 ≤ t := h2.trans h3
      simp [h, h3, h4]

/-- The blocks partition the support of `f`. -/
lemma sum_blockSeq {ε x : ℝ} {k : ℕ} (hε : 0 < ε) (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    {f : ℕ → ℝ} (hf : ∀ n, f n ≠ 0 → x ^ ε ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ^ (1 - ε)) (e : ℕ) :
    ∑ j ∈ blocks ε k x, blockSeq ε k x j f e = f e := by
  unfold blocks
  rw [sum_filter_of_ne]
  swap
  · intro j _ hj
    obtain ⟨⟨h1, _⟩, h2⟩ := blockSeq_ne hj
    exact h1.trans (hf e h2).2
  by_cases hfe : f e = 0
  · rw [hfe]
    exact sum_eq_zero fun j _ => by simp [blockSeq, hfe]
  have hmono : Monotone (node ε k x) := by
    refine monotone_nat_of_le_succ fun j => ?_
    rw [node_succ]
    exact le_mul_of_one_le_right (node_pos (by linarith) hlog j).le
      (by linarith [lam_pos (k := k) hlog])
  have h1 : ∀ j, blockSeq ε k x j f e =
      f e * (if node ε k x j ≤ (e : ℝ) ∧ (e : ℝ) < node ε k x (j + 1) then (1 : ℝ) else 0) := by
    intro j
    unfold blockSeq
    split_ifs <;> simp
  simp only [h1]
  rw [← mul_sum, sum_range_ite_Ico _ hmono, if_pos, mul_one]
  refine ⟨?_, (hf e hfe).2.trans_lt (rpow_lt_node_numBlocks hε hx hlog)⟩
  have h0 : node ε k x 0 = x ^ ε := by simp [node]
  rw [h0]
  exact (hf e hfe).1

/-! ### 5. The uniform bound on the pieces -/

/-- `GEHAt` for all the pieces at once: `γ` on a block, convolved with `β` on an integer interval
contained in a dyadic one. -/
lemma block_uniform {ϑ ε : ℝ} (hGEH : GEHAt ϑ) (hε : 0 < ε) (k : ℕ)
    {A₁ : ℝ} (hA₁ : 1 ≤ A₁) (γ β : ℝ → ℕ → ℝ)
    (hγ : ∃ C : ℝ, ∃ L : ℕ, 0 ≤ C ∧ ∀ᶠ x in atTop, ∀ n, |γ x n| ≤ C * (Real.log x) ^ L)
    (hβ : ∃ C : ℝ, ∃ L : ℕ, 0 ≤ C ∧ ∀ᶠ x in atTop, ∀ n, |β x n| ≤ C * (Real.log x) ^ L)
    (hsw : ∀ A' : ℝ, 1 ≤ A' → ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ᶠ x in atTop, ∀ M₁ M₂ : ℝ, x ^ (ε / 2) ≤ M₁ → M₁ ≤ M₂ →
        ∀ q ≥ 1, ∀ r ≥ 1, ∀ a : ℕ, Nat.Coprime a q →
          |discrepancy (fun m => if M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ M₂ ∧ Nat.Coprime m r then β x m
              else 0) q a| ≤
            C * (((q * r).divisors.card : ℝ) ^ K) * M₂ * (Real.log x) ^ (-A')) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ j u v : ℕ,
      node ε k x j ≤ x ^ (1 - ε) → v ≤ 2 * u →
      x / 4 ≤ node ε k x j * u → node ε k x j * u ≤ 10 * x →
      discSum ϑ x (dirichletConv (blockSeq ε k x j (γ x)) (cutSeq u v (β x))) ≤
        C * x * (Real.log x) ^ (-A₁) := by
  classical
  set εG : ℝ := min (ε / 2) (1 / 4) with hεG
  have hεG0 : 0 < εG := lt_min (by linarith) (by norm_num)
  have hεG1 : εG ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hεG2 : εG ≤ ε / 2 := min_le_left _ _
  set I : ℝ → Finset (ℕ × ℕ × ℕ) := fun x =>
    (range (numBlocks k x + 1) ×ˢ (range (⌊40 * x⌋₊ + 1) ×ˢ range (⌊40 * x⌋₊ + 1))).filter
      (fun p => node ε k x p.1 ≤ x ^ (1 - ε) ∧ p.2.2 ≤ 2 * p.2.1 ∧
        x / 4 ≤ node ε k x p.1 * p.2.1 ∧ node ε k x p.1 * p.2.1 ≤ 10 * x) with hI
  -- facts valid for large `x`
  have hbig : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 2 ≤ Real.log x ∧ 10 ≤ x ^ (ε / 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2,
      (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop 10] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the elementary consequences of membership in `I x`
  have hfacts : ∀ x : ℝ, 1 ≤ x → 2 ≤ Real.log x → 10 ≤ x ^ (ε / 2) →
      ∀ p ∈ I x, x ^ ε ≤ node ε k x p.1 ∧ node ε k x p.1 ≤ x ^ (1 - ε) ∧
        x ^ εG * 4 ≤ x ^ ε ∧ x ^ ε ≤ 4 * (p.2.1 : ℝ) ∧ x ^ ε * (p.2.1 : ℝ) ≤ 10 * x ∧
        x ^ (ε / 2) ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ x ^ (1 - εG) := by
    intro x hx1 hlog h10 p hp
    have hx0 : (0 : ℝ) < x := by linarith
    obtain ⟨-, h1, -, h3, h4⟩ := mem_filter.mp hp
    have hN : x ^ ε ≤ node ε k x p.1 := rpow_le_node hx0.le (by linarith) _
    have hu0 : (0 : ℝ) ≤ (p.2.1 : ℝ) := Nat.cast_nonneg _
    have hsplit : x ^ ε = x ^ εG * x ^ (ε - εG) := by
      rw [← Real.rpow_add hx0]
      ring_nf
    have hsplit2 : x ^ ε = x ^ (ε / 2) * x ^ (ε / 2) := by
      rw [← Real.rpow_add hx0]
      ring_nf
    have h10' : 10 ≤ x ^ (ε - εG) :=
      h10.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hG0 : 0 ≤ x ^ εG := Real.rpow_nonneg hx0.le _
    have hxε : x = x ^ ε * x ^ (1 - ε) := by
      rw [← Real.rpow_add hx0]
      simp
    have hge : x ^ ε ≤ 4 * (p.2.1 : ℝ) := by
      have h5 : x / 4 ≤ x ^ (1 - ε) * p.2.1 := h3.trans (mul_le_mul_of_nonneg_right h1 hu0)
      have h6 : x ^ (1 - ε) * x ^ ε ≤ x ^ (1 - ε) * (4 * (p.2.1 : ℝ)) := by
        rw [mul_comm (x ^ (1 - ε)) (x ^ ε), ← hxε]
        linarith
      exact le_of_mul_le_mul_left h6 (Real.rpow_pos_of_pos hx0 _)
    have hle : x ^ ε * (p.2.1 : ℝ) ≤ 10 * x :=
      (mul_le_mul_of_nonneg_right hN hu0).trans h4
    have h4G : x ^ εG * 4 ≤ x ^ ε := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (by linarith) hG0
    refine ⟨hN, h1, h4G, hge, hle, ?_, ?_⟩
    · have h7 : x ^ (ε / 2) * 4 ≤ x ^ ε := by
        rw [hsplit2]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0.le _)
      linarith
    · have h8 : x ^ (1 - εG) = x ^ (1 - ε) * x ^ (ε - εG) := by
        rw [← Real.rpow_add hx0]
        ring_nf
      have h9 : x ^ ε * (p.2.1 : ℝ) ≤ x ^ ε * x ^ (1 - εG) := by
        rw [h8]
        calc x ^ ε * (p.2.1 : ℝ) ≤ 10 * x := hle
          _ = x ^ ε * (x ^ (1 - ε) * 10) := by
              conv_lhs => rw [hxε]
              ring
          _ ≤ x ^ ε * (x ^ (1 - ε) * x ^ (ε - εG)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10' ?_) ?_
              · exact Real.rpow_nonneg hx0.le _
              · exact Real.rpow_nonneg hx0.le _
      exact le_of_mul_le_mul_left h9 (Real.rpow_pos_of_pos hx0 _)
  obtain ⟨C, hC, hev⟩ := geh_uniform hGEH hεG0 hεG1 hA₁ I
    (fun x p => node ε k x p.1) (fun _ p => (p.2.1 : ℝ))
    (fun x p => blockSeq ε k x p.1 (γ x)) (fun x p => cutSeq p.2.1 p.2.2 (β x))
    (by
      refine ⟨1 / 4, 10, by norm_num, by norm_num, ?_⟩
      filter_upwards [hbig] with x ⟨hx1, hlog, h10⟩ p hp
      have hx0 : (0 : ℝ) < x := by linarith
      obtain ⟨hN1, hN2, h4G, hge, -, -, hule⟩ := hfacts x hx1 hlog h10 p hp
      obtain ⟨-, -, -, h3, h4⟩ := mem_filter.mp hp
      refine ⟨?_, ?_, by linarith, hule, by linarith, h4⟩
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hN1
      · exact hN2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
    (by
      filter_upwards [hbig] with x ⟨hx1, hlog, _⟩ p hp
      obtain ⟨-, -, h2, -, -⟩ := mem_filter.mp hp
      have hx0 : (0 : ℝ) < x := by linarith
      have hlog1 : 1 ≤ Real.log x := by linarith
      refine ⟨fun n hn => ?_, fun m hm => ?_⟩
      · obtain ⟨⟨h5, h6⟩, -⟩ := blockSeq_ne hn
        refine ⟨h5, h6.le.trans ?_⟩
        rw [node_succ, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith [lam_le_one (k := k) hlog1])
          (node_pos hx0 hlog1 _).le
      · obtain ⟨⟨h5, h6⟩, -⟩ := cutSeq_ne hm
        exact ⟨by exact_mod_cast h5, by exact_mod_cast h6.trans h2⟩)
    (by
      obtain ⟨Cγ, Lγ, hCγ, hγ⟩ := hγ
      obtain ⟨Cβ, Lβ, hCβ, hβ⟩ := hβ
      refine ⟨Cγ, Cβ, Lγ, Lβ, hCγ, hCβ, ?_⟩
      filter_upwards [hγ, hβ] with x hx hx' p _
      exact ⟨fun n => (abs_blockSeq_le _ _ _ _ _ _).trans (hx n),
        fun m => (abs_cutSeq_le _ _ _ _).trans (hx' m)⟩)
    (by
      intro A' hA'
      obtain ⟨Csw, Ksw, hCsw, hev⟩ := hsw A' hA'
      refine ⟨2 * Csw, Ksw, by positivity, ?_⟩
      filter_upwards [hev, hbig] with x hx ⟨hx1, hlog, h10⟩ p hp q hq r hr c hc
      obtain ⟨-, -, -, -, -, huge, -⟩ := hfacts x hx1 hlog h10 p hp
      obtain ⟨-, -, h2, -, -⟩ := mem_filter.mp hp
      have hlog0 : 0 ≤ (Real.log x) ^ (-A') := Real.rpow_nonneg (by linarith) _
      have hu0 : (0 : ℝ) ≤ (p.2.1 : ℝ) := Nat.cast_nonneg _
      by_cases huv : p.2.1 ≤ p.2.2
      · have h1 := hx (p.2.1 : ℝ) (p.2.2 : ℝ) huge (by exact_mod_cast huv) q hq r hr c hc
        have e : (fun m => if Nat.Coprime m r then cutSeq p.2.1 p.2.2 (β x) m else 0) =
            fun m : ℕ => if (p.2.1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.2.2 : ℝ) ∧ Nat.Coprime m r then
              β x m else 0 := by
          funext m
          unfold cutSeq
          by_cases h5 : Nat.Coprime m r
          · rw [if_pos h5]
            refine if_congr ?_ rfl rfl
            rw [Nat.cast_le, Nat.cast_le]
            exact ⟨fun h => ⟨h.1, h.2, h5⟩, fun h => ⟨h.1, h.2.1⟩⟩
          · rw [if_neg h5, if_neg (fun h => h5 h.2.2)]
        rw [e]
        refine h1.trans ?_
        have h6 : (p.2.2 : ℝ) ≤ 2 * (p.2.1 : ℝ) := by exact_mod_cast h2
        have h7 : 0 ≤ Csw * (((q * r).divisors.card : ℝ) ^ Ksw) := by positivity
        calc Csw * (((q * r).divisors.card : ℝ) ^ Ksw) * (p.2.2 : ℝ) * (Real.log x) ^ (-A')
            ≤ Csw * (((q * r).divisors.card : ℝ) ^ Ksw) * (2 * (p.2.1 : ℝ)) *
                (Real.log x) ^ (-A') :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 h7) hlog0
          _ = 2 * Csw * (((q * r).divisors.card : ℝ) ^ Ksw) * (p.2.1 : ℝ) *
                (Real.log x) ^ (-A') := by ring
      · have e : (fun m => if Nat.Coprime m r then cutSeq p.2.1 p.2.2 (β x) m else 0) =
            fun _ => 0 := by
          funext m
          have h5 : ¬ (p.2.1 ≤ m ∧ m ≤ p.2.2) := fun h => huv (h.1.trans h.2)
          simp [cutSeq, h5]
        rw [e, discrepancy_const_zero, abs_zero]
        positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, hbig] with x hx ⟨hx1, hlog, _⟩ j u v h1 h2 h3 h4
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hu : u ≤ ⌊40 * x⌋₊ ∧ v ≤ ⌊40 * x⌋₊ := by
    have hN : 1 ≤ node ε k x j :=
      (Real.one_le_rpow hx1 hε.le).trans (rpow_le_node hx0.le hlog1 _)
    have hu10 : (u : ℝ) ≤ 10 * x := (le_mul_of_one_le_left (Nat.cast_nonneg u) hN).trans h4
    have hv20 : (v : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast h2
    exact ⟨Nat.le_floor (by linarith), Nat.le_floor (by linarith)⟩
  have hmem : (j, u, v) ∈ I x := by
    refine mem_filter.mpr ⟨?_, h1, h2, h3, h4⟩
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_numBlocks hε hx1 hlog1 h1)),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu.1),
        mem_range.mpr (Nat.lt_succ_of_le hu.2)⟩⟩
  exact hx (j, u, v) hmem

/-! ### 6. One block of a window -/

/-- On one block of `a`, the window condition on `e * m` differs from a condition on `m` alone only
for `m` in two short ranges. -/
lemma abs_window_sub_main_le {N N' : ℝ} {n₁ n₂ u v w V : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ e, a e ≠ 0 → N ≤ (e : ℝ) ∧ (e : ℝ) < N') (hb : ∀ m, 0 ≤ b m)
    (hu : ∀ m : ℕ, u ≤ m ↔ (n₁ : ℝ) ≤ N * m) (hv : ∀ m : ℕ, m ≤ v ↔ N' * m ≤ n₂)
    (hw : ∀ m : ℕ, w ≤ m ↔ (n₁ : ℝ) ≤ N' * m) (hV : ∀ m : ℕ, m ≤ V ↔ N * m ≤ n₂) (n : ℕ) :
    |win n₁ n₂ (dirichletConv a b) n - dirichletConv a (cutSeq u (min v (2 * u)) b) n
        - dirichletConv a (cutSeq (2 * u + 1) v b) n| ≤
      dirichletConv (fun e => |a e|) (cutSeq w (u - 1) b) n +
        dirichletConv (fun e => |a e|) (cutSeq (v + 1) V b) n := by
  have hwin : win n₁ n₂ (dirichletConv a b) n =
      ∑ e ∈ n.divisors, if n₁ ≤ n ∧ n ≤ n₂ then a e * b (n / e) else 0 := by
    unfold win dirichletConv
    split_ifs <;> simp
  rw [hwin]
  unfold dirichletConv
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  by_cases hae : a e = 0
  · simp [hae]
  obtain ⟨h1, h2⟩ := ha e hae
  have hn : (n : ℝ) = (e : ℝ) * ((n / e : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)).symm
  generalize n / e = m at hn ⊢
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have key : |(if n₁ ≤ n ∧ n ≤ n₂ then (1 : ℝ) else 0)
        - (if u ≤ m ∧ m ≤ min v (2 * u) then 1 else 0)
        - (if 2 * u + 1 ≤ m ∧ m ≤ v then 1 else 0)| ≤
      (if w ≤ m ∧ m ≤ u - 1 then (1 : ℝ) else 0) + (if v + 1 ≤ m ∧ m ≤ V then 1 else 0) := by
    have hmain : (if u ≤ m ∧ m ≤ min v (2 * u) then (1 : ℝ) else 0)
        + (if 2 * u + 1 ≤ m ∧ m ≤ v then 1 else 0) = if u ≤ m ∧ m ≤ v then 1 else 0 := by
      split_ifs <;> first | (exfalso; omega) | norm_num
    rw [sub_sub, hmain]
    have hsub : u ≤ m ∧ m ≤ v → n₁ ≤ n ∧ n ≤ n₂ := by
      rintro ⟨h3, h4⟩
      rw [hu] at h3
      rw [hv] at h4
      constructor
      · have : (n₁ : ℝ) ≤ n := by
          rw [hn]
          exact h3.trans (mul_le_mul_of_nonneg_right h1 hm0)
        exact_mod_cast this
      · have : (n : ℝ) ≤ n₂ := by
          rw [hn]
          exact (mul_le_mul_of_nonneg_right h2.le hm0).trans h4
        exact_mod_cast this
    have hsup : n₁ ≤ n ∧ n ≤ n₂ → w ≤ m ∧ m ≤ V := by
      rintro ⟨h3, h4⟩
      have h3' : (n₁ : ℝ) ≤ n := by exact_mod_cast h3
      have h4' : (n : ℝ) ≤ n₂ := by exact_mod_cast h4
      rw [hn] at h3' h4'
      exact ⟨(hw m).mpr (h3'.trans (mul_le_mul_of_nonneg_right h2.le hm0)),
        (hV m).mpr ((mul_le_mul_of_nonneg_right h1 hm0).trans h4')⟩
    by_cases hM : u ≤ m ∧ m ≤ v
    · rw [if_pos hM, if_pos (hsub hM), sub_self, abs_zero]
      split_ifs <;> norm_num
    · rw [if_neg hM, sub_zero]
      by_cases hW : n₁ ≤ n ∧ n ≤ n₂
      · obtain ⟨h5, h6⟩ := hsup hW
        rw [if_pos hW, abs_one]
        by_cases h7 : u ≤ m
        · have h8 : v + 1 ≤ m ∧ m ≤ V := ⟨by omega, h6⟩
          rw [if_pos h8]
          split_ifs <;> norm_num
        · have h8 : w ≤ m ∧ m ≤ u - 1 := ⟨h5, by omega⟩
          rw [if_pos h8]
          split_ifs <;> norm_num
      · rw [if_neg hW, abs_zero]
        split_ifs <;> norm_num
  have e1 : (if n₁ ≤ n ∧ n ≤ n₂ then a e * b m else 0) - a e * cutSeq u (min v (2 * u)) b m
        - a e * cutSeq (2 * u + 1) v b m =
      a e * b m * ((if n₁ ≤ n ∧ n ≤ n₂ then (1 : ℝ) else 0)
        - (if u ≤ m ∧ m ≤ min v (2 * u) then 1 else 0)
        - (if 2 * u + 1 ≤ m ∧ m ≤ v then 1 else 0)) := by
    have h3 : ∀ s t : ℕ, cutSeq s t b m = b m * (if s ≤ m ∧ m ≤ t then (1 : ℝ) else 0) := by
      intro s t
      unfold cutSeq
      split_ifs <;> simp
    have h4 : (if n₁ ≤ n ∧ n ≤ n₂ then a e * b m else 0) =
        a e * b m * (if n₁ ≤ n ∧ n ≤ n₂ then (1 : ℝ) else 0) := by
      split_ifs <;> simp
    rw [h3, h3, h4]
    ring
  have e2 : |a e| * cutSeq w (u - 1) b m + |a e| * cutSeq (v + 1) V b m =
      |a e| * b m * ((if w ≤ m ∧ m ≤ u - 1 then (1 : ℝ) else 0)
        + (if v + 1 ≤ m ∧ m ≤ V then 1 else 0)) := by
    have h3 : ∀ s t : ℕ, cutSeq s t b m = b m * (if s ≤ m ∧ m ≤ t then (1 : ℝ) else 0) := by
      intro s t
      unfold cutSeq
      split_ifs <;> simp
    rw [h3, h3]
    ring
  rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg (hb m)]
  exact mul_le_mul_of_nonneg_left key (mul_nonneg (abs_nonneg _) (hb m))

/-- The lower boundary majorant lives on `n` within a factor `1 + t` of `n₁`. -/
lemma near_of_low_ne_zero {N N' t : ℝ} {n₁ u w : ℕ} {a b : ℕ → ℝ} (hNN : N' = N * (1 + t))
    (ht : 0 ≤ t)
    (ha : ∀ e, a e ≠ 0 → N ≤ (e : ℝ) ∧ (e : ℝ) < N')
    (hu : ∀ m : ℕ, u ≤ m ↔ (n₁ : ℝ) ≤ N * m) (hw : ∀ m : ℕ, w ≤ m ↔ (n₁ : ℝ) ≤ N' * m)
    {n : ℕ} (hn : dirichletConv (fun e => |a e|) (cutSeq w (u - 1) b) n ≠ 0) :
    (n₁ : ℝ) ≤ n * (1 + t) ∧ (n : ℝ) ≤ n₁ * (1 + t) := by
  unfold dirichletConv at hn
  obtain ⟨e, he, hterm⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hae : a e ≠ 0 := abs_ne_zero.mp (left_ne_zero_of_mul hterm)
  obtain ⟨⟨hwm, hmu⟩, -⟩ := cutSeq_ne (right_ne_zero_of_mul hterm)
  obtain ⟨h1, h2⟩ := ha e hae
  have hmul : e * (n / e) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
  have hm1 : 1 ≤ n / e := by
    refine Nat.div_pos (Nat.divisor_le he) (Nat.pos_of_mem_divisors he)
  have hnR : (n : ℝ) = (e : ℝ) * ((n / e : ℕ) : ℝ) := by exact_mod_cast hmul.symm
  generalize n / e = m at hwm hmu hm1 hnR
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h3 : N * (m : ℝ) < n₁ := by
    by_contra h
    have := (hu m).mpr (not_lt.mp h)
    omega
  have h4 := (hw m).mp hwm
  have ht1 : (0 : ℝ) ≤ 1 + t := by linarith
  refine ⟨?_, ?_⟩
  · have h5 : N * (m : ℝ) ≤ n := by
      rw [hnR]
      exact mul_le_mul_of_nonneg_right h1 hm0
    calc (n₁ : ℝ) ≤ N' * m := h4
      _ = N * m * (1 + t) := by rw [hNN]; ring
      _ ≤ n * (1 + t) := mul_le_mul_of_nonneg_right h5 ht1
  · calc (n : ℝ) = (e : ℝ) * m := hnR
      _ ≤ N' * m := mul_le_mul_of_nonneg_right h2.le hm0
      _ = N * m * (1 + t) := by rw [hNN]; ring
      _ ≤ n₁ * (1 + t) := mul_le_mul_of_nonneg_right h3.le ht1

/-- The upper boundary majorant lives on `n` within a factor `1 + t` of `n₂`. -/
lemma near_of_high_ne_zero {N N' t : ℝ} {n₂ v V : ℕ} {a b : ℕ → ℝ} (hNN : N' = N * (1 + t))
    (ht : 0 ≤ t)
    (ha : ∀ e, a e ≠ 0 → N ≤ (e : ℝ) ∧ (e : ℝ) < N')
    (hv : ∀ m : ℕ, m ≤ v ↔ N' * m ≤ n₂) (hV : ∀ m : ℕ, m ≤ V ↔ N * m ≤ n₂)
    {n : ℕ} (hn : dirichletConv (fun e => |a e|) (cutSeq (v + 1) V b) n ≠ 0) :
    (n₂ : ℝ) ≤ n * (1 + t) ∧ (n : ℝ) ≤ n₂ * (1 + t) := by
  unfold dirichletConv at hn
  obtain ⟨e, he, hterm⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hae : a e ≠ 0 := abs_ne_zero.mp (left_ne_zero_of_mul hterm)
  obtain ⟨⟨hvm, hmV⟩, -⟩ := cutSeq_ne (right_ne_zero_of_mul hterm)
  obtain ⟨h1, h2⟩ := ha e hae
  have hmul : e * (n / e) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
  have hnR : (n : ℝ) = (e : ℝ) * ((n / e : ℕ) : ℝ) := by exact_mod_cast hmul.symm
  generalize n / e = m at hvm hmV hnR
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h3 : (n₂ : ℝ) < N' * m := by
    by_contra h
    have := (hv m).mpr (not_lt.mp h)
    omega
  have h4 := (hV m).mp hmV
  have ht1 : (0 : ℝ) ≤ 1 + t := by linarith
  refine ⟨?_, ?_⟩
  · have h5 : N * (m : ℝ) ≤ n := by
      rw [hnR]
      exact mul_le_mul_of_nonneg_right h1 hm0
    calc (n₂ : ℝ) ≤ N' * m := h3.le
      _ = N * m * (1 + t) := by rw [hNN]; ring
      _ ≤ n * (1 + t) := mul_le_mul_of_nonneg_right h5 ht1
  · calc (n : ℝ) = (e : ℝ) * m := hnR
      _ ≤ N' * m := mul_le_mul_of_nonneg_right h2.le hm0
      _ = N * m * (1 + t) := by rw [hNN]; ring
      _ ≤ n₂ * (1 + t) := mul_le_mul_of_nonneg_right h4 ht1

lemma ceil_div_le_iff {N : ℝ} (hN : 0 < N) (y m : ℕ) :
    ⌈(y : ℝ) / N⌉₊ ≤ m ↔ (y : ℝ) ≤ N * m := by
  rw [Nat.ceil_le, div_le_iff₀ hN, mul_comm]

lemma le_floor_div_iff {N : ℝ} (hN : 0 < N) (y m : ℕ) :
    m ≤ ⌊(y : ℝ) / N⌋₊ ↔ N * m ≤ (y : ℝ) := by
  rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg _) hN.le), le_div_iff₀ hN, mul_comm]

/-- The majorant of the error at the lower end of the window, on the `j`-th block. -/
noncomputable def lowU (ε : ℝ) (k : ℕ) (x : ℝ) (j n₁ : ℕ) (α β : ℕ → ℝ) : ℕ → ℝ :=
  dirichletConv (blockSeq ε k x j (fun n => |α n|))
    (cutSeq ⌈(n₁ : ℝ) / node ε k x (j + 1)⌉₊ (⌈(n₁ : ℝ) / node ε k x j⌉₊ - 1) β)

/-- The majorant of the error at the upper end of the window, on the `j`-th block. -/
noncomputable def highU (ε : ℝ) (k : ℕ) (x : ℝ) (j n₂ : ℕ) (α β : ℕ → ℝ) : ℕ → ℝ :=
  dirichletConv (blockSeq ε k x j (fun n => |α n|))
    (cutSeq (⌊(n₂ : ℝ) / node ε k x (j + 1)⌋₊ + 1) ⌊(n₂ : ℝ) / node ε k x j⌋₊ β)

/-- A convolution of a block with a short range is supported below `40 x`. -/
lemma mem_range_of_conv_ne_zero {ε x : ℝ} {k j u v : ℕ} {f g : ℕ → ℝ} (hx : 0 < x)
    (hlog : 1 ≤ Real.log x) (hv : v ≤ 2 * u) (hnu : node ε k x j * u ≤ 10 * x) {n : ℕ}
    (hn : dirichletConv (blockSeq ε k x j f) (cutSeq u v g) n ≠ 0) :
    n ∈ range (⌊40 * x⌋₊ + 1) := by
  unfold dirichletConv at hn
  obtain ⟨e, he, hterm⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨⟨-, h1⟩, -⟩ := blockSeq_ne (left_ne_zero_of_mul hterm)
  obtain ⟨⟨-, h2⟩, -⟩ := cutSeq_ne (right_ne_zero_of_mul hterm)
  have hmul : e * (n / e) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
  have hnR : (n : ℝ) = (e : ℝ) * ((n / e : ℕ) : ℝ) := by exact_mod_cast hmul.symm
  have h3 : ((n / e : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast h2.trans hv
  have hN := node_pos (ε := ε) (k := k) hx hlog j
  have h4 : (e : ℝ) ≤ node ε k x j * 2 := by
    refine h1.le.trans ?_
    rw [node_succ]
    exact mul_le_mul_of_nonneg_left (by linarith [lam_le_one (k := k) hlog]) hN.le
  refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
  calc (n : ℝ) = (e : ℝ) * ((n / e : ℕ) : ℝ) := hnR
    _ ≤ (node ε k x j * 2) * (2 * (u : ℝ)) :=
        mul_le_mul h4 h3 (Nat.cast_nonneg _) (by linarith)
    _ = 4 * (node ε k x j * u) := by ring
    _ ≤ 40 * x := by linarith

/-- The window is bounded by the contributions of the blocks: four pieces to which `GEH` applies,
and the mass of the two majorants. -/
lemma discSum_window_le {ϑ ε x Bm Bb : ℝ} {k n₁ n₂ : ℕ} (hε : 0 < ε) (hx : 1 ≤ x)
    (hlog : 1 ≤ Real.log x) {α β : ℕ → ℝ}
    (hα : ∀ n, α n ≠ 0 → x ^ ε ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ^ (1 - ε)) (hβ : ∀ m, 0 ≤ β m)
    (h1 : x ≤ n₁) (h12 : n₁ ≤ n₂) (h2 : (n₂ : ℝ) ≤ 3 * x)
    (hmain : ∀ j u v : ℕ, node ε k x j ≤ x ^ (1 - ε) → v ≤ 2 * u →
      x / 4 ≤ node ε k x j * u → node ε k x j * u ≤ 10 * x →
      discSum ϑ x (dirichletConv (blockSeq ε k x j α) (cutSeq u v β)) ≤ Bm)
    (hbd : ∀ j u v : ℕ, node ε k x j ≤ x ^ (1 - ε) → v ≤ 2 * u →
      x / 4 ≤ node ε k x j * u → node ε k x j * u ≤ 10 * x →
      discSum ϑ x (dirichletConv (blockSeq ε k x j (fun n => |α n|)) (cutSeq u v β)) ≤ Bb) :
    discSum ϑ x (win n₁ n₂ (dirichletConv α β)) ≤
      (blocks ε k x).card * (2 * Bm + 2 * Bb) +
        (∑ q ∈ Icc (1 : ℕ) ⌊x ^ ϑ⌋₊, 2 / (q.totient : ℝ)) *
          ∑ j ∈ blocks ε k x, ∑ n ∈ range (⌊40 * x⌋₊ + 1),
            (lowU ε k x j n₁ α β n + highU ε k x j n₂ α β n) := by
  have hx0 : 0 < x := by linarith
  have hl := lam_pos (k := k) hlog
  have hl1 := lam_le_one (k := k) hlog
  set S := range (⌊40 * x⌋₊ + 1) with hS
  -- the four pieces on each block
  set u₁ : ℕ → ℕ := fun j => ⌈(n₁ : ℝ) / node ε k x j⌉₊ with hu₁
  set v₁ : ℕ → ℕ := fun j => ⌊(n₂ : ℝ) / node ε k x (j + 1)⌋₊ with hv₁
  set M₁ : ℕ → ℕ → ℝ := fun j => dirichletConv (blockSeq ε k x j α)
    (cutSeq (u₁ j) (min (v₁ j) (2 * u₁ j)) β) with hM₁
  set M₂ : ℕ → ℕ → ℝ := fun j => dirichletConv (blockSeq ε k x j α)
    (cutSeq (2 * u₁ j + 1) (v₁ j) β) with hM₂
  set G : ℕ → ℕ → ℝ := fun j => win n₁ n₂ (dirichletConv (blockSeq ε k x j α) β) with hG
  -- index conditions
  have hcond : ∀ j ∈ blocks ε k x,
      (min (v₁ j) (2 * u₁ j) ≤ 2 * u₁ j ∧ x / 4 ≤ node ε k x j * (u₁ j) ∧
        node ε k x j * (u₁ j) ≤ 10 * x) ∧
      (v₁ j ≤ 2 * (2 * u₁ j + 1) ∧ x / 4 ≤ node ε k x j * ((2 * u₁ j + 1 : ℕ) : ℝ) ∧
        node ε k x j * ((2 * u₁ j + 1 : ℕ) : ℝ) ≤ 10 * x) ∧
      (u₁ j - 1 ≤ 2 * ⌈(n₁ : ℝ) / node ε k x (j + 1)⌉₊ ∧
        x / 4 ≤ node ε k x j * (⌈(n₁ : ℝ) / node ε k x (j + 1)⌉₊ : ℝ) ∧
        node ε k x j * (⌈(n₁ : ℝ) / node ε k x (j + 1)⌉₊ : ℝ) ≤ 10 * x) ∧
      (⌊(n₂ : ℝ) / node ε k x j⌋₊ ≤ 2 * (v₁ j + 1) ∧
        x / 4 ≤ node ε k x j * ((v₁ j + 1 : ℕ) : ℝ) ∧
        node ε k x j * ((v₁ j + 1 : ℕ) : ℝ) ≤ 10 * x) := by
    intro j hj
    have hNle : node ε k x j ≤ x ^ (1 - ε) := (mem_filter.mp hj).2
    have hNx : node ε k x j ≤ x :=
      hNle.trans ((Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans (Real.rpow_one x).le)
    have hN := node_pos (ε := ε) (k := k) hx0 hlog j
    have hN' := node_pos (ε := ε) (k := k) hx0 hlog (j + 1)
    have hsucc := node_succ ε k x j
    have h12R : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast h12
    have hn1le : (n₁ : ℝ) ≤ 3 * x := h12R.trans h2
    -- the four endpoints
    have a1 : (n₁ : ℝ) ≤ node ε k x j * (u₁ j) := (ceil_div_le_iff hN n₁ _).mp le_rfl
    have a2 : node ε k x j * (u₁ j) < n₁ + node ε k x j := by
      have h := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (α := ℝ) n₁) hN.le)
      have h' := mul_lt_mul_of_pos_left h hN
      rwa [mul_add, mul_div_cancel₀ _ hN.ne', mul_one] at h'
    have b1 : (n₁ : ℝ) ≤ node ε k x (j + 1) * (⌈(n₁ : ℝ) / node ε k x (j + 1)⌉₊ : ℝ) :=
      (ceil_div_le_iff hN' n₁ _).mp le_rfl
    have b2 : node ε k x (j + 1) * (⌈(n₁ : ℝ) / node ε k x (j + 1)⌉₊ : ℝ) <
        n₁ + node ε k x (j + 1) := by
      have h := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (α := ℝ) n₁) hN'.le)
      have h' := mul_lt_mul_of_pos_left h hN'
      rwa [mul_add, mul_div_cancel₀ _ hN'.ne', mul_one] at h'
    have c1 : node ε k x (j + 1) * (v₁ j) ≤ n₂ := (le_floor_div_iff hN' n₂ _).mp le_rfl
    have c2 : (n₂ : ℝ) < node ε k x (j + 1) * ((v₁ j : ℝ) + 1) := by
      have h := Nat.lt_floor_add_one ((n₂ : ℝ) / node ε k x (j + 1))
      rw [div_lt_iff₀ hN', mul_comm] at h
      exact h
    have d1 : node ε k x j * (⌊(n₂ : ℝ) / node ε k x j⌋₊ : ℝ) ≤ n₂ :=
      (le_floor_div_iff hN n₂ _).mp le_rfl
    generalize ⌈(n₁ : ℝ) / node ε k x (j + 1)⌉₊ = w at b1 b2 ⊢
    rw [hsucc] at b1 b2 c1 c2
    have hv0 : (0 : ℝ) ≤ v₁ j := Nat.cast_nonneg _
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
    have hNl : node ε k x j * lam k x ≤ node ε k x j :=
      (mul_le_mul_of_nonneg_left hl1 hN.le).trans (mul_one _).le
    refine ⟨⟨min_le_right _ _, by linarith, by linarith⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩⟩
    · have h3 : (v₁ j : ℝ) ≤ 3 * (u₁ j : ℝ) := by
        have h4 : node ε k x j * (v₁ j) ≤ node ε k x j * (3 * (u₁ j : ℝ)) := by
          have h5 : node ε k x j * (v₁ j) ≤ node ε k x j * (1 + lam k x) * (v₁ j) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN.le (by linarith)) hv0
          linarith
        exact le_of_mul_le_mul_left h4 hN
      have h6 : v₁ j ≤ 3 * u₁ j := by exact_mod_cast h3
      omega
    · push_cast
      nlinarith
    · push_cast
      linarith
    · have h3 : ((u₁ j : ℝ) - 1) < (1 + lam k x) * (w : ℝ) := by
        refine lt_of_mul_lt_mul_left ?_ hN.le
        calc node ε k x j * ((u₁ j : ℝ) - 1) < n₁ := by linarith
          _ ≤ node ε k x j * ((1 + lam k x) * (w : ℝ)) := by
            rw [← mul_assoc]; exact b1
      have h4 : (u₁ j : ℝ) - 1 < 2 * (w : ℝ) :=
        h3.trans_le (mul_le_mul_of_nonneg_right (by linarith) hw0)
      have h5 : (u₁ j : ℝ) < ((2 * w + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have h6 : u₁ j < 2 * w + 1 := by exact_mod_cast h5
      omega
    · have h3 : (n₁ : ℝ) ≤ 2 * (node ε k x j * (w : ℝ)) := by
        refine b1.trans ?_
        have : node ε k x j * (1 + lam k x) * (w : ℝ) =
            (node ε k x j * (w : ℝ)) * (1 + lam k x) := by ring
        rw [this, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hN.le hw0)
      linarith
    · have h3 : node ε k x j * (w : ℝ) ≤
          node ε k x j * (1 + lam k x) * (w : ℝ) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN.le (by linarith)) hw0
      linarith
    · have h3 : (⌊(n₂ : ℝ) / node ε k x j⌋₊ : ℝ) < (1 + lam k x) * ((v₁ j : ℝ) + 1) := by
        refine lt_of_mul_lt_mul_left ?_ hN.le
        rw [← mul_assoc]
        exact d1.trans_lt c2
      have h4 : (⌊(n₂ : ℝ) / node ε k x j⌋₊ : ℝ) < ((2 * (v₁ j + 1) : ℕ) : ℝ) := by
        push_cast
        exact h3.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      have h5 : ⌊(n₂ : ℝ) / node ε k x j⌋₊ < 2 * (v₁ j + 1) := by exact_mod_cast h4
      omega
    · push_cast
      have h3 : (n₂ : ℝ) ≤ 2 * (node ε k x j * ((v₁ j : ℝ) + 1)) := by
        refine c2.le.trans ?_
        have : node ε k x j * (1 + lam k x) * ((v₁ j : ℝ) + 1) =
            (node ε k x j * ((v₁ j : ℝ) + 1)) * (1 + lam k x) := by ring
        rw [this, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hN.le (by linarith))
      linarith
    · push_cast
      have h3 : node ε k x j * (v₁ j : ℝ) ≤ node ε k x j * (1 + lam k x) * (v₁ j : ℝ) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN.le (by linarith)) hv0
      linarith
  -- supports
  have hsM₁ : ∀ j ∈ blocks ε k x, ∀ n, M₁ j n ≠ 0 → n ∈ S := fun j hj n hn =>
    mem_range_of_conv_ne_zero hx0 hlog (hcond j hj).1.1 (hcond j hj).1.2.2 hn
  have hsM₂ : ∀ j ∈ blocks ε k x, ∀ n, M₂ j n ≠ 0 → n ∈ S := fun j hj n hn =>
    mem_range_of_conv_ne_zero hx0 hlog (hcond j hj).2.1.1 (hcond j hj).2.1.2.2 hn
  have hsL : ∀ j ∈ blocks ε k x, ∀ n, lowU ε k x j n₁ α β n ≠ 0 → n ∈ S := fun j hj n hn =>
    mem_range_of_conv_ne_zero hx0 hlog (hcond j hj).2.2.1.1 (hcond j hj).2.2.1.2.2 hn
  have hsH : ∀ j ∈ blocks ε k x, ∀ n, highU ε k x j n₂ α β n ≠ 0 → n ∈ S := fun j hj n hn =>
    mem_range_of_conv_ne_zero hx0 hlog (hcond j hj).2.2.2.1 (hcond j hj).2.2.2.2.2 hn
  have hsG : ∀ j ∈ blocks ε k x, ∀ n, G j n ≠ 0 → n ∈ S := by
    intro j _ n hn
    simp only [hG, win] at hn
    split_ifs at hn with hc
    · refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
      have : (n : ℝ) ≤ n₂ := by exact_mod_cast hc.2
      linarith
    · exact absurd rfl hn
  -- decomposition
  have hdecomp : win n₁ n₂ (dirichletConv α β) = fun n => ∑ j ∈ blocks ε k x, G j n := by
    funext n
    simp only [hG, win]
    split_ifs
    · unfold dirichletConv
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_mul, sum_blockSeq hε hx hlog hα]
    · simp
  -- the bound on one block
  have hblock : ∀ j ∈ blocks ε k x, ∀ q : ℕ, 1 ≤ q → ∀ a : (ZMod q)ˣ,
      |discrepancy (G j) q a.val.val| ≤
        unitSup (M₁ j) q + unitSup (M₂ j) q + unitSup (lowU ε k x j n₁ α β) q +
          unitSup (highU ε k x j n₂ α β) q +
          2 / (q.totient : ℝ) * ∑ n ∈ S,
            (lowU ε k x j n₁ α β n + highU ε k x j n₂ α β n) := by
    intro j hj q hq a
    set E : ℕ → ℝ := fun n => G j n - M₁ j n - M₂ j n with hE
    set U : ℕ → ℝ := fun n => lowU ε k x j n₁ α β n + highU ε k x j n₂ α β n with hU
    have hN := node_pos (ε := ε) (k := k) hx0 hlog j
    have hN' := node_pos (ε := ε) (k := k) hx0 hlog (j + 1)
    have hEU : ∀ n, |E n| ≤ U n := by
      intro n
      have h := abs_window_sub_main_le (N := node ε k x j) (N' := node ε k x (j + 1))
        (n₁ := n₁) (n₂ := n₂) (u := u₁ j) (v := v₁ j)
        (w := ⌈(n₁ : ℝ) / node ε k x (j + 1)⌉₊) (V := ⌊(n₂ : ℝ) / node ε k x j⌋₊)
        (a := blockSeq ε k x j α) (b := β)
        (fun e he => (blockSeq_ne he).1) hβ
        (fun m => ceil_div_le_iff hN n₁ m) (fun m => le_floor_div_iff hN' n₂ m)
        (fun m => ceil_div_le_iff hN' n₁ m) (fun m => le_floor_div_iff hN n₂ m) n
      rw [← blockSeq_abs] at h
      exact h
    have hsU : ∀ n, U n ≠ 0 → n ∈ S := by
      intro n hn
      by_cases h : lowU ε k x j n₁ α β n = 0
      · refine hsH j hj n fun h' => hn ?_
        simp only [hU, h, h', add_zero]
      · exact hsL j hj n h
    have hsE : ∀ n, E n ≠ 0 → n ∈ S := by
      intro n hn
      refine hsU n fun h => hn ?_
      have h' := hEU n
      rw [h] at h'
      exact abs_nonpos_iff.mp h'
    have hsMM : ∀ n, M₁ j n + M₂ j n ≠ 0 → n ∈ S := by
      intro n hn
      by_cases h : M₁ j n = 0
      · refine hsM₂ j hj n fun h' => hn ?_
        rw [h, h', add_zero]
      · exact hsM₁ j hj n h
    have hGj : G j = fun n => (M₁ j n + M₂ j n) + E n := by
      funext n
      simp only [hE]
      ring
    have h1' : discrepancy (G j) q a.val.val =
        discrepancy (M₁ j) q a.val.val + discrepancy (M₂ j) q a.val.val +
          discrepancy E q a.val.val := by
      rw [hGj, discrepancy_add hsMM hsE, discrepancy_add (hsM₁ j hj) (hsM₂ j hj)]
    have h2' := abs_discrepancy_le_of_abs_le hEU hsU q a.val.val
    have h3' : discrepancy U q a.val.val =
        discrepancy (lowU ε k x j n₁ α β) q a.val.val +
          discrepancy (highU ε k x j n₂ α β) q a.val.val :=
      discrepancy_add (hsL j hj) (hsH j hj) _ _
    rw [h3'] at h2'
    have h4' := abs_add_three (discrepancy (M₁ j) q a.val.val) (discrepancy (M₂ j) q a.val.val)
      (discrepancy E q a.val.val)
    have h5' := abs_add_le (discrepancy (lowU ε k x j n₁ α β) q a.val.val)
      (discrepancy (highU ε k x j n₂ α β) q a.val.val)
    have s1 := abs_discrepancy_le_unitSup (M₁ j) hq a
    have s2 := abs_discrepancy_le_unitSup (M₂ j) hq a
    have s3 := abs_discrepancy_le_unitSup (lowU ε k x j n₁ α β) hq a
    have s4 := abs_discrepancy_le_unitSup (highU ε k x j n₂ α β) hq a
    rw [h1']
    simp only [hU] at h2'
    linarith
  -- sum over `q`
  have hsum : ∀ q ∈ Icc (1 : ℕ) ⌊x ^ ϑ⌋₊, unitSup (win n₁ n₂ (dirichletConv α β)) q ≤
      (∑ j ∈ blocks ε k x, (unitSup (M₁ j) q + unitSup (M₂ j) q +
          unitSup (lowU ε k x j n₁ α β) q + unitSup (highU ε k x j n₂ α β) q)) +
        2 / (q.totient : ℝ) * ∑ j ∈ blocks ε k x, ∑ n ∈ S,
          (lowU ε k x j n₁ α β n + highU ε k x j n₂ α β n) := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    unfold unitSup
    refine ciSup_le fun a => ?_
    rw [hdecomp, discrepancy_sum _ _ S hsG, mul_sum, ← sum_add_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => hblock j hj q hq1 a)
  unfold discSum
  refine (sum_le_sum hsum).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_comm]
  refine add_le_add ?_ le_rfl
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have hNle : node ε k x j ≤ x ^ (1 - ε) := (mem_filter.mp hj).2
  have t1 := hmain j _ _ hNle (hcond j hj).1.1 (hcond j hj).1.2.1 (hcond j hj).1.2.2
  have t2 := hmain j _ _ hNle (hcond j hj).2.1.1 (hcond j hj).2.1.2.1 (hcond j hj).2.1.2.2
  have t3 := hbd j _ _ hNle (hcond j hj).2.2.1.1 (hcond j hj).2.2.1.2.1 (hcond j hj).2.2.1.2.2
  have t4 := hbd j _ _ hNle (hcond j hj).2.2.2.1 (hcond j hj).2.2.2.2.1 (hcond j hj).2.2.2.2.2
  unfold discSum at t1 t2 t3 t4
  unfold lowU highU
  simp only [hM₁, hM₂]
  linarith

/-! ### 7. The mass of the boundary majorants -/

/-- The integers within a factor `1 + t` of `y`. -/
noncomputable def shortSet (y : ℕ) (t : ℝ) : Finset ℕ :=
  Ioc (⌈(y : ℝ) / (1 + t)⌉₊ - 1) ⌊(y : ℝ) * (1 + t)⌋₊

lemma mem_shortSet {y n : ℕ} {t : ℝ} (ht : 0 ≤ t) (hy : 1 ≤ y)
    (h1 : (y : ℝ) ≤ n * (1 + t)) (h2 : (n : ℝ) ≤ y * (1 + t)) : n ∈ shortSet y t := by
  have ht1 : (0 : ℝ) < 1 + t := by linarith
  have h3 : ⌈(y : ℝ) / (1 + t)⌉₊ ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ ht1).mpr h1)
  have h4 : 0 < ⌈(y : ℝ) / (1 + t)⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hy) ht1)
  exact mem_Ioc.mpr ⟨by omega, Nat.le_floor h2⟩

lemma sum_shortSet_le {x : ℝ} {k y : ℕ} (hx : 6 ≤ x) (hlog : 3 ≤ Real.log x)
    (hs1 : Real.log x ≤ Real.sqrt x) (hs2 : (Real.log x) ^ k ≤ Real.sqrt x)
    (hy1 : x ≤ y) (hy2 : (y : ℝ) ≤ 3 * x) :
    ∑ n ∈ shortSet y (lam k x), (n.divisors.card : ℝ) ≤ 40 * x * Real.log x * lam k x := by
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hl := lam_pos (k := k) hlog1
  have hl1 := lam_le_one (k := k) hlog1
  have hlx : Real.sqrt x ≤ lam k x * x := by
    have h1 : (Real.sqrt x)⁻¹ ≤ lam k x := inv_anti₀ (pow_pos (by linarith) _) hs2
    have h2 : (Real.sqrt x)⁻¹ * x = Real.sqrt x := by
      rw [inv_mul_eq_div, Real.div_sqrt]
    exact h2.symm.le.trans (mul_le_mul_of_nonneg_right h1 hx0.le)
  unfold shortSet
  set t := lam k x with ht
  have ht1 : (0 : ℝ) < 1 + t := by linarith
  set a := ⌈(y : ℝ) / (1 + t)⌉₊ - 1 with ha
  set b := ⌊(y : ℝ) * (1 + t)⌋₊ with hb
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hy6 : (6 : ℝ) ≤ y := hx.trans hy1
  have hylt : (y : ℝ) ≤ y * (1 + t) := le_mul_of_one_le_right hy0 (by linarith)
  have hyb : y ≤ b := Nat.le_floor hylt
  have hb1 : 1 ≤ b := le_trans (by exact_mod_cast (show (1 : ℝ) ≤ y by linarith)) hyb
  have hceil : 0 < ⌈(y : ℝ) / (1 + t)⌉₊ := Nat.ceil_pos.mpr (div_pos (by linarith) ht1)
  have hcy : ⌈(y : ℝ) / (1 + t)⌉₊ ≤ y :=
    Nat.ceil_le.mpr ((div_le_iff₀ ht1).mpr hylt)
  have hab : a ≤ b := by omega
  refine (sum_card_divisors_Ioc_le hab hb1).trans ?_
  have hbR : (b : ℝ) ≤ y * (1 + t) := Nat.floor_le (by positivity)
  have hb6 : (b : ℝ) ≤ 6 * x := by
    have : (y : ℝ) * (1 + t) ≤ (3 * x) * 2 := mul_le_mul hy2 (by linarith) ht1.le (by linarith)
    linarith
  have haR : (y : ℝ) / (1 + t) - 1 ≤ a := by
    rw [ha, Nat.cast_sub (by omega : 1 ≤ ⌈(y : ℝ) / (1 + t)⌉₊), Nat.cast_one]
    have := Nat.le_ceil ((y : ℝ) / (1 + t))
    linarith
  have hydiv : (y : ℝ) * (1 - t) ≤ y / (1 + t) := by
    rw [le_div_iff₀ ht1]
    have : (y : ℝ) * (1 - t) * (1 + t) = y - y * t ^ 2 := by ring
    rw [this]
    have : 0 ≤ (y : ℝ) * t ^ 2 := by positivity
    linarith
  have hba : (b : ℝ) - a ≤ 6 * (t * x) + 1 := by
    have h1 : (b : ℝ) - a ≤ 2 * t * y + 1 := by linarith
    have h2 : t * (y : ℝ) ≤ t * (3 * x) := mul_le_mul_of_nonneg_left hy2 hl.le
    linarith
  have hba0 : (0 : ℝ) ≤ (b : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
  have hlogb : Real.log b ≤ 2 * Real.log x := by
    have h1 : Real.log b ≤ Real.log (6 * x) :=
      Real.log_le_log (by exact_mod_cast hb1) hb6
    have h2 : Real.log (6 * x) = Real.log 6 + Real.log x :=
      Real.log_mul (by norm_num) hx0.ne'
    have h3 : Real.log 6 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hlogb0 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb1)
  have hsb : Real.sqrt b ≤ 3 * Real.sqrt x := by
    have h1 : Real.sqrt b ≤ Real.sqrt (9 * x) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (9 * x) = 3 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith
  have htx0 : 0 ≤ t * x := mul_nonneg hl.le hx0.le
  have h1 : 2 * ((b : ℝ) - a) * (1 + Real.log b) ≤
      2 * (6 * (t * x) + 1) * (3 * Real.log x) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 : Real.sqrt x * 3 ≤ (t * x) * Real.log x :=
    mul_le_mul hlx hlog (by norm_num) htx0
  have h3 : 40 * x * Real.log x * t = 40 * ((t * x) * Real.log x) := by ring
  have h4 : 2 * (6 * (t * x) + 1) * (3 * Real.log x) =
      36 * ((t * x) * Real.log x) + 6 * Real.log x := by ring
  have h5 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  rw [h3]
  linarith

/-- Summed over the blocks, the boundary majorants are at most a divisor sum over two short
intervals. -/
lemma sum_boundary_le {ε x Mab : ℝ} {k n₁ n₂ : ℕ} (hε : 0 < ε) (hx : 1 ≤ x)
    (hlog : 1 ≤ Real.log x) {α β : ℕ → ℝ}
    (hα : ∀ n, α n ≠ 0 → x ^ ε ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ^ (1 - ε)) (hβ : ∀ m, 0 ≤ β m)
    (hMab0 : 0 ≤ Mab) (hMab : ∀ e m, |α e| * β m ≤ Mab) (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂)
    (S : Finset ℕ) :
    ∑ j ∈ blocks ε k x, ∑ n ∈ S, (lowU ε k x j n₁ α β n + highU ε k x j n₂ α β n) ≤
      Mab * (∑ n ∈ shortSet n₁ (lam k x), (n.divisors.card : ℝ)) +
        Mab * (∑ n ∈ shortSet n₂ (lam k x), (n.divisors.card : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hl := lam_pos (k := k) hlog
  have hαabs : ∀ n, |α n| ≠ 0 → x ^ ε ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ^ (1 - ε) :=
    fun n hn => hα n (abs_ne_zero.mp hn)
  -- pointwise bound for a family of majorants supported near `y`
  have key : ∀ (F : ℕ → ℕ → ℝ) (y : ℕ) (s t : ℕ → ℕ), 1 ≤ y →
      (∀ j, F j = dirichletConv (blockSeq ε k x j (fun n => |α n|)) (cutSeq (s j) (t j) β)) →
      (∀ j n, F j n ≠ 0 → (y : ℝ) ≤ n * (1 + lam k x) ∧ (n : ℝ) ≤ y * (1 + lam k x)) →
      ∑ j ∈ blocks ε k x, ∑ n ∈ S, F j n ≤
        Mab * ∑ n ∈ shortSet y (lam k x), (n.divisors.card : ℝ) := by
    intro F y s t hy hF hnear
    have hpt : ∀ n, ∑ j ∈ blocks ε k x, F j n ≤
        if n ∈ shortSet y (lam k x) then Mab * (n.divisors.card : ℝ) else 0 := by
      intro n
      split_ifs with hn
      · have h3 : ∀ j ∈ blocks ε k x, F j n ≤
            ∑ e ∈ n.divisors, blockSeq ε k x j (fun n => |α n|) e * β (n / e) := by
          intro j _
          rw [hF j]
          refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ ?_
          · unfold cutSeq
            split_ifs
            · exact le_rfl
            · exact hβ _
          · unfold blockSeq
            split_ifs
            · exact abs_nonneg _
            · exact le_rfl
        refine (sum_le_sum h3).trans ?_
        rw [sum_comm]
        have h4 : ∀ e ∈ n.divisors,
            ∑ j ∈ blocks ε k x, blockSeq ε k x j (fun n => |α n|) e * β (n / e) ≤ Mab := by
          intro e _
          rw [← sum_mul, sum_blockSeq hε hx hlog hαabs]
          exact hMab _ _
        refine (sum_le_sum h4).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_comm]
      · refine (sum_eq_zero fun j _ => ?_).le
        by_contra h
        obtain ⟨h5, h6⟩ := hnear j n h
        exact hn (mem_shortSet hl.le hy h5 h6)
    rw [sum_comm]
    refine (sum_le_sum fun n _ => hpt n).trans ?_
    rw [sum_ite_mem, mul_sum]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun n _ _ => mul_nonneg hMab0 (Nat.cast_nonneg _))
  have hL := key (fun j => lowU ε k x j n₁ α β) n₁
    (fun j => ⌈(n₁ : ℝ) / node ε k x (j + 1)⌉₊)
    (fun j => ⌈(n₁ : ℝ) / node ε k x j⌉₊ - 1) h1 (fun _ => rfl) (by
      intro j n hn
      have hN := node_pos (ε := ε) (k := k) hx0 hlog j
      have hN' := node_pos (ε := ε) (k := k) hx0 hlog (j + 1)
      simp only [lowU, blockSeq_abs] at hn
      exact near_of_low_ne_zero (node_succ ε k x j) hl.le (fun e he => (blockSeq_ne he).1)
        (fun m => ceil_div_le_iff hN n₁ m) (fun m => ceil_div_le_iff hN' n₁ m) hn)
  have hH := key (fun j => highU ε k x j n₂ α β) n₂
    (fun j => ⌊(n₂ : ℝ) / node ε k x (j + 1)⌋₊ + 1)
    (fun j => ⌊(n₂ : ℝ) / node ε k x j⌋₊) h2 (fun _ => rfl) (by
      intro j n hn
      have hN := node_pos (ε := ε) (k := k) hx0 hlog j
      have hN' := node_pos (ε := ε) (k := k) hx0 hlog (j + 1)
      simp only [highU, blockSeq_abs] at hn
      exact near_of_high_ne_zero (node_succ ε k x j) hl.le (fun e he => (blockSeq_ne he).1)
        (fun m => le_floor_div_iff hN' n₂ m) (fun m => le_floor_div_iff hN n₂ m) hn)
  simp only [sum_add_distrib]
  exact add_le_add hL hH

/-! ### 8. Assembly -/

/-- A power of `log x` with a real exponent is bounded by one with a natural exponent. -/
lemma nat_exponent {f : ℝ → ℕ → ℝ}
    (h : ∃ C L : ℝ, ∀ᶠ x in atTop, ∀ n : ℕ, |f x n| ≤ C * (Real.log x) ^ L) :
    ∃ C : ℝ, ∃ L : ℕ, 0 ≤ C ∧ ∀ᶠ x in atTop, ∀ n : ℕ, |f x n| ≤ C * (Real.log x) ^ L := by
  obtain ⟨C, L, hev⟩ := h
  refine ⟨max C 0, ⌈L⌉₊, le_max_right _ _, ?_⟩
  filter_upwards [hev, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl n
  refine (hx n).trans ?_
  have h1 : (Real.log x) ^ L ≤ (Real.log x) ^ ⌈L⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil L)
  exact mul_le_mul (le_max_left _ _) h1 (Real.rpow_nonneg (by linarith) _) (le_max_right _ _)

lemma eventually_log_pow_le_sqrt (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    one_pos
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [one_mul, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx1) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.sqrt_eq_rpow] at hx
  exact hx

end CutoffProof

open CutoffProof in
/-- **Claim 2.6 implies its form with a window.** -/
theorem gehCutoff_of_GEHAt {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hGEH : GEHAt ϑ) :
    GEHCutoff ϑ := by
  intro α β ε hε hα hβ hsupp hsw A hA
  obtain ⟨Cα, Lα, hCα, hαb⟩ := nat_exponent hα
  obtain ⟨Cβ, Lβ, hCβ, hβb⟩ : ∃ C : ℝ, ∃ L : ℕ, 0 ≤ C ∧
      ∀ᶠ x in atTop, ∀ n : ℕ, |β x n| ≤ C * (Real.log x) ^ L := by
    refine nat_exponent ?_
    obtain ⟨C, L, h⟩ := hβ
    refine ⟨C, L, ?_⟩
    filter_upwards [h] with x hx n
    rw [abs_of_nonneg (hx n).1]
    exact (hx n).2
  have hβ0 : ∀ᶠ x in atTop, ∀ m : ℕ, 0 ≤ β x m := by
    obtain ⟨C, L, h⟩ := hβ
    filter_upwards [h] with x hx m
    exact (hx m).1
  set k : ℕ := ⌈A⌉₊ + Lα + Lβ + 6 with hk
  set A₁ : ℝ := A + k + 1 with hA₁
  have hA₁1 : 1 ≤ A₁ := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  obtain ⟨Cm, hCm, hm⟩ := block_uniform hGEH hε k hA₁1 α β ⟨Cα, Lα, hCα, hαb⟩
    ⟨Cβ, Lβ, hCβ, hβb⟩ hsw
  obtain ⟨Cb, hCb, hb⟩ := block_uniform hGEH hε k hA₁1 (fun x n => |α x n|) β
    ⟨Cα, Lα, hCα, by
      filter_upwards [hαb] with x hx n
      rw [abs_abs]
      exact hx n⟩ ⟨Cβ, Lβ, hCβ, hβb⟩ hsw
  refine ⟨6 * (Cm + Cb) + 1280 * (Cα * Cβ) + 1, by positivity, ?_⟩
  filter_upwards [hm, hb, hsupp, hαb, hβb, hβ0, eventually_ge_atTop (6 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 3, eventually_log_pow_le_sqrt 1,
    eventually_log_pow_le_sqrt k] with x hxm hxb hxs hxα hxβ hxβ0 hx6 hlog3 hs1 hs2
    X₁ X₂ hX1 hX2
  rw [pow_one] at hs1
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  change discSum ϑ x (fun n => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then
    dirichletConv (α x) (β x) n else 0) ≤ _
  have hLA : 0 ≤ (Real.log x) ^ (-A) := Real.rpow_nonneg hlog0.le _
  by_cases h12 : ⌈X₁⌉₊ ≤ ⌊X₂⌋₊
  swap
  · have h0 : (fun n : ℕ => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then
        dirichletConv (α x) (β x) n else 0) = fun _ => 0 := by
      funext n
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h12 ((Nat.ceil_le.mpr h1).trans (Nat.le_floor h2))
    have h1 : discSum ϑ x (fun _ => 0) = 0 := by
      unfold discSum unitSup
      simp
    rw [h0, h1]
    exact mul_nonneg (mul_nonneg (by positivity) hx0.le) hLA
  set n₁ := ⌈X₁⌉₊ with hn₁
  set n₂ := ⌊X₂⌋₊ with hn₂
  have h1 : x ≤ (n₁ : ℝ) := hX1.trans (Nat.le_ceil _)
  have hn₁1 : 1 ≤ n₁ := by
    have : (1 : ℝ) ≤ (n₁ : ℝ) := hx1.trans h1
    exact_mod_cast this
  have hn₂1 : 1 ≤ n₂ := hn₁1.trans h12
  have hX20 : 0 ≤ X₂ := by
    by_contra h
    have : n₂ = 0 := Nat.floor_of_nonpos (not_le.mp h).le
    omega
  have h2 : (n₂ : ℝ) ≤ 3 * x := (Nat.floor_le hX20).trans hX2
  have h12R : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast h12
  have hwin : (fun n : ℕ => if X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂ then
      dirichletConv (α x) (β x) n else 0) = win n₁ n₂ (dirichletConv (α x) (β x)) := by
    funext n
    have e : (X₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ X₂) ↔ (n₁ ≤ n ∧ n ≤ n₂) := by
      rw [hn₁, hn₂, Nat.ceil_le, Nat.le_floor_iff hX20]
    unfold win
    simp only [e]
  rw [hwin]
  refine (discSum_window_le (k := k) hε hx1 hlog hxs hxβ0 h1 h12 h2 hxm hxb).trans ?_
  -- the pieces handled by `GEH`
  have hcard := card_blocks_le (ε := ε) (k := k) hlog
  have hpow : (Real.log x) ^ (k + 1) * (Real.log x) ^ (-A₁) = (Real.log x) ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlog0]
    congr 1
    rw [hA₁]
    push_cast
    ring
  have hmainpart : ((blocks ε k x).card : ℝ) *
      (2 * (Cm * x * (Real.log x) ^ (-A₁)) + 2 * (Cb * x * (Real.log x) ^ (-A₁))) ≤
        6 * (Cm + Cb) * x * (Real.log x) ^ (-A) := by
    have h0 : 0 ≤ (Real.log x) ^ (-A₁) := Real.rpow_nonneg hlog0.le _
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [← hpow]
    ring
  -- the mass of the majorants
  have hbd := sum_boundary_le (k := k) (n₁ := n₁) (n₂ := n₂) (α := α x) (β := β x)
    (Mab := (Cα * (Real.log x) ^ Lα) * (Cβ * (Real.log x) ^ Lβ)) hε hx1 hlog hxs hxβ0
    (by positivity)
    (fun e m => mul_le_mul (hxα e) ((le_abs_self _).trans (hxβ m)) (hxβ0 m) (by positivity))
    hn₁1 (hn₁1.trans h12) (range (⌊40 * x⌋₊ + 1))
  have hs₁ := sum_shortSet_le (k := k) (y := n₁) hx6 hlog3 hs1 hs2 h1 (h12R.trans h2)
  have hs₂ := sum_shortSet_le (k := k) (y := n₂) hx6 hlog3 hs1 hs2 (h1.trans h12R) h2
  have htot : ∑ q ∈ Icc (1 : ℕ) ⌊x ^ ϑ⌋₊, 2 / (q.totient : ℝ) ≤ 16 * (Real.log x) ^ 2 := by
    have hQ1 : 1 ≤ ⌊x ^ ϑ⌋₊ :=
      Nat.le_floor (by exact_mod_cast Real.one_le_rpow hx1 hϑ0.le)
    have hQx : (⌊x ^ ϑ⌋₊ : ℝ) ≤ x :=
      (Nat.floor_le (Real.rpow_nonneg hx0.le _)).trans
        ((Real.rpow_le_rpow_of_exponent_le hx1 hϑ1.le).trans (Real.rpow_one x).le)
    have hlogQ : Real.log ⌊x ^ ϑ⌋₊ ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hQ1) hQx
    have hlogQ0 : 0 ≤ Real.log ⌊x ^ ϑ⌋₊ := Real.log_nonneg (by exact_mod_cast hQ1)
    have h3 := sum_inv_totient_le hQ1
    have h4 : (1 + Real.log ⌊x ^ ϑ⌋₊) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h5 : ∑ q ∈ Icc (1 : ℕ) ⌊x ^ ϑ⌋₊, 2 / (q.totient : ℝ) =
        2 * ∑ q ∈ Icc (1 : ℕ) ⌊x ^ ϑ⌋₊, (1 : ℝ) / (q.totient : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [h5]
    nlinarith
  have hmass : ∑ j ∈ blocks ε k x, ∑ n ∈ range (⌊40 * x⌋₊ + 1),
      (lowU ε k x j n₁ (α x) (β x) n + highU ε k x j n₂ (α x) (β x) n) ≤
        80 * (Cα * Cβ) * x * ((Real.log x) ^ (Lα + Lβ + 1) * lam k x) := by
    refine hbd.trans ?_
    have h0 : 0 ≤ (Cα * (Real.log x) ^ Lα) * (Cβ * (Real.log x) ^ Lβ) := by positivity
    refine (add_le_add (mul_le_mul_of_nonneg_left hs₁ h0)
      (mul_le_mul_of_nonneg_left hs₂ h0)).trans_eq ?_
    rw [pow_add, pow_add, pow_one]
    ring
  have hbdpart : (∑ q ∈ Icc (1 : ℕ) ⌊x ^ ϑ⌋₊, 2 / (q.totient : ℝ)) *
      (∑ j ∈ blocks ε k x, ∑ n ∈ range (⌊40 * x⌋₊ + 1),
        (lowU ε k x j n₁ (α x) (β x) n + highU ε k x j n₂ (α x) (β x) n)) ≤
        1280 * (Cα * Cβ) * x * (Real.log x) ^ (-A) := by
    have h0 : 0 ≤ 80 * (Cα * Cβ) * x * ((Real.log x) ^ (Lα + Lβ + 1) * lam k x) := by
      have := lam_pos (k := k) hlog
      positivity
    have hsum0 : 0 ≤ ∑ j ∈ blocks ε k x, ∑ n ∈ range (⌊40 * x⌋₊ + 1),
        (lowU ε k x j n₁ (α x) (β x) n + highU ε k x j n₂ (α x) (β x) n) := by
      have hnn : ∀ (j s t n : ℕ), 0 ≤ dirichletConv (blockSeq ε k x j (fun n => |α x n|))
          (cutSeq s t (β x)) n := by
        intro j s t n
        refine sum_nonneg fun e _ => mul_nonneg ?_ ?_
        · unfold blockSeq
          split_ifs
          · exact abs_nonneg _
          · exact le_rfl
        · unfold cutSeq
          split_ifs
          · exact hxβ0 _
          · exact le_rfl
      exact sum_nonneg fun j _ => sum_nonneg fun n _ => add_nonneg (hnn _ _ _ _) (hnn _ _ _ _)
    refine (mul_le_mul htot hmass hsum0 (by positivity)).trans ?_
    have h3 : (Real.log x) ^ (Lα + Lβ + 3) * lam k x ≤ (Real.log x) ^ (-A) := by
      have h4 : (Real.log x) ^ (Lα + Lβ + 3) * lam k x =
          (Real.log x) ^ (((Lα + Lβ + 3 : ℕ) : ℝ) - (k : ℝ)) := by
        unfold lam
        rw [Real.rpow_sub hlog0, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]
      rw [h4]
      refine Real.rpow_le_rpow_of_exponent_le hlog ?_
      have h5 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
      rw [hk]
      push_cast
      linarith
    calc 16 * (Real.log x) ^ 2 *
          (80 * (Cα * Cβ) * x * ((Real.log x) ^ (Lα + Lβ + 1) * lam k x))
        = 1280 * (Cα * Cβ) * x * ((Real.log x) ^ (Lα + Lβ + 3) * lam k x) := by
          rw [show Lα + Lβ + 3 = 2 + (Lα + Lβ + 1) by ring, pow_add _ 2]
          ring
      _ ≤ 1280 * (Cα * Cβ) * x * (Real.log x) ^ (-A) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hfin : 0 ≤ x * (Real.log x) ^ (-A) := mul_nonneg hx0.le hLA
  refine (add_le_add hmainpart hbdpart).trans ?_
  have e : (6 * (Cm + Cb) + 1280 * (Cα * Cβ) + 1) * x * (Real.log x) ^ (-A) =
      6 * (Cm + Cb) * x * (Real.log x) ^ (-A) + 1280 * (Cα * Cβ) * x * (Real.log x) ^ (-A) +
        x * (Real.log x) ^ (-A) := by ring
  rw [e]
  linarith

end GEHPrimeGaps
