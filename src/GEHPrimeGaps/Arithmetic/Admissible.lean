/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Primorial

/-!
# Admissible tuples and the `W`-trick parameters

Defines the Polymath8b `W`-trick parameters (eqs. (11)–(12))
* `sieveParamW x = ∏_{p ≤ ⌊log log log x⌋₊, p prime} p`,
* `sieveParamB x = (φ(W) / W) * log x`,

establishes their basic positivity, squarefreeness, divisibility, and elementary
size bounds (`W(x) ≤ (log log x)²` eventually via Chebyshev's primorial bound
`n# ≤ 4^n`), and proves the CRT lemma `exists_compatible_residue` yielding a
residue class `b (mod W)` with `gcd(b + h, W) = 1` for all `h ∈ H` whenever `H`
is admissible.
-/

@[expose] public section

open Filter Finset

/-- Any subset of an admissible tuple is admissible. -/
theorem IsAdmissibleTuple.subset {H H' : Finset ℕ} (hsub : H' ⊆ H) (hadm : IsAdmissibleTuple H) :
    IsAdmissibleTuple H' := by
  intro p hp
  exact lt_of_le_of_lt (card_le_card (image_subset_image hsub)) (hadm p hp)

namespace GEHPrimeGaps

/-- The standard admissible 3-tuple `{0, 2, 6}` (diameter `6`). -/
theorem admissible_zero_two_six : IsAdmissibleTuple ({0, 2, 6} : Finset ℕ) := by
  intro p hp
  by_cases h : p ≤ 3
  · have hp2 : 2 ≤ p := hp.two_le
    have hp23 : p = 2 ∨ p = 3 := by omega
    rcases hp23 with rfl | rfl <;> decide
  · have hle : (({0, 2, 6} : Finset ℕ).image (· % p)).card ≤ 3 :=
      card_image_le.trans (by decide)
    omega

/-- The `W`-trick modulus `W(x) = ∏_{p ≤ log log log x} p` (Polymath8b, eq. (11)). -/
noncomputable def sieveParamW (x : ℝ) : ℕ :=
  ∏ p ∈ (Icc 1 ⌊Real.log (Real.log (Real.log x))⌋₊).filter Nat.Prime, p

/-- The `W`-trick logarithmic scale `B(x) = (φ(W(x)) / W(x)) * log x` (Polymath8b, eq. (12)). -/
noncomputable def sieveParamB (x : ℝ) : ℝ :=
  ((sieveParamW x).totient : ℝ) / (sieveParamW x : ℝ) * Real.log x

lemma sieveParamW_eq_primorial (x : ℝ) :
    sieveParamW x = primorial ⌊Real.log (Real.log (Real.log x))⌋₊ := by
  unfold sieveParamW primorial
  congr 1
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hle, hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hlt⟩, hp⟩

/-- `sieveParamW x` is strictly positive for all `x : ℝ`. -/
lemma sieveParamW_pos (x : ℝ) : 0 < sieveParamW x := by
  unfold sieveParamW
  refine prod_pos ?_
  intro p hp
  exact (mem_filter.mp hp).2.pos

/-- A prime `p` divides `sieveParamW x` iff `p ≤ ⌊log log log x⌋₊`. -/
lemma prime_dvd_sieveParamW_iff (x : ℝ) {p : ℕ} (hp : p.Prime) :
    p ∣ sieveParamW x ↔ p ≤ ⌊Real.log (Real.log (Real.log x))⌋₊ := by
  unfold sieveParamW
  rw [hp.prime.dvd_finsetProd_iff]
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨q, ⟨⟨_, hqle⟩, hq⟩, hpq⟩
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    exact heq ▸ hqle
  · intro hple
    exact ⟨p, ⟨⟨hp.one_le, hple⟩, hp⟩, dvd_rfl⟩

/-- `sieveParamW x` is squarefree for all `x : ℝ`. -/
lemma sieveParamW_squarefree (x : ℝ) : Squarefree (sieveParamW x) := by
  unfold sieveParamW
  set S : Finset ℕ := (Icc 1 ⌊Real.log (Real.log (Real.log x))⌋₊).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  clear_value S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [prod_insert hps]
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (Nat.coprime_primes hp (hs q hq)).mpr hne
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, ih hs⟩

/-- `sieveParamB x` is strictly positive for all `x > 1`. -/
lemma sieveParamB_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < sieveParamB x := by
  unfold sieveParamB
  have hW : (0 : ℝ) < sieveParamW x := Nat.cast_pos.mpr (sieveParamW_pos x)
  have hφ : (0 : ℝ) < (sieveParamW x).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (sieveParamW_pos x))
  exact mul_pos (div_pos hφ hW) (Real.log_pos hx)

/-- `sieveParamB x` is eventually strictly positive as `x → ∞`. -/
lemma sieveParamB_pos_eventually : ∀ᶠ x in atTop, 0 < sieveParamB x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact sieveParamB_pos_of_one_lt hx

/-- Elementary bound `W(x) ≤ (log log x)²` for sufficiently large `x`,
using Chebyshev's primorial bound `n# ≤ 4^n` and `log 4 ≤ 2`. -/
lemma sieveParamW_le_log_log_sq_eventually :
    ∀ᶠ x in atTop, (sieveParamW x : ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hll : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop := hlog.comp hlog
  filter_upwards [hll.eventually_ge_atTop (1 : ℝ)] with x hx
  set u : ℝ := Real.log (Real.log x)
  have hu_pos : 0 < u := by linarith
  have hlu_nonneg : 0 ≤ Real.log u := Real.log_nonneg hx
  have h1 : (sieveParamW x : ℝ) ≤ (4 : ℝ) ^ ⌊Real.log u⌋₊ := by
    rw [sieveParamW_eq_primorial]
    exact_mod_cast primorial_le_four_pow ⌊Real.log u⌋₊
  have h2 : (4 : ℝ) ^ ⌊Real.log u⌋₊ ≤ (4 : ℝ) ^ (Real.log u) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlu_nonneg)
  have h3 : (4 : ℝ) ^ (Real.log u) = u ^ (Real.log 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.rpow_def_of_pos hu_pos, mul_comm]
  have hlog4 : Real.log 4 ≤ 2 := by
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = (2 : ℝ) * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
      _ = 2 := Real.log_exp 2
  have h4 : u ^ (Real.log 4) ≤ u ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by exact_mod_cast hlog4)
  exact h1.trans (h2.trans (h3.trans_le h4))

private lemma exists_avoid_prime {H : Finset ℕ} (hadm : IsAdmissibleTuple H)
    {p : ℕ} (hp : p.Prime) :
    ∃ b : ℕ, ∀ h ∈ H, ¬ p ∣ (b + h) := by
  have hsub : H.image (· % p) ⊆ range p := by
    intro r hr
    rcases mem_image.mp hr with ⟨h, _, rfl⟩
    exact mem_range.mpr (Nat.mod_lt h hp.pos)
  have hcard : (H.image (· % p)).card < (range p).card := by
    rw [card_range]
    exact hadm p hp
  have hne : (range p \ H.image (· % p)).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hsub]
    omega
  rcases hne with ⟨r, hr⟩
  have ⟨hr_range, hr_not⟩ := Finset.mem_sdiff.mp hr
  have hrlt : r < p := Finset.mem_range.mp hr_range
  refine ⟨p - r, ?_⟩
  intro h hh hdvd
  have hmod : (p - r + h) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmod' : h % p = r := by
    have h1 : (p - r + h % p) % p = 0 := by
      have : (p - r + h) % p = (p - r + h % p) % p := by
        rw [Nat.add_mod, Nat.add_mod (p - r) (h % p), Nat.mod_mod]
      rw [← this, hmod]
    have hhlt : h % p < p := Nat.mod_lt h hp.pos
    rcases Nat.lt_or_ge (p - r + h % p) p with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h1
      omega
    · have hsub : (p - r + h % p) % p = p - r + h % p - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
  apply hr_not
  exact mem_image.mpr ⟨h, hh, hmod'⟩

private lemma exists_avoid_primes {H : Finset ℕ} (hadm : IsAdmissibleTuple H)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ b : ℕ, ∀ p ∈ S, ∀ h ∈ H, ¬ p ∣ (b + h) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rcases ih hs with ⟨b₁, hb₁⟩
    rcases exists_avoid_prime hadm hp with ⟨b₂, hb₂⟩
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (Nat.coprime_primes hp (hs q hq)).mpr hne
    let k := Nat.chineseRemainder hcop b₂ b₁
    refine ⟨k.val, ?_⟩
    intro q hq h hh
    rcases mem_insert.mp hq with rfl | hqs
    · intro hdvd
      have hmod : k.val ≡ b₂ [MOD q] := k.property.1
      have hmod' : k.val + h ≡ b₂ + h [MOD q] := hmod.add_right h
      exact hb₂ h hh ((hmod'.dvd_iff (dvd_refl q)).mp hdvd)
    · intro hdvd
      have hmodM : k.val ≡ b₁ [MOD ∏ r ∈ s, r] := k.property.2
      have hqM : q ∣ ∏ r ∈ s, r := dvd_prod_of_mem id hqs
      have hmod : k.val ≡ b₁ [MOD q] := Nat.ModEq.of_dvd hqM hmodM
      have hmod' : k.val + h ≡ b₁ + h [MOD q] := hmod.add_right h
      exact hb₁ q hqs h hh ((hmod'.dvd_iff (dvd_refl q)).mp hdvd)

/-- CRT compatibility lemma: for any admissible tuple `H` and any `x : ℝ`, there exists
`b : ℕ` such that `gcd(b + h, W(x)) = 1` for all `h ∈ H`. -/
theorem exists_compatible_residue {H : Finset ℕ} (hadm : IsAdmissibleTuple H) (x : ℝ) :
    ∃ b : ℕ, ∀ h ∈ H, Nat.Coprime (b + h) (sieveParamW x) := by
  set S : Finset ℕ := (Icc 1 ⌊Real.log (Real.log (Real.log x))⌋₊).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  rcases exists_avoid_primes hadm S hS with ⟨b, hb⟩
  refine ⟨b, fun h hh => ?_⟩
  by_contra hncop
  rcases Nat.exists_prime_and_dvd (show (b + h).gcd (sieveParamW x) ≠ 1 from hncop) with
    ⟨p, hp, hpdvd⟩
  have hpb : p ∣ b + h := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hpW : p ∣ sieveParamW x := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hple : p ≤ ⌊Real.log (Real.log (Real.log x))⌋₊ := (prime_dvd_sieveParamW_iff x hp).mp hpW
  have hpS : p ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hple⟩, hp⟩
  exact hb p hpS h hh hpb

end GEHPrimeGaps
