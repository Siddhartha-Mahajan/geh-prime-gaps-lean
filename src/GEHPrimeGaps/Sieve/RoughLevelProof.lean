/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces2
public import GEHPrimeGaps.Arithmetic.DivisorBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Polymath8b (63): the level of distribution of `λ_F λ_G` on rough numbers

`roughLevel_of_cutoff` proves `RoughLevel ϑ` from the windowed form of `GEH` (`GEHCutoff`), the
uniform form of `EH` for `θ` (`ThetaLevelU`) and the Siegel–Walfisz theorem.

## The argument

Fix `A ≥ 1` and let `δ = (log x) ^ (-(A + 3))`. Integers are cut into the blocks
`{n : ⌊log n / δ⌋ = j}`. On integers in `[x + h, 2x + h]` whose least prime factor exceeds
`x ^ ε`, the weight `λ_F λ_G` is bounded, and `roughWindow` is the sum of four terms:

* `primePart`: on primes it is `F 0 * G 0`, approximated on the `j`-th block by
  `θ(n) / (j δ)`; this is handled by `ThetaLevelU`;
* `mainPart`: on composite `n = m p`, `p` the largest prime factor, when no two prime factors of
  `n` lie in one block, it is approximated by `∑_j (α_j ⋆ β_j)(n)`; this is handled by
  `GEHCutoff`, applied to the block with the largest discrepancy;
* `badPart`: the integers with two prime factors in one block; they are majorised by a second
  family of convolutions, again handled by `GEHCutoff`, whose total mass is small;
* `errPart`: the rest, which is `O(δ)` pointwise.
-/

@[expose] public section

open Filter Finset Topology

namespace GEHPrimeGaps

open Sieve

namespace RoughProof

/-! ### 1. The level sum and its algebra -/

/-- The largest discrepancy of `g` over reduced residue classes modulo `q`. -/
noncomputable def discSup (g : ℕ → ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |discrepancy g q a.val.val|

/-- `∑_{q ≤ Q} sup_a |Δ(g; a (q))|`. -/
noncomputable def levelSum (Q : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, discSup g q

lemma discSup_nonneg (g : ℕ → ℝ) (q : ℕ) : 0 ≤ discSup g q :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma levelSum_nonneg (Q : ℕ) (g : ℕ → ℝ) : 0 ≤ levelSum Q g :=
  sum_nonneg fun q _ => discSup_nonneg g q

lemma discSup_le {g : ℕ → ℝ} {q : ℕ} {B : ℝ}
    (h : ∀ a : ℕ, a.Coprime q → |discrepancy g q a| ≤ B) : discSup g q ≤ B := by
  unfold discSup
  exact ciSup_le fun a => h _ (ZMod.val_coe_unit_coprime a)

lemma le_discSup (g : ℕ → ℝ) {q a : ℕ} (_hq : 1 ≤ q) (ha : a.Coprime q) :
    |discrepancy g q a| ≤ discSup g q := by
  haveI : NeZero q := ⟨by omega⟩
  have hbdd : BddAbove (Set.range fun b : (ZMod q)ˣ => |discrepancy g q b.val.val|) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have key := le_ciSup hbdd (ZMod.unitOfCoprime a ha)
  have hval : ((ZMod.unitOfCoprime a ha : (ZMod q)ˣ) : ZMod q).val = a % q := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  have hmod : discrepancy g q (a % q) = discrepancy g q a := by
    unfold discrepancy
    rw [Nat.mod_mod]
  rw [hval, hmod] at key
  exact key

lemma discSup_add_le {f g : ℕ → ℝ} {S : Finset ℕ}
    (hf : ∀ n, f n ≠ 0 → n ∈ S) (hg : ∀ n, g n ≠ 0 → n ∈ S) {q : ℕ} (hq : 1 ≤ q) :
    discSup (fun n => f n + g n) q ≤ discSup f q + discSup g q := by
  refine discSup_le fun a ha => ?_
  rw [discrepancy_add hf hg]
  exact (abs_add_le _ _).trans (add_le_add (le_discSup f hq ha) (le_discSup g hq ha))

lemma discSup_smul_le (c : ℝ) (g : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    discSup (fun n => c * g n) q ≤ |c| * discSup g q := by
  refine discSup_le fun a ha => ?_
  rw [discrepancy_smul, abs_mul]
  exact mul_le_mul_of_nonneg_left (le_discSup g hq ha) (abs_nonneg _)

lemma discSup_sum_le {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ) (S : Finset ℕ)
    (hf : ∀ i ∈ I, ∀ n, f i n ≠ 0 → n ∈ S) {q : ℕ} (hq : 1 ≤ q) :
    discSup (fun n => ∑ i ∈ I, f i n) q ≤ ∑ i ∈ I, discSup (f i) q := by
  refine discSup_le fun a ha => ?_
  rw [discrepancy_sum I f S hf]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => le_discSup (f i) hq ha)

lemma levelSum_add_le {f g : ℕ → ℝ} {S : Finset ℕ}
    (hf : ∀ n, f n ≠ 0 → n ∈ S) (hg : ∀ n, g n ≠ 0 → n ∈ S) (Q : ℕ) :
    levelSum Q (fun n => f n + g n) ≤ levelSum Q f + levelSum Q g := by
  unfold levelSum
  rw [← sum_add_distrib]
  exact sum_le_sum fun q hq => discSup_add_le hf hg (mem_Icc.mp hq).1

lemma levelSum_smul_le (c : ℝ) (g : ℕ → ℝ) (Q : ℕ) :
    levelSum Q (fun n => c * g n) ≤ |c| * levelSum Q g := by
  unfold levelSum
  rw [mul_sum]
  exact sum_le_sum fun q hq => discSup_smul_le c g (mem_Icc.mp hq).1

lemma levelSum_sum_le {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ) (S : Finset ℕ)
    (hf : ∀ i ∈ I, ∀ n, f i n ≠ 0 → n ∈ S) (Q : ℕ) :
    levelSum Q (fun n => ∑ i ∈ I, f i n) ≤ ∑ i ∈ I, levelSum Q (f i) := by
  unfold levelSum
  rw [sum_comm]
  exact sum_le_sum fun q hq => discSup_sum_le I f S hf (mem_Icc.mp hq).1

lemma sum_one_div_totient_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log Q) ^ 2 := by
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      (1 : ℝ) / (q.totient : ℝ) ≤ (2 * (1 + Real.log Q)) * (1 / (q : ℝ)) := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have h1 := nat_div_totient_le hq1
    have h2 : Real.log q ≤ Real.log Q := Real.log_le_log hqpos (by exact_mod_cast hqQ)
    have h3 : (q : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log Q) := h1.trans (by linarith)
    have h4 : (1 : ℝ) / (q.totient : ℝ) = ((q : ℝ) / (q.totient : ℝ)) * (1 / (q : ℝ)) := by
      field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  calc ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, (2 * (1 + Real.log Q)) * (1 / (q : ℝ)) := sum_le_sum hterm
    _ = (2 * (1 + Real.log Q)) * ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) := by rw [mul_sum]
    _ ≤ (2 * (1 + Real.log Q)) * (1 + Real.log Q) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le hQ) (by positivity)
    _ = 2 * (1 + Real.log Q) ^ 2 := by ring

/-- A pointwise small error has a small level sum. -/
lemma levelSum_pointwise {g : ℕ → ℝ} {N Q : ℕ} {η x : ℝ} (hQ : 1 ≤ Q) (hQx : (Q : ℝ) ≤ x)
    (hNx : (N : ℝ) ≤ 3 * x) (hlx : 1 ≤ Real.log x) (hx1 : 1 ≤ x)
    (hsupp : ∀ n, g n ≠ 0 → 1 ≤ n ∧ n ≤ N) (hbound : ∀ n, |g n| ≤ η) :
    levelSum Q g ≤ η * (31 * x * (Real.log x) ^ 2) := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hbound 0)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlogQ : Real.log Q ≤ Real.log x := Real.log_le_log hQpos hQx
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h1 : levelSum Q g ≤ ∑ q ∈ Finset.Icc 1 Q,
      η * ((N : ℝ) * (1 / (q : ℝ)) + 1 + (N : ℝ) * (1 / (q.totient : ℝ))) := by
    refine sum_le_sum fun q hq => discSup_le fun a _ => ?_
    have := discrepancy_trivial_bound (a := a) (mem_Icc.mp hq).1 hsupp hbound
    refine this.trans (le_of_eq ?_)
    ring
  have h2 : ∑ q ∈ Finset.Icc 1 Q,
      η * ((N : ℝ) * (1 / (q : ℝ)) + 1 + (N : ℝ) * (1 / (q.totient : ℝ))) =
      η * ((N : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) + (Q : ℝ) +
        (N : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ))) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
      Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
  refine h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left ?_ hη))
  have h3 := harmonic_sum_le hQ
  have h4 := sum_one_div_totient_le hQ
  have h5 : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ 2 * Real.log x := h3.trans (by linarith)
  have h6 : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤ 8 * (Real.log x) ^ 2 := by
    refine h4.trans ?_
    have h7 : 1 + Real.log Q ≤ 2 * Real.log x := by linarith
    have h8 := pow_le_pow_left₀ (by linarith) h7 2
    nlinarith
  have hlx2 : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h9 : (N : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) ≤ 3 * x * (2 * Real.log x) :=
    mul_le_mul hNx h5 (sum_nonneg fun _ _ => by positivity) (by linarith)
  have h10 : (N : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) ≤
      3 * x * (8 * (Real.log x) ^ 2) :=
    mul_le_mul hNx h6 (sum_nonneg fun _ _ => by positivity) (by linarith)
  have h11 : (Q : ℝ) ≤ x * (Real.log x) ^ 2 :=
    hQx.trans (le_mul_of_one_le_right hx0 (one_le_pow₀ hlx))
  have h12 : x * Real.log x ≤ x * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_left hlx2 hx0
  linarith

/-! ### 2. Parameters -/

/-- The conditions on `x` used by the pointwise lemmas. `δ` is the logarithmic width of a
block. -/
structure Big (ε δ : ℝ) (h : ℕ) (x : ℝ) : Prop where
  hx : 4 ≤ x
  hh : (h : ℝ) ≤ x
  hz : 3 ≤ x ^ (ε / 2)
  hlog : 2 ≤ ε * Real.log x
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1
  hδz : 3 ≤ δ * x ^ ε

lemma one_le_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_three
  linarith

lemma eventually_log_rpow_le (r : ℝ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ x in atTop, (Real.log x) ^ r ≤ c * x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).def hc
  filter_upwards [h, eventually_ge_atTop (4 : ℝ)] with x hx h4
  have h1 : 0 ≤ Real.log x := le_trans zero_le_one (one_le_log_of_four_le h4)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h1 _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  exact hx

lemma eventually_le_rpow {s : ℝ} (hs : 0 < s) (c : ℝ) : ∀ᶠ x : ℝ in atTop, c ≤ x ^ s :=
  (tendsto_rpow_atTop hs).eventually_ge_atTop c

lemma eventually_le_mul_log {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, c ≤ s * Real.log x :=
  (Real.tendsto_log_atTop.const_mul_atTop hs).eventually_ge_atTop c

lemma eventually_big {ε : ℝ} (hε : 0 < ε) (h : ℕ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∀ᶠ x in atTop, Big ε ((Real.log x) ^ (-A₀)) h x := by
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (h : ℝ),
    eventually_le_rpow (half_pos hε) 3, eventually_le_mul_log hε 2,
    eventually_log_rpow_le A₀ hε (show (0 : ℝ) < 1 / 3 by norm_num)] with x h4 hh hz hlog hA
  have hl1 : 1 ≤ Real.log x := one_le_log_of_four_le h4
  have hl0 : 0 < Real.log x := by linarith
  have hpos : 0 < (Real.log x) ^ A₀ := Real.rpow_pos_of_pos hl0 _
  refine ⟨h4, hh, hz, hlog, Real.rpow_pos_of_pos hl0 _, ?_, ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hl1 (by linarith)
  · rw [Real.rpow_neg hl0.le, ← div_eq_inv_mul, le_div_iff₀ hpos]
    linarith

/-! ### 3. Blocks -/

/-- The index of the block containing `n`: blocks are `[exp (j δ), exp ((j + 1) δ))`. -/
noncomputable def block (δ : ℝ) (n : ℕ) : ℕ := ⌊Real.log (n : ℝ) / δ⌋₊

/-- The blocks which meet `[x ^ ε, 4 x]`. -/
noncomputable def Jset (ε δ x : ℝ) : Finset ℕ :=
  Finset.Icc ⌊ε * Real.log x / δ⌋₊ ⌊Real.log (4 * x) / δ⌋₊

lemma block_mono {δ : ℝ} (hδ : 0 < δ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    block δ m ≤ block δ n := by
  unfold block
  refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hδ.le)
  exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

lemma block_eq_iff {δ : ℝ} (hδ : 0 < δ) {n j : ℕ} (hn : 1 ≤ n) :
    block δ n = j ↔ (j : ℝ) * δ ≤ Real.log n ∧ Real.log n < ((j : ℝ) + 1) * δ := by
  unfold block
  have h0 : 0 ≤ Real.log (n : ℝ) / δ :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hδ.le
  rw [Nat.floor_eq_iff h0, le_div_iff₀ hδ, div_lt_iff₀ hδ]

lemma block_eq_iff_ceil {δ : ℝ} (hδ : 0 < δ) {n j : ℕ} (hn : 1 ≤ n) :
    block δ n = j ↔
      ⌈Real.exp ((j : ℝ) * δ)⌉₊ ≤ n ∧ n < ⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [block_eq_iff hδ hn, Nat.ceil_le, Nat.lt_ceil, Real.le_log_iff_exp_le hnpos,
    Real.log_lt_iff_lt_exp hnpos]

lemma log_x_ge {ε δ x : ℝ} {h : ℕ} (hB : Big ε δ h x) : 1 ≤ Real.log x :=
  one_le_log_of_four_le hB.hx

lemma log_four_mul_le {ε δ x : ℝ} {h : ℕ} (hB : Big ε δ h x) :
    Real.log (4 * x) ≤ 2 * Real.log x := by
  have hx := hB.hx
  rw [Real.log_mul (by norm_num) (by linarith)]
  have : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  linarith

lemma one_le_mul_of_mem_Jset {ε δ x : ℝ} {h j : ℕ} (hB : Big ε δ h x) (hj : j ∈ Jset ε δ x) :
    1 ≤ (j : ℝ) * δ := by
  have hδ := hB.hδ0
  have h1 : ⌊ε * Real.log x / δ⌋₊ ≤ j := (mem_Icc.mp hj).1
  have h2 := Nat.lt_floor_add_one (ε * Real.log x / δ)
  have h3 : ε * Real.log x / δ < (j : ℝ) + 1 := by
    refine h2.trans_le ?_
    have : (⌊ε * Real.log x / δ⌋₊ : ℝ) ≤ (j : ℝ) := by exact_mod_cast h1
    linarith
  rw [div_lt_iff₀ hδ] at h3
  have h4 := hB.hlog
  have h5 := hB.hδ1
  linarith

lemma mul_le_of_mem_Jset {ε δ x : ℝ} {h j : ℕ} (hB : Big ε δ h x) (hj : j ∈ Jset ε δ x) :
    (j : ℝ) * δ ≤ Real.log (4 * x) := by
  have hδ := hB.hδ0
  have hx := hB.hx
  have h1 : j ≤ ⌊Real.log (4 * x) / δ⌋₊ := (mem_Icc.mp hj).2
  have h0 : 0 ≤ Real.log (4 * x) / δ := div_nonneg (Real.log_nonneg (by linarith)) hδ.le
  have h2 : (j : ℝ) ≤ Real.log (4 * x) / δ :=
    le_trans (by exact_mod_cast h1) (Nat.floor_le h0)
  rwa [le_div_iff₀ hδ] at h2

lemma one_le_of_mem_Jset {ε δ x : ℝ} {h j : ℕ} (hB : Big ε δ h x) (hj : j ∈ Jset ε δ x) :
    1 ≤ j := by
  have h1 := one_le_mul_of_mem_Jset hB hj
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simp at h1; linarith
  · exact h0

lemma card_Jset_le {ε δ x : ℝ} {h : ℕ} (hB : Big ε δ h x) :
    ((Jset ε δ x).card : ℝ) ≤ 3 * Real.log x / δ := by
  have hδ := hB.hδ0
  have hx := hB.hx
  have hl := log_x_ge hB
  have h0 : 0 ≤ Real.log (4 * x) / δ := div_nonneg (Real.log_nonneg (by linarith)) hδ.le
  have h1 : (Jset ε δ x).card ≤ ⌊Real.log (4 * x) / δ⌋₊ + 1 := by
    unfold Jset
    rw [Nat.card_Icc]
    omega
  have h2 : ((Jset ε δ x).card : ℝ) ≤ Real.log (4 * x) / δ + 1 := by
    have : ((Jset ε δ x).card : ℝ) ≤ (⌊Real.log (4 * x) / δ⌋₊ : ℝ) + 1 := by
      exact_mod_cast h1
    linarith [Nat.floor_le h0]
  refine h2.trans ?_
  have h3 : Real.log (4 * x) / δ ≤ 2 * Real.log x / δ :=
    div_le_div_of_nonneg_right (log_four_mul_le hB) hδ.le
  have h4 : 1 ≤ Real.log x / δ := by
    rw [le_div_iff₀ hδ]
    have := hB.hδ1
    linarith
  have h5 : 3 * Real.log x / δ = 2 * Real.log x / δ + Real.log x / δ := by ring
  linarith

lemma block_mem_Jset {ε δ x : ℝ} {h n : ℕ} (hB : Big ε δ h x) (hn : x ^ ε ≤ (n : ℝ))
    (hn4 : (n : ℝ) ≤ 4 * x) : block δ n ∈ Jset ε δ x := by
  have hδ := hB.hδ0
  have hx : (0 : ℝ) < x := by have := hB.hx; linarith
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx _
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hxe hn
  unfold Jset block
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hδ.le)
    rw [← Real.log_rpow hx]
    exact Real.log_le_log hxe hn
  · exact Nat.floor_le_floor (div_le_div_of_nonneg_right (Real.log_le_log hnpos hn4) hδ.le)

/-! ### 4. Facts on smooth weights -/

lemma exists_bound_lipschitz {F : ℝ → ℝ} (hF : IsTestFn F) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ t, |F t| ≤ M) ∧ ∀ s t, |F s - F t| ≤ L * |s - t| := by
  obtain ⟨hsm, hcs, _⟩ := hF
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hsm.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hsm (by simp)
  refine ⟨M, L, (norm_nonneg _).trans (hM 0), L.2, fun t => ?_, fun s t => ?_⟩
  · simpa [Real.norm_eq_abs] using hM t
  · simpa [Real.dist_eq] using hL.dist_le_mul s t

lemma card_divisors_le_two_pow (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    have hp : n.minFac.Prime := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hm
      exact hn hm
    have hmn : m < n := by
      have h2 := hp.two_le
      have h3 : 2 * m ≤ n.minFac * m := Nat.mul_le_mul_right m h2
      omega
    have hlen : n.primeFactorsList.length = m.primeFactorsList.length + 1 := by
      have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hm0
      rw [← hm] at hperm
      rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp]
      simp [add_comm]
    have hτp : n.minFac.divisors.card = 2 := by
      rw [hp.divisors, card_pair hp.ne_one.symm]
    have h4 := card_divisors_mul_le n.minFac m
    rw [← hm, hτp] at h4
    rw [hlen, pow_succ']
    exact h4.trans (Nat.mul_le_mul_left 2 (ih m hmn hm0))

lemma pow_length_le_prod {z : ℝ} (hz : 0 ≤ z) (l : List ℕ) (hl : ∀ p ∈ l, z ≤ (p : ℝ)) :
    z ^ l.length ≤ (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
    exact mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (List.mem_cons_of_mem _ hp))
      (pow_nonneg hz _) (Nat.cast_nonneg _)

/-- A rough number up to `3 x` has boundedly many prime factors. -/
lemma length_primeFactorsList_le {ε δ x : ℝ} {h n : ℕ} (hB : Big ε δ h x) (hε : 0 < ε)
    (hn : n ≠ 0) (hrough : x ^ ε < (n.minFac : ℝ)) (hn3 : (n : ℝ) ≤ 3 * x) :
    n.primeFactorsList.length ≤ ⌊2 / ε⌋₊ := by
  have hx4 := hB.hx
  have hx : (0 : ℝ) < x := by linarith
  have hxe : 0 ≤ x ^ ε := Real.rpow_nonneg hx.le _
  have hl : ∀ p ∈ n.primeFactorsList, x ^ ε ≤ (p : ℝ) := by
    intro p hp
    have h1 := Nat.prime_of_mem_primeFactorsList hp
    have h2 := Nat.dvd_of_mem_primeFactorsList hp
    have h3 : n.minFac ≤ p := Nat.minFac_le_of_dvd h1.two_le h2
    exact hrough.le.trans (by exact_mod_cast h3)
  have h1 := pow_length_le_prod hxe n.primeFactorsList hl
  rw [Nat.prod_primeFactorsList hn] at h1
  have h2 : (x ^ ε) ^ n.primeFactorsList.length ≤ 3 * x := h1.trans hn3
  have h3 := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos hx _) _) h2
  rw [Real.log_pow, Real.log_rpow hx, Real.log_mul (by norm_num) (by linarith)] at h3
  have h4 : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hl1 := log_x_ge hB
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hε]
  have h5 : (n.primeFactorsList.length : ℝ) * ε * Real.log x ≤ 2 * Real.log x := by
    have e : (n.primeFactorsList.length : ℝ) * ε * Real.log x =
        (n.primeFactorsList.length : ℝ) * (ε * Real.log x) := by ring
    rw [e]; linarith
  exact le_of_mul_le_mul_right h5 (by linarith)

/-- The bound for the number of divisors of a rough number. -/
noncomputable def tauBound (ε : ℝ) : ℝ := (2 : ℝ) ^ ⌊2 / ε⌋₊

lemma one_le_tauBound (ε : ℝ) : 1 ≤ tauBound ε := one_le_pow₀ (by norm_num)

lemma card_divisors_le_tauBound {ε δ x : ℝ} {h n : ℕ} (hB : Big ε δ h x) (hε : 0 < ε)
    (hn : n ≠ 0) (hrough : x ^ ε < (n.minFac : ℝ)) (hn3 : (n : ℝ) ≤ 3 * x) :
    (n.divisors.card : ℝ) ≤ tauBound ε := by
  have h1 := card_divisors_le_two_pow n hn
  have h2 := length_primeFactorsList_le hB hε hn hrough hn3
  have h3 : n.divisors.card ≤ 2 ^ ⌊2 / ε⌋₊ := h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  unfold tauBound
  exact_mod_cast h3

/-- `∑_{d ∣ m} μ(d) (F(log_x d) - F(log_x d + t))`. -/
noncomputable def psiF (F : ℝ → ℝ) (x : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * (F (logBase x d) - F (logBase x d + t))

lemma abs_moebius_real_le (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

lemma abs_psiF_le {F : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |F t| ≤ M) (x : ℝ) (m : ℕ) (t : ℝ) :
    |psiF F x m t| ≤ 2 * M * (m.divisors.card : ℝ) := by
  unfold psiF
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ d ∈ m.divisors,
      |(ArithmeticFunction.moebius d : ℝ) * (F (logBase x d) - F (logBase x d + t))| ≤ 2 * M := by
    intro d _
    rw [abs_mul]
    have h1 := (abs_sub (F (logBase x d)) (F (logBase x d + t))).trans
      (add_le_add (hM _) (hM _))
    have h2 := mul_le_mul (abs_moebius_real_le d) h1 (abs_nonneg _) zero_le_one
    linarith
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]

lemma abs_psiF_sub_le {F : ℝ → ℝ} {L : ℝ} (hL : ∀ s t, |F s - F t| ≤ L * |s - t|)
    (x : ℝ) (m : ℕ) (t t' : ℝ) :
    |psiF F x m t - psiF F x m t'| ≤ L * |t - t'| * (m.divisors.card : ℝ) := by
  unfold psiF
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ d ∈ m.divisors,
      |(ArithmeticFunction.moebius d : ℝ) * (F (logBase x d) - F (logBase x d + t)) -
        (ArithmeticFunction.moebius d : ℝ) * (F (logBase x d) - F (logBase x d + t'))| ≤
        L * |t - t'| := by
    intro d _
    have e : (ArithmeticFunction.moebius d : ℝ) * (F (logBase x d) - F (logBase x d + t)) -
        (ArithmeticFunction.moebius d : ℝ) * (F (logBase x d) - F (logBase x d + t')) =
        (ArithmeticFunction.moebius d : ℝ) * (F (logBase x d + t') - F (logBase x d + t)) := by
      ring
    rw [e, abs_mul]
    have h1 := hL (logBase x d + t') (logBase x d + t)
    have e2 : |logBase x d + t' - (logBase x d + t)| = |t - t'| := by
      rw [abs_sub_comm]
      congr 1
      ring
    rw [e2] at h1
    have h2 := mul_le_mul (abs_moebius_real_le d) h1 (abs_nonneg _) zero_le_one
    linarith
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]

lemma divisors_mul_prime_of_not_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (m * p).divisors = m.divisors ∪ m.divisors.image (fun d => d * p) := by
  have hmp : m * p ≠ 0 := mul_ne_zero hm hp.ne_zero
  ext d
  simp only [Nat.mem_divisors, mem_union, mem_image, hmp, hm, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro hdvd
    by_cases hpd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpd
      right
      rw [mul_comm m p] at hdvd
      exact ⟨e, (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd, mul_comm e p⟩
    · left
      exact Nat.Coprime.dvd_of_dvd_mul_right ((hp.coprime_iff_not_dvd).mpr hpd).symm hdvd
  · rintro (hdvd | ⟨e, he, rfl⟩)
    · exact hdvd.trans (dvd_mul_right m p)
    · exact mul_dvd_mul_right he p

/-- The weight of `m p`, with `p` a prime not dividing `m`. -/
lemma smoothWeight_mul_prime (F : ℝ → ℝ) (x : ℝ) {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hpm : ¬ p ∣ m) : smoothWeight F x (m * p) = psiF F x m (logBase x p) := by
  unfold smoothWeight psiF
  rw [divisors_mul_prime_of_not_dvd hp hm, sum_union, sum_image, ← sum_add_distrib]
  · refine sum_congr rfl fun d hd => ?_
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hcop : Nat.Coprime d p :=
      ((hp.coprime_iff_not_dvd).mpr fun h => hpm (h.trans hdm)).symm
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, logBase_mul hd0 hp.ne_zero]
    push_cast
    ring
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hp.pos hab
  · rw [disjoint_left]
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := mem_image.mp hd'
    exact hpm ((dvd_mul_left p e).trans (Nat.dvd_of_mem_divisors hd))

/-! ### 5. The sequences -/

/-- No two prime factors of `n`, counted with multiplicity, lie in one block. -/
def Distinct (δ : ℝ) (n : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p * q ∣ n → block δ p ≠ block δ q

/-- `α_j(m)`, the factor carrying all prime factors but the largest. -/
noncomputable def alphaW (F G : ℝ → ℝ) (ε δ x : ℝ) (j m : ℕ) : ℝ :=
  open Classical in
  if 1 < m ∧ x ^ ε < (m.minFac : ℝ) ∧ (∀ p : ℕ, p.Prime → p ∣ m → block δ p < j) ∧
      Distinct δ m ∧ (m : ℝ) ≤ x ^ (1 - ε / 2) then
    psiF F x m ((j : ℝ) * δ / Real.log x) * psiF G x m ((j : ℝ) * δ / Real.log x) /
      ((j : ℝ) * δ)
  else 0

/-- `β_j(p)`: the weight `θ` on the `j`-th block. -/
noncomputable def betaW (δ : ℝ) (j m : ℕ) : ℝ :=
  if block δ m = j then chebyshevTheta m else 0

/-- `α'_j(e)`: the number of primes of the `j`-th block dividing `e`. -/
noncomputable def alphaB (ε δ x : ℝ) (j e : ℕ) : ℝ :=
  if 1 < e ∧ x ^ ε < (e.minFac : ℝ) ∧ (e : ℝ) ≤ x ^ (1 - ε / 2) then
    ((e.primeFactors.filter (fun p => block δ p = j)).card : ℝ)
  else 0

/-- The restriction to the window `[x + h, 2x + h]`. -/
noncomputable def cutW (h : ℕ) (x : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ) then g n else 0

lemma betaW_ne_zero {δ : ℝ} {j m : ℕ} (hne : betaW δ j m ≠ 0) :
    m.Prime ∧ block δ m = j := by
  unfold betaW chebyshevTheta at hne
  split_ifs at hne with h1 h2
  · exact ⟨h2, h1⟩
  · exact absurd rfl hne
  · exact absurd rfl hne

lemma betaW_nonneg (δ : ℝ) (j m : ℕ) : 0 ≤ betaW δ j m := by
  unfold betaW
  split_ifs
  · exact chebyshevTheta_nonneg m
  · exact le_rfl

lemma alphaB_nonneg (ε δ x : ℝ) (j e : ℕ) : 0 ≤ alphaB ε δ x j e := by
  unfold alphaB
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Where a term of `α_j ⋆ β_j` does not vanish, `n / d` is the largest prime factor of `n`. -/
lemma of_conv_term_ne_zero {F G : ℝ → ℝ} {ε δ x : ℝ} {j n d : ℕ} (hδ : 0 < δ)
    (hd : d ∈ n.divisors) (hne : alphaW F G ε δ x j d * betaW δ j (n / d) ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ n = d * p ∧ p = n / d ∧ j = block δ p ∧ ¬ n.Prime ∧ Distinct δ n ∧
      x ^ ε < (n.minFac : ℝ) ∧ (∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) := by
  have hα : alphaW F G ε δ x j d ≠ 0 := left_ne_zero_of_mul hne
  have hβ : betaW δ j (n / d) ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨hp, hpj⟩ := betaW_ne_zero hβ
  set p := n / d with hpdef
  have hnd : n = d * p := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  unfold alphaW at hα
  split_ifs at hα with hc
  swap
  · exact absurd rfl hα
  obtain ⟨hd1, hrough, hblk, hdist, _⟩ := hc
  -- every prime factor of `d` is smaller than `p`
  have hlt : ∀ q : ℕ, q.Prime → q ∣ d → q < p := by
    intro q hq hqd
    by_contra hcon
    have h1 : block δ p ≤ block δ q := block_mono hδ hp.one_le (not_lt.mp hcon)
    have h2 := hblk q hq hqd
    omega
  have hqn : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ d ∨ q = p := by
    intro q hq hqn
    rw [hnd] at hqn
    rcases (Nat.Prime.dvd_mul hq).mp hqn with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hp).mp h1)
  have hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p := by
    intro q hq hq'
    rcases hqn q hq hq' with h1 | h1
    · exact (hlt q hq h1).le
    · exact h1.le
  have hd0 : d ≠ 0 := by omega
  have hnprime : ¬ n.Prime := by
    rw [hnd]
    exact Nat.not_prime_mul (by omega) hp.ne_one
  have hDist : Distinct δ n := by
    intro a b ha hb hab heq
    rw [hnd] at hab
    by_cases hap : a = p
    · have hbd : b ∣ d := by
        rw [hap, mul_comm d p] at hab
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hab
      have := hblk b hb hbd
      rw [hap] at heq
      omega
    by_cases hbp : b = p
    · have had : a ∣ d := by
        rw [hbp] at hab
        exact (mul_dvd_mul_iff_right hp.ne_zero).mp hab
      have := hblk a ha had
      rw [hbp] at heq
      omega
    have hcop : Nat.Coprime (a * b) p :=
      Nat.Coprime.mul_left ((Nat.coprime_primes ha hp).mpr hap)
        ((Nat.coprime_primes hb hp).mpr hbp)
    exact hdist a b ha hb (Nat.Coprime.dvd_of_dvd_mul_right hcop hab) heq
  have hrn : x ^ ε < (n.minFac : ℝ) := by
    have hn1 : n ≠ 1 := by
      rw [hnd]
      intro h1
      exact hp.ne_one (Nat.eq_one_of_mul_eq_one_left h1)
    have hmf : n.minFac.Prime := Nat.minFac_prime hn1
    have hdmf : d.minFac.Prime := Nat.minFac_prime (by omega)
    rcases hqn _ hmf (Nat.minFac_dvd n) with h1 | h1
    · have h2 : d.minFac ≤ n.minFac := Nat.minFac_le_of_dvd hmf.two_le h1
      exact hrough.trans_le (by exact_mod_cast h2)
    · have h2 : d.minFac ≤ n.minFac := by
        rw [h1]
        exact (hlt _ hdmf (Nat.minFac_dvd d)).le
      exact hrough.trans_le (by exact_mod_cast h2)
  exact ⟨p, hp, hnd, rfl, hpj.symm, hnprime, hDist, hrn, hmax⟩

lemma conv_eq_zero {F G : ℝ → ℝ} {ε δ x : ℝ} {j n : ℕ} (hδ : 0 < δ)
    (hn : n.Prime ∨ ¬ Distinct δ n ∨ ¬ x ^ ε < (n.minFac : ℝ)) :
    dirichletConv (alphaW F G ε δ x j) (betaW δ j) n = 0 := by
  unfold dirichletConv
  refine sum_eq_zero fun d hd => ?_
  by_contra hne
  obtain ⟨_, _, _, _, _, h1, h2, h3, _⟩ := of_conv_term_ne_zero hδ hd hne
  rcases hn with h | h | h
  · exact h1 h
  · exact h h2
  · exact h h3

/-! ### 6. The pointwise decomposition -/

/-- The part of `roughWindow` carried by the primes. -/
noncomputable def primePartW (δ : ℝ) (h : ℕ) (x : ℝ) (j n : ℕ) : ℝ :=
  if max (x + (h : ℝ)) (⌈Real.exp ((j : ℝ) * δ)⌉₊ : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ min (2 * x + (h : ℝ)) ((⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ - 1 : ℕ) : ℝ) then
    chebyshevTheta n else 0

noncomputable def primePart (F G : ℝ → ℝ) (ε δ : ℝ) (h : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  F 0 * G 0 * ∑ j ∈ Jset ε δ x, (1 / ((j : ℝ) * δ)) * primePartW δ h x j n

noncomputable def mainPart (F G : ℝ → ℝ) (ε δ : ℝ) (h : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Jset ε δ x, cutW h x (dirichletConv (alphaW F G ε δ x j) (betaW δ j)) n

noncomputable def badPart (F G : ℝ → ℝ) (ε δ : ℝ) (h : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  open Classical in
  if Distinct δ n then 0 else roughWindow F G ε h x n

noncomputable def errPart (F G : ℝ → ℝ) (ε δ : ℝ) (h : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  roughWindow F G ε h x n - primePart F G ε δ h x n - mainPart F G ε δ h x n -
    badPart F G ε δ h x n

lemma primePartW_eq {ε δ x : ℝ} {h j n : ℕ} (hB : Big ε δ h x) (hn : 1 ≤ n) :
    primePartW δ h x j n =
      if x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ) then
        (if block δ n = j then chebyshevTheta n else 0) else 0 := by
  unfold primePartW
  have hc : 1 ≤ ⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have h1 : (n : ℝ) ≤ ((⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ - 1 : ℕ) : ℝ) ↔
      n < ⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ := by
    rw [Nat.cast_le]; omega
  have h2 := block_eq_iff_ceil (j := j) hB.hδ0 hn
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  rw [max_le_iff, le_min_iff, h1, Nat.cast_le, h2]
  tauto

lemma primePartW_supp {δ x : ℝ} {h j n : ℕ} (hne : primePartW δ h x j n ≠ 0) :
    x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ) := by
  unfold primePartW at hne
  split_ifs at hne with hc
  · exact ⟨(le_max_left _ _).trans hc.1, hc.2.trans (min_le_left _ _)⟩
  · exact absurd rfl hne

lemma window_mem_Icc {ε δ x : ℝ} {h n : ℕ} (hB : Big ε δ h x)
    (hw : x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ)) :
    n ∈ Finset.Icc 1 ⌊3 * x⌋₊ := by
  have hx := hB.hx
  have hh := hB.hh
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · have : (1 : ℝ) ≤ n := by linarith [hw.1]
    exact_mod_cast this
  · exact Nat.le_floor (by linarith [hw.2])

lemma roughWindow_supp {F G : ℝ → ℝ} {ε x : ℝ} {h n : ℕ}
    (hne : roughWindow F G ε h x n ≠ 0) :
    x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ) := by
  unfold roughWindow at hne
  split_ifs at hne with hc
  · exact ⟨hc.1, hc.2.1⟩
  · exact absurd rfl hne

lemma cutW_supp {g : ℕ → ℝ} {x : ℝ} {h n : ℕ} (hne : cutW h x g n ≠ 0) :
    x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ) := by
  unfold cutW at hne
  split_ifs at hne with hc
  · exact hc
  · exact absurd rfl hne

lemma primePart_eq_zero {F G : ℝ → ℝ} {ε δ x : ℝ} {h n : ℕ}
    (hw : ¬ (x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ))) :
    primePart F G ε δ h x n = 0 := by
  unfold primePart
  rw [sum_eq_zero, mul_zero]
  intro j _
  have : primePartW δ h x j n = 0 := by
    by_contra hne
    exact hw (primePartW_supp hne)
  rw [this, mul_zero]

lemma errPart_supp {F G : ℝ → ℝ} {ε δ x : ℝ} {h n : ℕ} (hne : errPart F G ε δ h x n ≠ 0) :
    x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ) := by
  by_contra hw
  apply hne
  have h1 : roughWindow F G ε h x n = 0 := by
    by_contra h2
    exact hw (roughWindow_supp h2)
  have h3 : mainPart F G ε δ h x n = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_contra h2
    exact hw (cutW_supp h2)
  have h4 : badPart F G ε δ h x n = 0 := by
    unfold badPart
    split_ifs
    · rfl
    · exact h1
  unfold errPart
  rw [h1, primePart_eq_zero hw, h3, h4]
  ring

/-- The main term on a composite rough number without two prime factors in one block. -/
lemma mainPart_of_good {F G : ℝ → ℝ} {ε δ x : ℝ} {h n : ℕ} (hB : Big ε δ h x)
    (hw : x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ)) (hnp : ¬ n.Prime)
    (hdist : Distinct δ n) (hrough : x ^ ε < (n.minFac : ℝ)) :
    ∃ m p : ℕ, p.Prime ∧ n = m * p ∧ ¬ p ∣ m ∧ m ≠ 0 ∧ x ^ ε < (m.minFac : ℝ) ∧
      (m : ℝ) ≤ x ^ (1 - ε / 2) ∧ block δ p ∈ Jset ε δ x ∧
      mainPart F G ε δ h x n =
        psiF F x m ((block δ p : ℝ) * δ / Real.log x) *
          psiF G x m ((block δ p : ℝ) * δ / Real.log x) / ((block δ p : ℝ) * δ) * Real.log p := by
  have hx4 := hB.hx
  have hh := hB.hh
  have hδ := hB.hδ0
  have hx : (0 : ℝ) < x := by linarith
  have hn1' : (1 : ℝ) < n := by linarith [hw.1, Nat.cast_nonneg (α := ℝ) h]
  have hn1 : 1 < n := by exact_mod_cast hn1'
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn1
  set p := n.primeFactors.max' hne with hpdef
  have hpmem : p ∈ n.primeFactors := max'_mem _ _
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
  have hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p := by
    intro q hq hqn
    exact le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩)
  set m := n / p with hmdef
  have hnm : n = m * p := (Nat.div_mul_cancel hpn).symm
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hnm
    omega
  have hm1 : 1 < m := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · exact h1
    have : m = 1 := Nat.le_antisymm h1 (Nat.pos_of_ne_zero hm0)
    rw [this, one_mul] at hnm
    exact absurd (hnm ▸ hp) hnp
  have hmn : m ∣ n := ⟨p, hnm⟩
  have hpm : ¬ p ∣ m := by
    intro hpm
    have : p * p ∣ n := by
      rw [hnm]
      exact mul_dvd_mul_right hpm p
    exact hdist p p hp hp this rfl
  have hblk : ∀ q : ℕ, q.Prime → q ∣ m → block δ q < block δ p := by
    intro q hq hqm
    have h1 : block δ q ≤ block δ p :=
      block_mono hδ hq.one_le (hmax q hq (hqm.trans hmn))
    have h2 : q * p ∣ n := by
      rw [hnm]
      exact mul_dvd_mul_right hqm p
    exact lt_of_le_of_ne h1 (hdist q p hq hp h2)
  have hdm : Distinct δ m := fun a b ha hb hab => hdist a b ha hb (hab.trans hmn)
  have hrm : x ^ ε < (m.minFac : ℝ) := by
    have h1 : m.minFac.Prime := Nat.minFac_prime (by omega)
    have h2 : n.minFac ≤ m.minFac :=
      Nat.minFac_le_of_dvd h1.two_le ((Nat.minFac_dvd m).trans hmn)
    exact hrough.trans_le (by exact_mod_cast h2)
  have hpz : x ^ ε < (p : ℝ) := by
    have h2 : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpn
    exact hrough.trans_le (by exact_mod_cast h2)
  have hn3 : (n : ℝ) ≤ 3 * x := by linarith [hw.2]
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega) hpn
  have hmsize : (m : ℝ) ≤ x ^ (1 - ε / 2) := by
    have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx _
    have h1 : (m : ℝ) * x ^ ε ≤ 3 * x := by
      have e : (n : ℝ) = (m : ℝ) * (p : ℝ) := by exact_mod_cast hnm
      calc (m : ℝ) * x ^ ε ≤ (m : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hpz.le (Nat.cast_nonneg _)
        _ ≤ 3 * x := e ▸ hn3
    have h2 : 3 * x ≤ x ^ (1 - ε / 2) * x ^ ε := by
      have e : x ^ (1 - ε / 2) * x ^ ε = x ^ (ε / 2) * x := by
        rw [← Real.rpow_add hx]
        nth_rewrite 3 [← Real.rpow_one x]
        rw [← Real.rpow_add hx]
        congr 1
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hB.hz hx.le
    exact le_of_mul_le_mul_right (h1.trans h2) hxe
  have hbJ : block δ p ∈ Jset ε δ x :=
    block_mem_Jset hB hpz.le (by linarith)
  refine ⟨m, p, hp, hnm, hpm, hm0, hrm, hmsize, hbJ, ?_⟩
  have hmd : m ∈ n.divisors := Nat.mem_divisors.mpr ⟨hmn, by omega⟩
  have hnm' : n / m = p := by
    conv_lhs => rw [hnm]
    exact Nat.mul_div_cancel_left p (Nat.pos_of_ne_zero hm0)
  unfold mainPart
  rw [sum_eq_single (block δ p)]
  · unfold cutW
    rw [if_pos hw]
    unfold dirichletConv
    rw [sum_eq_single m]
    · rw [hnm']
      unfold alphaW betaW chebyshevTheta
      rw [if_pos ⟨hm1, hrm, hblk, hdm, hmsize⟩, if_pos rfl, if_pos hp]
    · intro d hd hdm'
      by_contra hne'
      obtain ⟨p', hp', hnd, _, hj, _, _, _, hmax'⟩ := of_conv_term_ne_zero hδ hd hne'
      have h1 : p' = p := by
        apply le_antisymm
        · exact hmax p' hp' ⟨d, by rw [mul_comm]; exact hnd⟩
        · exact hmax' p hp hpn
      rw [h1] at hnd
      apply hdm'
      exact Nat.eq_of_mul_eq_mul_right hp.pos (hnd.symm.trans hnm)
    · exact fun h1 => absurd hmd h1
  · intro j _ hj
    unfold cutW
    rw [if_pos hw]
    refine sum_eq_zero fun d hd => ?_
    by_contra hne'
    obtain ⟨p', hp', hnd, _, hj', _, _, _, hmax'⟩ := of_conv_term_ne_zero hδ hd hne'
    have h1 : p' = p := by
      apply le_antisymm
      · exact hmax p' hp' ⟨d, by rw [mul_comm]; exact hnd⟩
      · exact hmax' p hp hpn
    rw [h1] at hj'
    exact hj hj'
  · exact fun h1 => absurd hbJ h1

lemma abs_smoothWeight_le_tau {F : ℝ → ℝ} {ε δ x M : ℝ} {h n : ℕ} (hM : ∀ t, |F t| ≤ M)
    (hM0 : 0 ≤ M) (hB : Big ε δ h x) (hε : 0 < ε) (hn : n ≠ 0)
    (hrough : x ^ ε < (n.minFac : ℝ)) (hn3 : (n : ℝ) ≤ 3 * x) :
    |smoothWeight F x n| ≤ M * tauBound ε :=
  (abs_smoothWeight_le hM x n).trans
    (mul_le_mul_of_nonneg_left (card_divisors_le_tauBound hB hε hn hrough hn3) hM0)

lemma abs_roughWindow_le {F G : ℝ → ℝ} {ε δ x M : ℝ} {h : ℕ} (hF : ∀ t, |F t| ≤ M)
    (hG : ∀ t, |G t| ≤ M) (hM0 : 0 ≤ M) (hB : Big ε δ h x) (hε : 0 < ε) (n : ℕ) :
    |roughWindow F G ε h x n| ≤ (M * tauBound ε) ^ 2 := by
  unfold roughWindow
  split_ifs with hc
  · have hw : x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ) := ⟨hc.1, hc.2.1⟩
    have hn : n ≠ 0 := by
      have := (mem_Icc.mp (window_mem_Icc hB hw)).1
      omega
    have hn3 : (n : ℝ) ≤ 3 * x := by linarith [hc.2.1, hB.hh]
    have h1 := abs_smoothWeight_le_tau hF hM0 hB hε hn hc.2.2 hn3
    have h2 := abs_smoothWeight_le_tau hG hM0 hB hε hn hc.2.2 hn3
    rw [abs_mul, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
  · rw [abs_zero]
    exact sq_nonneg _

/-- The pointwise error of the decomposition is `O(δ)`. -/
lemma abs_errPart_le {F G : ℝ → ℝ} {ε δ x M L : ℝ} {h : ℕ} (hF : IsTestFn F) (hG : IsTestFn G)
    (hFM : ∀ t, |F t| ≤ M) (hGM : ∀ t, |G t| ≤ M) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hFL : ∀ s t, |F s - F t| ≤ L * |s - t|) (hGL : ∀ s t, |G s - G t| ≤ L * |s - t|)
    (hε : 0 < ε) (hε1 : ε < 1) (hB : Big ε δ h x) (n : ℕ) :
    |errPart F G ε δ h x n| ≤
      (M ^ 2 + (4 * M ^ 2 + 3 * L * M) * (tauBound ε) ^ 2) * δ := by
  have hδ := hB.hδ0
  have hx4 := hB.hx
  have hx : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) < x := by linarith
  have hT := one_le_tauBound ε
  have hC0 : 0 ≤ (M ^ 2 + (4 * M ^ 2 + 3 * L * M) * (tauBound ε) ^ 2) * δ := by
    have : 0 ≤ 3 * L * M := by positivity
    have : 0 ≤ (4 * M ^ 2 + 3 * L * M) * (tauBound ε) ^ 2 :=
      mul_nonneg (by nlinarith [sq_nonneg M]) (sq_nonneg _)
    have := sq_nonneg M
    exact mul_nonneg (by linarith) hδ.le
  by_cases hzero : errPart F G ε δ h x n = 0
  · rw [hzero, abs_zero]; exact hC0
  have hw := errPart_supp hzero
  have hnmem := mem_Icc.mp (window_mem_Icc hB hw)
  have hn1 : 1 ≤ n := hnmem.1
  have hxn : x ≤ (n : ℝ) := by linarith [hw.1, Nat.cast_nonneg (α := ℝ) h]
  have hn3 : (n : ℝ) ≤ 3 * x := by linarith [hw.2, hB.hh]
  by_cases hnp : n.Prime
  · -- primes
    have hzn : x ^ ε < (n : ℝ) := by
      have h1 : x ^ ε < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx1 hε1
      rw [Real.rpow_one] at h1
      exact h1.trans_le hxn
    have hdist : Distinct δ n := by
      intro p q hp hq hpq _
      rcases hnp.eq_one_or_self_of_dvd p ((dvd_mul_right p q).trans hpq) with h1 | h1
      · exact hp.ne_one h1
      rcases hnp.eq_one_or_self_of_dvd q ((dvd_mul_left q p).trans hpq) with h2 | h2
      · exact hq.ne_one h2
      rw [h1, h2] at hpq
      have h3 := Nat.le_of_dvd hnp.pos hpq
      have h4 := hnp.two_le
      nlinarith
    have hrw : roughWindow F G ε h x n = F 0 * G 0 := by
      unfold roughWindow
      rw [if_pos ⟨hw.1, hw.2, by rw [hnp.minFac_eq]; exact hzn⟩,
        smoothWeight_prime hx1 hnp hxn hF.2.2, smoothWeight_prime hx1 hnp hxn hG.2.2]
    have hmain : mainPart F G ε δ h x n = 0 := by
      refine sum_eq_zero fun j _ => ?_
      unfold cutW
      rw [conv_eq_zero hδ (Or.inl hnp), ite_self]
    have hbad : badPart F G ε δ h x n = 0 := by
      unfold badPart
      rw [if_pos hdist]
    have hbJ : block δ n ∈ Jset ε δ x := block_mem_Jset hB hzn.le (by linarith)
    have hbd := one_le_mul_of_mem_Jset hB hbJ
    have hθ : chebyshevTheta n = Real.log n := by
      unfold chebyshevTheta
      rw [if_pos hnp]
    have hprime : primePart F G ε δ h x n =
        F 0 * G 0 * (Real.log n / ((block δ n : ℝ) * δ)) := by
      unfold primePart
      congr 1
      rw [sum_eq_single (block δ n)]
      · rw [primePartW_eq hB hn1, if_pos hw, if_pos rfl, hθ]
        ring
      · intro j _ hj
        rw [primePartW_eq hB hn1, if_pos hw, if_neg (Ne.symm hj), mul_zero]
      · exact fun h1 => absurd hbJ h1
    have hlog := (block_eq_iff hδ hn1).mp (rfl : block δ n = block δ n)
    set t := (block δ n : ℝ) * δ with ht
    have htpos : 0 < t := by linarith
    have hratio : |1 - Real.log n / t| ≤ δ := by
      have h1 : 1 - Real.log n / t = -((Real.log n - t) / t) := by
        field_simp
        ring
      have h2 : 0 ≤ Real.log n - t := by linarith [hlog.1]
      have h3 : Real.log n - t ≤ δ := by
        have := hlog.2
        rw [add_mul, one_mul] at this
        linarith
      rw [h1, abs_neg, abs_of_nonneg (div_nonneg h2 htpos.le), div_le_iff₀ htpos]
      exact h3.trans (le_mul_of_one_le_right hδ.le hbd)
    have herr : errPart F G ε δ h x n = F 0 * G 0 * (1 - Real.log n / t) := by
      unfold errPart
      rw [hrw, hmain, hbad, hprime]
      ring
    rw [herr, abs_mul, abs_mul]
    have h1 : |F 0| * |G 0| ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul (hFM 0) (hGM 0) (abs_nonneg _) hM0
    refine (mul_le_mul h1 hratio (abs_nonneg _) (sq_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) hδ.le
    have : 0 ≤ 3 * L * M := by positivity
    exact mul_nonneg (by nlinarith [sq_nonneg M]) (sq_nonneg _)
  · -- composite numbers
    have hprime : primePart F G ε δ h x n = 0 := by
      unfold primePart
      rw [sum_eq_zero, mul_zero]
      intro j _
      have hθ : chebyshevTheta n = 0 := by
        unfold chebyshevTheta
        rw [if_neg hnp]
      rw [primePartW_eq hB hn1, hθ, ite_self, ite_self, mul_zero]
    have hmain0 : (¬ Distinct δ n ∨ ¬ x ^ ε < (n.minFac : ℝ)) →
        mainPart F G ε δ h x n = 0 := by
      intro hc
      refine sum_eq_zero fun j _ => ?_
      unfold cutW
      rw [conv_eq_zero hδ (Or.inr hc), ite_self]
    by_cases hdist : Distinct δ n
    swap
    · exfalso
      apply hzero
      unfold errPart badPart
      rw [hprime, hmain0 (Or.inl hdist), if_neg hdist]
      ring
    by_cases hrough : x ^ ε < (n.minFac : ℝ)
    swap
    · exfalso
      apply hzero
      have hrw : roughWindow F G ε h x n = 0 := by
        unfold roughWindow
        rw [if_neg (fun h1 => hrough h1.2.2)]
      unfold errPart badPart
      rw [hprime, hmain0 (Or.inr hrough), if_pos hdist, hrw]
      ring
    obtain ⟨m, p, hp, hnm, hpm, hm0, hrm, hmsize, hbJ, hmain⟩ :=
      mainPart_of_good (F := F) (G := G) hB hw hnp hdist hrough
    have hbd := one_le_mul_of_mem_Jset hB hbJ
    have hp1 : 1 ≤ p := hp.one_le
    have hlog := (block_eq_iff hδ hp1).mp (rfl : block δ p = block δ p)
    set t := (block δ p : ℝ) * δ with ht
    have htpos : 0 < t := by linarith
    have hrw : roughWindow F G ε h x n =
        psiF F x m (logBase x p) * psiF G x m (logBase x p) := by
      unfold roughWindow
      rw [if_pos ⟨hw.1, hw.2, hrough⟩, hnm, smoothWeight_mul_prime F x hp hm0 hpm,
        smoothWeight_mul_prime G x hp hm0 hpm]
    have hτm : (m.divisors.card : ℝ) ≤ tauBound ε := by
      refine le_trans ?_ (card_divisors_le_tauBound hB hε (by omega : n ≠ 0) hrough hn3)
      exact_mod_cast card_le_card
        (Nat.divisors_subset_of_dvd (by omega : n ≠ 0) ⟨p, hnm⟩)
    have hTn : (n.divisors.card : ℝ) ≤ tauBound ε :=
      card_divisors_le_tauBound hB hε (by omega : n ≠ 0) hrough hn3
    set u := psiF F x m (logBase x p) with hu
    set v := psiF G x m (logBase x p) with hv
    set a := psiF F x m (t / Real.log x) with ha
    set b := psiF G x m (t / Real.log x) with hb
    have hlx := log_x_ge hB
    have hlx0 : 0 < Real.log x := by linarith
    have htdiff : |logBase x p - t / Real.log x| ≤ δ := by
      have h1 : logBase x p - t / Real.log x = (Real.log p - t) / Real.log x := by
        unfold logBase
        ring
      have h2 : 0 ≤ Real.log p - t := by linarith [hlog.1]
      have h3 : Real.log p - t ≤ δ := by
        have := hlog.2
        rw [add_mul, one_mul] at this
        linarith
      rw [h1, abs_of_nonneg (div_nonneg h2 hlx0.le), div_le_iff₀ hlx0]
      exact h3.trans (le_mul_of_one_le_right hδ.le hlx)
    have hT0 : 0 ≤ tauBound ε := by linarith
    have huM : |u| ≤ M * tauBound ε := by
      have h1 : u = smoothWeight F x n := by
        rw [hnm, smoothWeight_mul_prime F x hp hm0 hpm]
      rw [h1]
      exact (abs_smoothWeight_le hFM x n).trans (mul_le_mul_of_nonneg_left hTn hM0)
    have haM : |a| ≤ 2 * M * tauBound ε :=
      (abs_psiF_le hFM x m _).trans (mul_le_mul_of_nonneg_left hτm (by linarith))
    have hbM : |b| ≤ 2 * M * tauBound ε :=
      (abs_psiF_le hGM x m _).trans (mul_le_mul_of_nonneg_left hτm (by linarith))
    have hau : |u - a| ≤ L * δ * tauBound ε :=
      (abs_psiF_sub_le hFL x m _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left htdiff hL0) hτm (Nat.cast_nonneg _)
          (mul_nonneg hL0 hδ.le))
    have hbv : |v - b| ≤ L * δ * tauBound ε :=
      (abs_psiF_sub_le hGL x m _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left htdiff hL0) hτm (Nat.cast_nonneg _)
          (mul_nonneg hL0 hδ.le))
    have hρ : |Real.log p / t - 1| ≤ δ := by
      have h1 : Real.log p / t - 1 = (Real.log p - t) / t := by
        field_simp
      have h2 : 0 ≤ Real.log p - t := by linarith [hlog.1]
      have h3 : Real.log p - t ≤ δ := by
        have := hlog.2
        rw [add_mul, one_mul] at this
        linarith
      rw [h1, abs_of_nonneg (div_nonneg h2 htpos.le), div_le_iff₀ htpos]
      exact h3.trans (le_mul_of_one_le_right hδ.le hbd)
    have herr : errPart F G ε δ h x n =
        -(a * b * (Real.log p / t - 1) + (a - u) * b + u * (b - v)) := by
      unfold errPart badPart
      rw [hprime, hmain, if_pos hdist, hrw]
      ring
    rw [herr, abs_neg]
    have h1 : |a * b * (Real.log p / t - 1)| ≤
        (2 * M * tauBound ε) * (2 * M * tauBound ε) * δ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul haM hbM (abs_nonneg _) (le_trans (abs_nonneg _) haM)) hρ
        (abs_nonneg _) (mul_nonneg (by positivity) (by positivity))
    have h2 : |(a - u) * b| ≤ (L * δ * tauBound ε) * (2 * M * tauBound ε) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul hau hbM (abs_nonneg _) (le_trans (abs_nonneg _) hau)
    have h3 : |u * (b - v)| ≤ (M * tauBound ε) * (L * δ * tauBound ε) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul huM hbv (abs_nonneg _) (le_trans (abs_nonneg _) huM)
    have h4 := (abs_add_le (a * b * (Real.log p / t - 1) + (a - u) * b) (u * (b - v))).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    refine h4.trans ?_
    have e : (2 * M * tauBound ε) * (2 * M * tauBound ε) * δ +
          (L * δ * tauBound ε) * (2 * M * tauBound ε) +
          (M * tauBound ε) * (L * δ * tauBound ε) =
        ((4 * M ^ 2 + 3 * L * M) * (tauBound ε) ^ 2) * δ := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg M)) hδ.le

/-! ### 7. The numbers with two prime factors in one block -/

/-- The majorant `U_j = (α'_j ⋆ β_j) / (j δ)` on the window. -/
noncomputable def badV (ε δ : ℝ) (h : ℕ) (x : ℝ) (j : ℕ) : ℕ → ℝ :=
  cutW h x (dirichletConv (alphaB ε δ x j) (betaW δ j))

lemma badV_nonneg (ε δ : ℝ) (h : ℕ) (x : ℝ) (j n : ℕ) : 0 ≤ badV ε δ h x j n := by
  unfold badV cutW
  split_ifs
  · exact sum_nonneg fun d _ => mul_nonneg (alphaB_nonneg _ _ _ _ _) (betaW_nonneg _ _ _)
  · exact le_rfl

lemma abs_badPart_le {F G : ℝ → ℝ} {ε δ x M : ℝ} {h : ℕ} (hF : ∀ t, |F t| ≤ M)
    (hG : ∀ t, |G t| ≤ M) (hM0 : 0 ≤ M) (hB : Big ε δ h x) (hε : 0 < ε) (hε1 : ε < 1)
    (n : ℕ) :
    |badPart F G ε δ h x n| ≤
      (M * tauBound ε) ^ 2 * ∑ j ∈ Jset ε δ x, (1 / ((j : ℝ) * δ)) * badV ε δ h x j n := by
  have hδ := hB.hδ0
  have hx4 := hB.hx
  have hx : (0 : ℝ) < x := by linarith
  have hnn : ∀ j ∈ Jset ε δ x, 0 ≤ (1 / ((j : ℝ) * δ)) * badV ε δ h x j n := by
    intro j hj
    have := one_le_mul_of_mem_Jset hB hj
    exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (badV_nonneg _ _ _ _ _ _)
  have hrhs : 0 ≤ (M * tauBound ε) ^ 2 *
      ∑ j ∈ Jset ε δ x, (1 / ((j : ℝ) * δ)) * badV ε δ h x j n :=
    mul_nonneg (sq_nonneg _) (sum_nonneg hnn)
  by_cases hzero : badPart F G ε δ h x n = 0
  · rw [hzero, abs_zero]; exact hrhs
  unfold badPart at hzero ⊢
  split_ifs at hzero ⊢ with hdist
  · exact absurd rfl hzero
  refine (abs_roughWindow_le hF hG hM0 hB hε n).trans
    (le_mul_of_one_le_right (sq_nonneg _) ?_)
  have hwr : x + (h : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h : ℝ) ∧ x ^ ε < (n.minFac : ℝ) := by
    unfold roughWindow at hzero
    split_ifs at hzero with hc
    · exact hc
    · exact absurd rfl hzero
  obtain ⟨hw1, hw2, hrough⟩ := hwr
  have hn0 : n ≠ 0 := by
    have := (mem_Icc.mp (window_mem_Icc hB ⟨hw1, hw2⟩)).1
    omega
  have hn3 : (n : ℝ) ≤ 3 * x := by linarith [hB.hh]
  unfold Distinct at hdist
  push Not at hdist
  obtain ⟨p, q, hp, hq, hpq, hblk⟩ := hdist
  set j := block δ p with hj
  have hpn : p ∣ n := (dvd_mul_right p q).trans hpq
  set e := n / p with he
  have hne : n = p * e := (Nat.mul_div_cancel' hpn).symm
  have hqe : q ∣ e := by
    rw [hne] at hpq
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hpq
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hne
    exact hn0 hne
  have he1 : 1 < e := by
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hqe
    have h2 := hq.two_le
    omega
  have hen : e ∣ n := ⟨p, by rw [mul_comm]; exact hne⟩
  have hre : x ^ ε < (e.minFac : ℝ) := by
    have h1 : e.minFac.Prime := Nat.minFac_prime (by omega)
    have h2 : n.minFac ≤ e.minFac :=
      Nat.minFac_le_of_dvd h1.two_le ((Nat.minFac_dvd e).trans hen)
    exact hrough.trans_le (by exact_mod_cast h2)
  have hpz : x ^ ε < (p : ℝ) := by
    have h2 : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpn
    exact hrough.trans_le (by exact_mod_cast h2)
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega) hpn
  have hesize : (e : ℝ) ≤ x ^ (1 - ε / 2) := by
    have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx _
    have h1 : (e : ℝ) * x ^ ε ≤ 3 * x := by
      have e1 : (n : ℝ) = (p : ℝ) * (e : ℝ) := by exact_mod_cast hne
      calc (e : ℝ) * x ^ ε ≤ (e : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hpz.le (Nat.cast_nonneg _)
        _ ≤ 3 * x := by rw [mul_comm, ← e1]; exact hn3
    have h2 : 3 * x ≤ x ^ (1 - ε / 2) * x ^ ε := by
      have e1 : x ^ (1 - ε / 2) * x ^ ε = x ^ (ε / 2) * x := by
        rw [← Real.rpow_add hx]
        nth_rewrite 3 [← Real.rpow_one x]
        rw [← Real.rpow_add hx]
        congr 1
        ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right hB.hz hx.le
    exact le_of_mul_le_mul_right (h1.trans h2) hxe
  have hjJ : j ∈ Jset ε δ x := block_mem_Jset hB hpz.le (by linarith)
  refine le_trans ?_ (single_le_sum hnn hjJ)
  have hjd := one_le_mul_of_mem_Jset hB hjJ
  have hlog := (block_eq_iff hδ hp.one_le).mp hj.symm
  have hed : e ∈ n.divisors := Nat.mem_divisors.mpr ⟨hen, hn0⟩
  have hndiv : n / e = p := by
    conv_lhs => rw [hne, mul_comm]
    exact Nat.mul_div_cancel_left p (Nat.pos_of_ne_zero he0)
  have hV : Real.log p ≤ badV ε δ h x j n := by
    unfold badV cutW
    rw [if_pos ⟨hw1, hw2⟩]
    refine le_trans ?_ (single_le_sum (f := fun d => alphaB ε δ x j d * betaW δ j (n / d))
      (fun d _ => mul_nonneg (alphaB_nonneg _ _ _ _ _) (betaW_nonneg _ _ _)) hed)
    have hβ : betaW δ j (n / e) = Real.log p := by
      unfold betaW chebyshevTheta
      rw [hndiv, if_pos hj.symm, if_pos hp]
    have hα : 1 ≤ alphaB ε δ x j e := by
      unfold alphaB
      rw [if_pos ⟨he1, hre, hesize⟩]
      have : q ∈ e.primeFactors.filter (fun r => block δ r = j) :=
        mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqe, he0⟩, hblk.symm⟩
      exact_mod_cast card_pos.mpr ⟨q, this⟩
    rw [hβ]
    exact le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hp.one_le)) hα
  rw [one_div_mul_eq_div, one_le_div (by linarith)]
  exact hlog.1.trans hV

/-- The primes of the `j`-th block up to `3 x`. -/
noncomputable def blockPrimes (δ x : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊3 * x⌋₊).filter (fun p => p.Prime ∧ block δ p = j)

lemma sum_one_div_blockPrimes_le {ε δ x : ℝ} {h j : ℕ} (hB : Big ε δ h x)
    (hj : j ∈ Jset ε δ x) :
    ∑ p ∈ blockPrimes δ x j, (1 : ℝ) / (p : ℝ) ≤ 3 * δ := by
  have hδ := hB.hδ0
  have hδ1 := hB.hδ1
  have hx : (0 : ℝ) < x := by have := hB.hx; linarith
  set l := Real.exp ((j : ℝ) * δ) with hl
  set r := Real.exp (((j : ℝ) + 1) * δ) with hr
  have hlpos : 0 < l := Real.exp_pos _
  have hsub : blockPrimes δ x j ⊆ Finset.Ico ⌈l⌉₊ ⌈r⌉₊ := by
    intro p hp
    obtain ⟨_, hpp, hpj⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ((block_eq_iff_ceil hδ hpp.one_le).mp hpj)
  have hterm : ∀ p ∈ blockPrimes δ x j, (1 : ℝ) / (p : ℝ) ≤ 1 / l := by
    intro p hp
    have h1 := (mem_Ico.mp (hsub hp)).1
    exact one_div_le_one_div_of_le hlpos (Nat.ceil_le.mp h1)
  have hcard : ((blockPrimes δ x j).card : ℝ) ≤ r - l + 1 := by
    have h1 := card_le_card hsub
    rw [Nat.card_Ico] at h1
    have hlr : l ≤ r := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : ⌈l⌉₊ ≤ ⌈r⌉₊ := Nat.ceil_mono hlr
    have h3 : ((blockPrimes δ x j).card : ℝ) ≤ (⌈r⌉₊ : ℝ) - (⌈l⌉₊ : ℝ) := by
      rw [← Nat.cast_sub h2]
      exact_mod_cast h1
    have h4 := Nat.ceil_lt_add_one (Real.exp_pos (((j : ℝ) + 1) * δ)).le
    have h5 := Nat.le_ceil l
    rw [← hr] at h4
    linarith
  have h1 : ∑ p ∈ blockPrimes δ x j, (1 : ℝ) / (p : ℝ) ≤ (r - l + 1) * (1 / l) := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have h2 : (r - l + 1) * (1 / l) = (Real.exp δ - 1) + 1 / l := by
    have e : r = l * Real.exp δ := by
      rw [hr, hl, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    field_simp
  have h3 : Real.exp δ - 1 ≤ 2 * δ := by
    have := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_pos hδ]; exact hδ1)
    rw [abs_of_pos hδ] at this
    exact (le_abs_self _).trans this
  have h4 : 1 / l ≤ δ := by
    have hjd : (j : ℝ) * δ > ε * Real.log x - δ := by
      have h5 : ⌊ε * Real.log x / δ⌋₊ ≤ j := (mem_Icc.mp hj).1
      have h6 := Nat.lt_floor_add_one (ε * Real.log x / δ)
      have h7 : ε * Real.log x / δ < (j : ℝ) + 1 := by
        refine h6.trans_le ?_
        have : (⌊ε * Real.log x / δ⌋₊ : ℝ) ≤ (j : ℝ) := by exact_mod_cast h5
        linarith
      rw [div_lt_iff₀ hδ] at h7
      linarith
    have h8 : x ^ ε ≤ l * 3 := by
      have e : x ^ ε = Real.exp (ε * Real.log x) := by
        rw [Real.rpow_def_of_pos hx, mul_comm]
      rw [e]
      have h9 : ε * Real.log x ≤ (j : ℝ) * δ + 1 := by linarith
      refine (Real.exp_le_exp.mpr h9).trans ?_
      rw [Real.exp_add, ← hl]
      exact mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hlpos.le
    have h10 := hB.hδz
    rw [div_le_iff₀ hlpos]
    have h11 : δ * x ^ ε ≤ δ * (l * 3) := mul_le_mul_of_nonneg_left h8 hδ.le
    have e : δ * (l * 3) = 3 * (δ * l) := by ring
    linarith
  linarith

lemma sum_badV_le {ε δ x : ℝ} {h j : ℕ} (hB : Big ε δ h x) (hj : j ∈ Jset ε δ x) :
    ∑ n ∈ Finset.Icc 1 ⌊3 * x⌋₊, (1 / ((j : ℝ) * δ)) * badV ε δ h x j n ≤
      54 * x * δ ^ 2 := by
  have hδ := hB.hδ0
  have hδ1 := hB.hδ1
  have hx4 := hB.hx
  have hx : (0 : ℝ) < x := by linarith
  have hjd := one_le_mul_of_mem_Jset hB hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast one_le_of_mem_Jset hB hj
  set N := ⌊3 * x⌋₊ with hN
  set P := blockPrimes δ x j with hP
  have hpt : ∀ n ∈ Finset.Icc 1 N, (1 / ((j : ℝ) * δ)) * badV ε δ h x j n ≤
      2 * ∑ p ∈ P, ∑ q ∈ P, if p * q ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hrhs0 : 0 ≤ ∑ p ∈ P, ∑ q ∈ P, if p * q ∣ n then (1 : ℝ) else 0 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hV : badV ε δ h x j n ≤
        ∑ p ∈ n.divisors, alphaB ε δ x j (n / p) * betaW δ j p := by
      have h1 : ∑ p ∈ n.divisors, alphaB ε δ x j (n / p) * betaW δ j p =
          dirichletConv (alphaB ε δ x j) (betaW δ j) n := by
        unfold dirichletConv
        rw [← Nat.sum_div_divisors n (fun d => alphaB ε δ x j d * betaW δ j (n / d))]
        refine sum_congr rfl fun p hp => ?_
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hp) hn0]
      rw [h1]
      unfold badV cutW
      split_ifs
      · exact le_rfl
      · exact sum_nonneg fun d _ => mul_nonneg (alphaB_nonneg _ _ _ _ _) (betaW_nonneg _ _ _)
    have hterm : ∀ p ∈ n.divisors, alphaB ε δ x j (n / p) * betaW δ j p ≤
        if p ∈ P then 2 * ((j : ℝ) * δ) * ∑ q ∈ P, (if p * q ∣ n then (1 : ℝ) else 0)
        else 0 := by
      intro p hp
      have hpn : p ∣ n := Nat.dvd_of_mem_divisors hp
      have hrest : 0 ≤ ∑ q ∈ P, (if p * q ∣ n then (1 : ℝ) else 0) :=
        sum_nonneg fun _ _ => by split_ifs <;> norm_num
      by_cases hβ : betaW δ j p = 0
      · rw [hβ, mul_zero]
        split_ifs
        · exact mul_nonneg (by linarith) hrest
        · exact le_rfl
      obtain ⟨hpp, hpj⟩ := betaW_ne_zero hβ
      have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hpn).trans hnN
      have hpP : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le, hpN⟩, hpp, hpj⟩
      rw [if_pos hpP]
      have hβle : betaW δ j p ≤ 2 * ((j : ℝ) * δ) := by
        have h1 := ((block_eq_iff hδ hpp.one_le).mp hpj).2
        unfold betaW chebyshevTheta
        rw [if_pos hpj, if_pos hpp]
        have h2 : δ ≤ (j : ℝ) * δ := le_mul_of_one_le_left hδ.le hj1
        rw [add_mul, one_mul] at h1
        linarith
      have hαle : alphaB ε δ x j (n / p) ≤ ∑ q ∈ P, (if p * q ∣ n then (1 : ℝ) else 0) := by
        unfold alphaB
        split_ifs with hc
        swap
        · exact hrest
        rw [sum_boole]
        refine Nat.cast_le.mpr (card_le_card fun q hq => ?_)
        obtain ⟨hq1, hqj⟩ := mem_filter.mp hq
        have hqq := Nat.prime_of_mem_primeFactors hq1
        have hqd := Nat.dvd_of_mem_primeFactors hq1
        have hpq : p * q ∣ n := by
          have h1 : p * q ∣ p * (n / p) := mul_dvd_mul_left p hqd
          rwa [Nat.mul_div_cancel' hpn] at h1
        have hqN : q ≤ N :=
          (Nat.le_of_dvd (by omega) ((dvd_mul_left q p).trans hpq)).trans hnN
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hqq.one_le, hqN⟩, hqq, hqj⟩, hpq⟩
      calc alphaB ε δ x j (n / p) * betaW δ j p
          ≤ (∑ q ∈ P, (if p * q ∣ n then (1 : ℝ) else 0)) * (2 * ((j : ℝ) * δ)) :=
            mul_le_mul hαle hβle (betaW_nonneg _ _ _) hrest
        _ = 2 * ((j : ℝ) * δ) * ∑ q ∈ P, (if p * q ∣ n then (1 : ℝ) else 0) := mul_comm _ _
    have h2 : ∑ p ∈ n.divisors, alphaB ε δ x j (n / p) * betaW δ j p ≤
        ∑ p ∈ P, 2 * ((j : ℝ) * δ) * ∑ q ∈ P, (if p * q ∣ n then (1 : ℝ) else 0) := by
      refine (sum_le_sum hterm).trans ?_
      rw [sum_ite_mem]
      refine sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ => ?_
      exact mul_nonneg (by linarith)
        (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have h3 := hV.trans h2
    rw [← mul_sum] at h3
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
    linarith
  have hcount : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 N, (if m ∣ n then (1 : ℝ) else 0) ≤
      (N : ℝ) * (1 / (m : ℝ)) := by
    intro m
    rw [sum_boole]
    have e : Finset.Icc 1 N = Finset.Ioc 0 N := by
      ext a
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [e, Nat.Ioc_filter_dvd_card_eq_div, mul_one_div]
    exact Nat.cast_div_le
  have hS := sum_one_div_blockPrimes_le hB hj
  rw [← hP] at hS
  have hS0 : 0 ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := sum_nonneg fun _ _ => by positivity
  have hNx : (N : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
  calc ∑ n ∈ Finset.Icc 1 N, (1 / ((j : ℝ) * δ)) * badV ε δ h x j n
      ≤ ∑ n ∈ Finset.Icc 1 N, 2 * ∑ p ∈ P, ∑ q ∈ P, if p * q ∣ n then (1 : ℝ) else 0 :=
        sum_le_sum hpt
    _ = 2 * ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.Icc 1 N, (if p * q ∣ n then (1 : ℝ) else 0) := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun p _ => sum_comm
    _ ≤ 2 * ∑ p ∈ P, ∑ q ∈ P, (N : ℝ) * ((1 / (p : ℝ)) * (1 / (q : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => sum_le_sum fun q _ => ?_)
          (by norm_num)
        refine (hcount (p * q)).trans (le_of_eq ?_)
        push_cast
        ring
    _ = 2 * (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ 2 := by
        rw [sq, sum_mul_sum, mul_assoc]
        congr 1
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by rw [mul_sum]
    _ ≤ 2 * (3 * x) * (3 * δ) ^ 2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ hS0 hS 2) (sq_nonneg _) (by linarith)
    _ = 54 * x * δ ^ 2 := by ring

/-- The level sum of the bad part, in terms of the level sums of the majorants. -/
lemma levelSum_badPart_le {F G : ℝ → ℝ} {ε δ x M : ℝ} {h Q : ℕ} (hF : ∀ t, |F t| ≤ M)
    (hG : ∀ t, |G t| ≤ M) (hM0 : 0 ≤ M) (hB : Big ε δ h x) (hε : 0 < ε) (hε1 : ε < 1)
    (hQ : 1 ≤ Q) (hQx : (Q : ℝ) ≤ x) :
    levelSum Q (badPart F G ε δ h x) ≤
      (M * tauBound ε) ^ 2 * ((∑ j ∈ Jset ε δ x, levelSum Q (badV ε δ h x j)) +
        2592 * x * δ * (Real.log x) ^ 3) := by
  have hδ := hB.hδ0
  have hx4 := hB.hx
  have hx : (0 : ℝ) < x := by linarith
  have hlx := log_x_ge hB
  set C₀ := (M * tauBound ε) ^ 2 with hC₀
  have hC₀0 : 0 ≤ C₀ := sq_nonneg _
  set J := Jset ε δ x with hJ
  set S := Finset.Icc 1 ⌊3 * x⌋₊ with hS
  set U : ℕ → ℕ → ℝ := fun j n => (1 / ((j : ℝ) * δ)) * badV ε δ h x j n with hU
  set mass := ∑ j ∈ J, ∑ n ∈ S, U j n with hmass
  have hU0 : ∀ j ∈ J, ∀ n, 0 ≤ U j n := by
    intro j hj n
    have := one_le_mul_of_mem_Jset hB hj
    exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (badV_nonneg _ _ _ _ _ _)
  have hmass0 : 0 ≤ mass := sum_nonneg fun j hj => sum_nonneg fun n _ => hU0 j hj n
  have hVsupp : ∀ j n, badV ε δ h x j n ≠ 0 → n ∈ S := fun j n hne =>
    window_mem_Icc hB (cutW_supp hne)
  have hbsupp : ∀ n, badPart F G ε δ h x n ≠ 0 → n ∈ S := by
    intro n hne
    unfold badPart at hne
    split_ifs at hne
    · exact absurd rfl hne
    · exact window_mem_Icc hB (roughWindow_supp hne)
  have hq : ∀ q ∈ Finset.Icc 1 Q, discSup (badPart F G ε δ h x) q ≤
      C₀ * ((∑ j ∈ J, discSup (badV ε δ h x j) q) + 2 * (1 / (q.totient : ℝ)) * mass) := by
    intro q hq
    have hq1 := (mem_Icc.mp hq).1
    refine discSup_le fun a ha => ?_
    set φ := (1 : ℝ) / (q.totient : ℝ) with hφ
    have hφ0 : 0 ≤ φ := by positivity
    rw [discrepancy_eq_finset_sum hbsupp]
    have h1 : |∑ n ∈ S, if n % q = a % q then badPart F G ε δ h x n else 0| ≤
        C₀ * ∑ j ∈ J, ∑ n ∈ S, (if n % q = a % q then U j n else 0) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun n _ => ?_
      split_ifs
      · exact abs_badPart_le hF hG hM0 hB hε hε1 n
      · simp
    have h2 : |∑ n ∈ S, if Nat.Coprime n q then badPart F G ε δ h x n else 0| ≤
        C₀ * mass := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [hmass, sum_comm, mul_sum]
      refine sum_le_sum fun n _ => ?_
      split_ifs
      · exact abs_badPart_le hF hG hM0 hB hε hε1 n
      · rw [abs_zero]
        exact mul_nonneg hC₀0 (sum_nonneg fun j hj => hU0 j hj n)
    have h3 : ∀ j ∈ J, ∑ n ∈ S, (if n % q = a % q then U j n else 0) ≤
        discSup (badV ε δ h x j) q + φ * ∑ n ∈ S, U j n := by
      intro j hj
      have hjd := one_le_mul_of_mem_Jset hB hj
      have e1 : ∑ n ∈ S, (if n % q = a % q then U j n else 0) =
          (1 / ((j : ℝ) * δ)) * ∑ n ∈ S, (if n % q = a % q then badV ε δ h x j n else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [mul_ite, mul_zero]
      have e2 : ∑ n ∈ S, (if n % q = a % q then badV ε δ h x j n else 0) =
          discrepancy (badV ε δ h x j) q a +
            φ * ∑ n ∈ S, (if Nat.Coprime n q then badV ε δ h x j n else 0) := by
        rw [discrepancy_eq_finset_sum (hVsupp j)]
        ring
      have h4 : discrepancy (badV ε δ h x j) q a ≤ discSup (badV ε δ h x j) q :=
        (le_abs_self _).trans (le_discSup _ hq1 ha)
      have h5 : ∑ n ∈ S, (if Nat.Coprime n q then badV ε δ h x j n else 0) ≤
          ∑ n ∈ S, badV ε δ h x j n := by
        refine sum_le_sum fun n _ => ?_
        split_ifs
        · exact le_rfl
        · exact badV_nonneg _ _ _ _ _ _
      have h6 : (1 : ℝ) / ((j : ℝ) * δ) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hjd
      have h7 : 0 ≤ (1 : ℝ) / ((j : ℝ) * δ) := div_nonneg zero_le_one (by linarith)
      have e3 : ∑ n ∈ S, U j n = (1 / ((j : ℝ) * δ)) * ∑ n ∈ S, badV ε δ h x j n := by
        rw [mul_sum]
      rw [e1, e2, e3]
      calc (1 / ((j : ℝ) * δ)) * (discrepancy (badV ε δ h x j) q a +
              φ * ∑ n ∈ S, (if Nat.Coprime n q then badV ε δ h x j n else 0))
          ≤ (1 / ((j : ℝ) * δ)) * (discSup (badV ε δ h x j) q +
              φ * ∑ n ∈ S, badV ε δ h x j n) :=
            mul_le_mul_of_nonneg_left
              (add_le_add h4 (mul_le_mul_of_nonneg_left h5 hφ0)) h7
        _ = (1 / ((j : ℝ) * δ)) * discSup (badV ε δ h x j) q +
              φ * ((1 / ((j : ℝ) * δ)) * ∑ n ∈ S, badV ε δ h x j n) := by ring
        _ ≤ _ := add_le_add (mul_le_of_le_one_left (discSup_nonneg _ _) h6) le_rfl
    have h8 : C₀ * ∑ j ∈ J, ∑ n ∈ S, (if n % q = a % q then U j n else 0) ≤
        C₀ * ((∑ j ∈ J, discSup (badV ε δ h x j) q) + φ * mass) := by
      refine mul_le_mul_of_nonneg_left ((sum_le_sum h3).trans (le_of_eq ?_)) hC₀0
      rw [sum_add_distrib, hmass, mul_sum]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hφ0]
    refine (add_le_add (h1.trans h8) (mul_le_mul_of_nonneg_left h2 hφ0)).trans (le_of_eq ?_)
    ring
  have hsum : levelSum Q (badPart F G ε δ h x) ≤
      C₀ * ((∑ j ∈ J, levelSum Q (badV ε δ h x j)) +
        2 * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) * mass) := by
    refine (sum_le_sum hq).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, sum_comm, mul_sum (s := Finset.Icc 1 Q), sum_mul]
    rfl
  refine hsum.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC₀0)
  have hΦ : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤ 8 * (Real.log x) ^ 2 := by
    refine (sum_one_div_totient_le hQ).trans ?_
    have h1 : Real.log Q ≤ Real.log x := Real.log_le_log (by exact_mod_cast hQ) hQx
    have h2 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have h3 : 1 + Real.log Q ≤ 2 * Real.log x := by linarith
    have h4 := pow_le_pow_left₀ (by linarith) h3 2
    nlinarith
  have hm : mass ≤ 162 * x * δ * Real.log x := by
    have h1 : mass ≤ (J.card : ℝ) * (54 * x * δ ^ 2) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun j hj => sum_badV_le hB hj
    refine h1.trans ?_
    refine (mul_le_mul_of_nonneg_right (card_Jset_le hB)
      (mul_nonneg (by linarith) (sq_nonneg _))).trans (le_of_eq ?_)
    field_simp
    ring
  have h5 := mul_le_mul (mul_le_mul_of_nonneg_left hΦ (by norm_num : (0 : ℝ) ≤ 2)) hm hmass0
    (by positivity)
  refine h5.trans (le_of_eq ?_)
  ring

/-! ### 8. The Siegel–Walfisz bound for the blocks -/

/-- Siegel–Walfisz for `θ` on `[1, y]`, comparing with the coprime sum. -/
lemma theta_interval_disc {C A' : ℝ} {q a y : ℕ}
    (hSW : |(∑ n ∈ (Finset.Icc 1 ⌊(y : ℝ)⌋₊).filter (fun n => n % q = a % q), chebyshevTheta n) -
        (1 / (q.totient : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊(y : ℝ)⌋₊, chebyshevTheta n| ≤
      C * y * (Real.log y) ^ (-A'))
    (hq : 1 ≤ q) (hy : 1 ≤ y) :
    |discrepancy (fun n => if n ≤ y then chebyshevTheta n else 0) q a| ≤
      C * y * (Real.log y) ^ (-A') + (q.divisors.card : ℝ) * Real.log y := by
  have hsupp : ∀ n, (if n ≤ y then chebyshevTheta n else 0) ≠ 0 → n ∈ Finset.Icc 1 y := by
    intro n hne
    split_ifs at hne with hc
    · refine mem_Icc.mpr ⟨?_, hc⟩
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp [chebyshevTheta, Nat.not_prime_zero] at hne
      · exact h0
    · exact absurd rfl hne
  rw [discrepancy_eq_finset_sum hsupp]
  rw [Nat.floor_natCast] at hSW
  have e1 : ∑ n ∈ Finset.Icc 1 y, (if n % q = a % q then
        (if n ≤ y then chebyshevTheta n else 0) else 0) =
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => n % q = a % q), chebyshevTheta n := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    rw [if_pos (mem_Icc.mp hn).2]
  have e2 : ∑ n ∈ Finset.Icc 1 y, (if Nat.Coprime n q then
        (if n ≤ y then chebyshevTheta n else 0) else 0) =
      (∑ n ∈ Finset.Icc 1 y, chebyshevTheta n) -
        ∑ n ∈ Finset.Icc 1 y, (if Nat.Coprime n q then 0 else chebyshevTheta n) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [if_pos (mem_Icc.mp hn).2]
    split_ifs <;> ring
  have hbad : ∑ n ∈ Finset.Icc 1 y, (if Nat.Coprime n q then 0 else chebyshevTheta n) ≤
      (q.divisors.card : ℝ) * Real.log y := by
    have h1 : ∀ n ∈ Finset.Icc 1 y, (if Nat.Coprime n q then 0 else chebyshevTheta n) ≤
        if n ∈ q.divisors then Real.log y else 0 := by
      intro n hn
      have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
      split_ifs with hc hd hd
      · exact hlog
      · exact le_rfl
      · exact chebyshevTheta_le_log (by exact_mod_cast hy)
          (by exact_mod_cast (mem_Icc.mp hn).2)
      · unfold chebyshevTheta
        split_ifs with hp
        · exfalso
          have h2 : n ∣ q := by
            by_contra h3
            exact hc (hp.coprime_iff_not_dvd.mpr h3)
          exact hd (Nat.mem_divisors.mpr ⟨h2, by omega⟩)
        · exact le_rfl
    refine (sum_le_sum h1).trans ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hy))
    exact_mod_cast card_le_card inter_subset_right
  have hbad0 : 0 ≤ ∑ n ∈ Finset.Icc 1 y, (if Nat.Coprime n q then 0 else chebyshevTheta n) :=
    sum_nonneg fun n _ => by
      split_ifs
      · exact le_rfl
      · exact chebyshevTheta_nonneg n
  rw [e1, e2, mul_sub, ← sub_add]
  refine (abs_add_le _ _).trans (add_le_add hSW ?_)
  have hφ : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := by
    have : 0 < q.totient := Nat.totient_pos.mpr (by omega)
    rw [div_le_one (by exact_mod_cast this)]
    exact_mod_cast this
  have hφ0 : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hφ0, abs_of_nonneg hbad0]
  exact (mul_le_of_le_one_left hbad0 hφ).trans hbad

/-- Siegel–Walfisz for `θ` on an interval of naturals, restricted to numbers coprime to `r`. -/
lemma theta_restricted_disc {q r a lo hi : ℕ} {E ℓ : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (hlo : 2 ≤ lo)
    (hlohi : lo ≤ hi) (hℓ : Real.log hi ≤ ℓ)
    (hE : ∀ y : ℕ, y = hi ∨ y = lo - 1 →
      |discrepancy (fun n => if n ≤ y then chebyshevTheta n else 0) q a| ≤
        E + (q.divisors.card : ℝ) * ℓ) :
    |discrepancy (fun m => if lo ≤ m ∧ m ≤ hi ∧ Nat.Coprime m r then chebyshevTheta m else 0)
        q a| ≤
      2 * E + 2 * (q.divisors.card : ℝ) * ℓ + 2 * (r.divisors.card : ℝ) * ℓ := by
  set S := Finset.Icc 1 hi with hS
  set e : ℕ → ℝ := fun m => if lo ≤ m ∧ m ≤ hi ∧ ¬ Nat.Coprime m r then chebyshevTheta m else 0
    with he
  set g₁ : ℕ → ℝ := fun n => if n ≤ hi then chebyshevTheta n else 0 with hg₁
  set g₂ : ℕ → ℝ := fun n => if n ≤ lo - 1 then chebyshevTheta n else 0 with hg₂
  have hθ0 : chebyshevTheta 0 = 0 := by simp [chebyshevTheta, Nat.not_prime_zero]
  have hmemS : ∀ n : ℕ, n ≤ hi → chebyshevTheta n ≠ 0 → n ∈ S := by
    intro n hn hne
    refine mem_Icc.mpr ⟨?_, hn⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact absurd hθ0 hne
    · exact h0
  have hg₁S : ∀ n, g₁ n ≠ 0 → n ∈ S := by
    intro n hne
    simp only [hg₁] at hne
    split_ifs at hne with hc
    · exact hmemS n hc hne
    · exact absurd rfl hne
  have hg₂S : ∀ n, g₂ n ≠ 0 → n ∈ S := by
    intro n hne
    simp only [hg₂] at hne
    split_ifs at hne with hc
    · exact hmemS n (by omega) hne
    · exact absurd rfl hne
  have heS : ∀ n, e n ≠ 0 → n ∈ S := by
    intro n hne
    simp only [he] at hne
    split_ifs at hne with hc
    · exact hmemS n hc.2.1 hne
    · exact absurd rfl hne
  have hdiffS : ∀ n, g₁ n - g₂ n ≠ 0 → n ∈ S := by
    intro n hne
    by_contra hn
    apply hne
    have h1 : g₁ n = 0 := by_contra fun h => hn (hg₁S n h)
    have h2 : g₂ n = 0 := by_contra fun h => hn (hg₂S n h)
    rw [h1, h2, sub_zero]
  have hsplit : (fun m => if lo ≤ m ∧ m ≤ hi ∧ Nat.Coprime m r then chebyshevTheta m else 0) =
      fun m => (g₁ m - g₂ m) - e m := by
    funext m
    simp only [hg₁, hg₂, he]
    by_cases h1 : lo ≤ m
    · have h3 : ¬ m ≤ lo - 1 := by omega
      by_cases h2 : m ≤ hi <;> by_cases h4 : Nat.Coprime m r <;> simp [h1, h2, h3, h4]
    · have h2 : m ≤ hi := by omega
      have h3 : m ≤ lo - 1 := by omega
      simp [h1, h2, h3]
  rw [hsplit, discrepancy_sub hdiffS heS, discrepancy_sub hg₁S hg₂S]
  have hℓ0 : 0 ≤ ℓ := le_trans (Real.log_natCast_nonneg hi) hℓ
  have h1 := hE hi (Or.inl rfl)
  have h2 := hE (lo - 1) (Or.inr rfl)
  have hesum : ∑ m ∈ S, e m ≤ (r.divisors.card : ℝ) * ℓ := by
    have h3 : ∀ m ∈ S, e m ≤ if m ∈ r.divisors then ℓ else 0 := by
      intro m hm
      simp only [he]
      split_ifs with hc hd hd
      · refine (chebyshevTheta_le_log (y := (hi : ℝ)) ?_ (by exact_mod_cast hc.2.1)).trans hℓ
        exact_mod_cast (show 1 ≤ hi by omega)
      · unfold chebyshevTheta
        split_ifs with hp
        · exfalso
          have h4 : m ∣ r := by
            by_contra h5
            exact hc.2.2 (hp.coprime_iff_not_dvd.mpr h5)
          exact hd (Nat.mem_divisors.mpr ⟨h4, by omega⟩)
        · exact le_rfl
      · exact hℓ0
      · exact le_rfl
    refine (sum_le_sum h3).trans ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hℓ0
    exact_mod_cast card_le_card inter_subset_right
  have he0 : ∀ m, 0 ≤ e m := by
    intro m
    simp only [he]
    split_ifs
    · exact chebyshevTheta_nonneg m
    · exact le_rfl
  have h3 : |discrepancy e q a| ≤ 2 * ((r.divisors.card : ℝ) * ℓ) := by
    rw [discrepancy_eq_finset_sum heS]
    have hsum0 : 0 ≤ ∑ m ∈ S, e m := sum_nonneg fun m _ => he0 m
    have h4 : ∀ (P : ℕ → Prop) [DecidablePred P],
        |∑ m ∈ S, if P m then e m else 0| ≤ ∑ m ∈ S, e m := by
      intro P _
      have h5 : 0 ≤ ∑ m ∈ S, if P m then e m else 0 :=
        sum_nonneg fun m _ => by
          split_ifs
          · exact he0 m
          · exact le_rfl
      rw [abs_of_nonneg h5]
      refine sum_le_sum fun m _ => ?_
      split_ifs
      · exact le_rfl
      · exact he0 m
    have hφ : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := by
      have : 0 < q.totient := Nat.totient_pos.mpr (by omega)
      rw [div_le_one (by exact_mod_cast this)]
      exact_mod_cast this
    have hφ0 : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hφ0, two_mul]
    refine add_le_add ((h4 _).trans hesum) ?_
    exact (mul_le_mul hφ (h4 _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]; exact hesum)
  have h6 := (abs_sub (discrepancy g₁ q a - discrepancy g₂ q a) (discrepancy e q a)).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
  refine h6.trans (le_of_eq ?_)
  ring

/-- The Siegel–Walfisz type bound of `GEHCutoff` for the blocks, uniformly in the block. -/
lemma betaW_siegelWalfisz (hSW : SiegelWalfiszTheta) {ε : ℝ} (hε : 0 < ε) (h : ℕ)
    {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (A' : ℝ) (hA' : 1 ≤ A') :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ᶠ x in atTop,
      ∀ j ∈ Jset ε ((Real.log x) ^ (-A₀)) x, ∀ M₁ M₂ : ℝ, x ^ (ε / 2 / 2) ≤ M₁ → M₁ ≤ M₂ →
        ∀ q ≥ 1, ∀ r ≥ 1, ∀ a : ℕ, Nat.Coprime a q →
          |discrepancy (fun m : ℕ => if M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ M₂ ∧ Nat.Coprime m r then
              betaW ((Real.log x) ^ (-A₀)) j m else 0) q a| ≤
            C * (((q * r).divisors.card : ℝ) ^ K) * M₂ * (Real.log x) ^ (-A') := by
  obtain ⟨Csw, hCsw, hsw⟩ := hSW A' hA'
  set c := (ε / 8) ^ (-A') with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by linarith) _
  refine ⟨2 * Csw * c + 12, 1, by positivity, ?_⟩
  have h4ε : 0 < ε / 2 / 2 := by positivity
  have h8ε : 0 < ε / 8 := by positivity
  filter_upwards [eventually_big hε h hA₀, eventually_le_rpow h4ε 4, eventually_le_rpow h8ε 2,
    eventually_log_rpow_le (A' + 1) h4ε one_pos] with x hB hx4' hx8 hlogA
  intro j hj M₁ M₂ hM₁ hM₁₂ q hq r hr a ha
  set δ := (Real.log x) ^ (-A₀) with hδdef
  have hδ := hB.hδ0
  have hδ1 := hB.hδ1
  have hx4 := hB.hx
  have hx : (0 : ℝ) < x := by linarith
  have hlx := log_x_ge hB
  have hlx0 : 0 < Real.log x := by linarith
  have hM₁4 : 4 ≤ M₁ := hx4'.trans hM₁
  have hM₂0 : 0 ≤ M₂ := by linarith
  set lo := max ⌈M₁⌉₊ ⌈Real.exp ((j : ℝ) * δ)⌉₊ with hlo
  set hi := min ⌊M₂⌋₊ (⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ - 1) with hhi
  have hce : 1 ≤ ⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have hfun : (fun m : ℕ => if M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ M₂ ∧ Nat.Coprime m r then
        betaW δ j m else 0) =
      fun m => if lo ≤ m ∧ m ≤ hi ∧ Nat.Coprime m r then chebyshevTheta m else 0 := by
    funext m
    unfold betaW
    rw [← ite_and]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp [chebyshevTheta, Nat.not_prime_zero]
    refine if_congr ?_ rfl rfl
    have h1 := block_eq_iff_ceil (j := j) hδ h0
    have h2 : M₁ ≤ (m : ℝ) ↔ ⌈M₁⌉₊ ≤ m := Nat.ceil_le.symm
    have h3 : (m : ℝ) ≤ M₂ ↔ m ≤ ⌊M₂⌋₊ := (Nat.le_floor_iff hM₂0).symm
    have h4 : m < ⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ ↔
        m ≤ ⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ - 1 := by omega
    rw [h1, h2, h3, h4, hlo, hhi, max_le_iff, le_min_iff]
    tauto
  rw [hfun]
  have hL0 : 0 ≤ (Real.log x) ^ (-A') := Real.rpow_nonneg hlx0.le _
  have hτqr : (1 : ℝ) ≤ (((q * r).divisors.card : ℝ)) := by
    have : 0 < (q * r).divisors.card :=
      card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.mul_pos hq hr).ne'⟩
    exact_mod_cast this
  rw [pow_one]
  rcases Nat.lt_or_ge hi lo with hlt | hle
  · have hzero : (fun m => if lo ≤ m ∧ m ≤ hi ∧ Nat.Coprime m r then chebyshevTheta m else 0) =
        fun _ => (0 : ℝ) := by
      funext m
      rw [if_neg]
      omega
    rw [hzero, discrepancy_const_zero, abs_zero]
    have h1 : (0 : ℝ) ≤ 2 * Csw * c + 12 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 (by linarith)) hM₂0) hL0
  have hM₁lo : M₁ ≤ (lo : ℝ) :=
    (Nat.le_ceil M₁).trans (by exact_mod_cast le_max_left _ _)
  have hlo4 : 4 ≤ lo := by exact_mod_cast hM₁4.trans hM₁lo
  have hhiM : (hi : ℝ) ≤ M₂ :=
    (show (hi : ℝ) ≤ (⌊M₂⌋₊ : ℝ) by exact_mod_cast min_le_left _ _).trans (Nat.floor_le hM₂0)
  have hhiexp : (hi : ℝ) ≤ Real.exp (((j : ℝ) + 1) * δ) := by
    have h1 : hi ≤ ⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ - 1 := min_le_right _ _
    have h2 : hi < ⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ := by omega
    exact (Nat.lt_ceil.mp h2).le
  have hhipos : (0 : ℝ) < hi := by
    have : 0 < hi := by omega
    exact_mod_cast this
  have hloghi : Real.log hi ≤ 3 * Real.log x := by
    have h1 : Real.log hi ≤ ((j : ℝ) + 1) * δ := by
      have := Real.log_le_log hhipos hhiexp
      rwa [Real.log_exp] at this
    have h2 := mul_le_of_mem_Jset hB hj
    have h3 := log_four_mul_le hB
    rw [add_mul, one_mul] at h1
    linarith
  have hE : ∀ y : ℕ, y = hi ∨ y = lo - 1 →
      |discrepancy (fun n => if n ≤ y then chebyshevTheta n else 0) q a| ≤
        Csw * c * M₂ * (Real.log x) ^ (-A') + (q.divisors.card : ℝ) * (3 * Real.log x) := by
    intro y hy
    have hy3 : 3 ≤ y := by omega
    have hyhi : y ≤ hi := by omega
    have hypos : (0 : ℝ) < y := by
      have : 0 < y := by omega
      exact_mod_cast this
    have hyx : x ^ (ε / 8) ≤ (y : ℝ) := by
      have h1 : x ^ (ε / 2 / 2) - 1 ≤ (y : ℝ) := by
        have h2 : lo - 1 ≤ y := by omega
        have h3 : ((lo - 1 : ℕ) : ℝ) = (lo : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have h4 : ((lo - 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast h2
        linarith
      have h5 : x ^ (ε / 2 / 2) = x ^ (ε / 8) * x ^ (ε / 8) := by
        rw [← Real.rpow_add hx]
        congr 1
        ring
      have h6 : x ^ (ε / 8) * 2 ≤ x ^ (ε / 8) * x ^ (ε / 8) :=
        mul_le_mul_of_nonneg_left hx8 (by linarith)
      linarith
    have hlogy : ε / 8 * Real.log x ≤ Real.log y := by
      rw [← Real.log_rpow hx]
      exact Real.log_le_log (Real.rpow_pos_of_pos hx _) hyx
    have hlogy' : (Real.log y) ^ (-A') ≤ c * (Real.log x) ^ (-A') := by
      rw [hc, ← Real.mul_rpow h8ε.le hlx0.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos h8ε hlx0) hlogy (by linarith)
    have hlogyhi : Real.log y ≤ 3 * Real.log x :=
      (Real.log_le_log hypos (by exact_mod_cast hyhi)).trans hloghi
    have h7 := hsw y (by exact_mod_cast hy3) q hq a ha
    refine (theta_interval_disc h7 hq (by omega)).trans (add_le_add ?_ ?_)
    · have h8 : (y : ℝ) ≤ M₂ := (show (y : ℝ) ≤ hi by exact_mod_cast hyhi).trans hhiM
      have h9 : 0 ≤ Real.log y := Real.log_natCast_nonneg y
      calc Csw * (y : ℝ) * (Real.log y) ^ (-A')
          ≤ Csw * M₂ * (c * (Real.log x) ^ (-A')) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h8 hCsw.le) hlogy' (Real.rpow_nonneg h9 _)
              (mul_nonneg hCsw.le hM₂0)
        _ = Csw * c * M₂ * (Real.log x) ^ (-A') := by ring
    · exact mul_le_mul_of_nonneg_left hlogyhi (Nat.cast_nonneg _)
  have hmain := theta_restricted_disc (ℓ := 3 * Real.log x) hq hr (by omega : 2 ≤ lo) hle
    hloghi hE
  refine hmain.trans ?_
  have hlogM : Real.log x ≤ M₂ * (Real.log x) ^ (-A') := by
    have h1 : (Real.log x) ^ (A' + 1) ≤ M₂ := by
      refine hlogA.trans ?_
      rw [one_mul]
      exact hM₁.trans hM₁₂
    have h2 : Real.log x = (Real.log x) ^ (A' + 1) * (Real.log x) ^ (-A') := by
      rw [← Real.rpow_add hlx0]
      have : A' + 1 + -A' = 1 := by ring
      rw [this, Real.rpow_one]
    calc Real.log x = (Real.log x) ^ (A' + 1) * (Real.log x) ^ (-A') := h2
      _ ≤ M₂ * (Real.log x) ^ (-A') := mul_le_mul_of_nonneg_right h1 hL0
  have hτq : (q.divisors.card : ℝ) ≤ ((q * r).divisors.card : ℝ) := by
    exact_mod_cast card_le_card
      (Nat.divisors_subset_of_dvd (Nat.mul_pos hq hr).ne' (dvd_mul_right q r))
  have hτr : (r.divisors.card : ℝ) ≤ ((q * r).divisors.card : ℝ) := by
    exact_mod_cast card_le_card
      (Nat.divisors_subset_of_dvd (Nat.mul_pos hq hr).ne' (dvd_mul_left r q))
  set τ := (((q * r).divisors.card : ℝ)) with hτ
  set Y := M₂ * (Real.log x) ^ (-A') with hY
  have hY0 : 0 ≤ Y := mul_nonneg hM₂0 hL0
  have h1 : (q.divisors.card : ℝ) * (3 * Real.log x) ≤ τ * (3 * Y) :=
    mul_le_mul hτq (by linarith) (by linarith) (by linarith)
  have h2 : (r.divisors.card : ℝ) * (3 * Real.log x) ≤ τ * (3 * Y) :=
    mul_le_mul hτr (by linarith) (by linarith) (by linarith)
  have h3 : Csw * c * Y * 1 ≤ Csw * c * Y * τ :=
    mul_le_mul_of_nonneg_left hτqr (mul_nonneg (mul_nonneg hCsw.le hc0) hY0)
  have e1 : Csw * c * M₂ * (Real.log x) ^ (-A') = Csw * c * Y := by rw [hY]; ring
  have e2 : (2 * Csw * c + 12) * τ * M₂ * (Real.log x) ^ (-A') =
      2 * (Csw * c * Y * τ) + 2 * (τ * (3 * Y)) + 2 * (τ * (3 * Y)) := by rw [hY]; ring
  rw [e1, e2]
  linarith

/-! ### 9. Application of `GEHCutoff`, uniformly over the blocks -/

/-- `GEHCutoff` for all blocks at once: for each `x` apply it to the block with the largest
level sum. -/
lemma uniform_blocks {ϑ : ℝ} (hC : GEHCutoff ϑ) (hSW : SiegelWalfiszTheta) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) (h : ℕ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (a : ℝ → ℕ → ℕ → ℝ) (Ca : ℝ)
    (hbound : ∀ᶠ x in atTop, ∀ j ∈ Jset ε ((Real.log x) ^ (-A₀)) x, ∀ n, |a x j n| ≤ Ca)
    (hsupp : ∀ᶠ x in atTop, ∀ j ∈ Jset ε ((Real.log x) ^ (-A₀)) x, ∀ n, a x j n ≠ 0 →
      x ^ (ε / 2) ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ^ (1 - ε / 2))
    (A₁ : ℝ) (hA₁ : 1 ≤ A₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ j ∈ Jset ε ((Real.log x) ^ (-A₀)) x,
      levelSum ⌊x ^ ϑ⌋₊
          (cutW h x (dirichletConv (a x j) (betaW ((Real.log x) ^ (-A₀)) j))) ≤
        C * x * (Real.log x) ^ (-A₁) := by
  classical
  set J : ℝ → Finset ℕ := fun x => Jset ε ((Real.log x) ^ (-A₀)) x with hJ
  set score : ℝ → ℕ → ℝ := fun x j => levelSum ⌊x ^ ϑ⌋₊
      (cutW h x (dirichletConv (a x j) (betaW ((Real.log x) ^ (-A₀)) j))) with hscore
  have hsel : ∀ x, ∃ k : ℕ, (J x).Nonempty → k ∈ J x ∧ ∀ j ∈ J x, score x j ≤ score x k := by
    intro x
    by_cases hne : (J x).Nonempty
    · obtain ⟨k, hk, hmax⟩ := exists_max_image (J x) (score x) hne
      exact ⟨k, fun _ => ⟨hk, hmax⟩⟩
    · exact ⟨0, fun h1 => absurd h1 hne⟩
  choose k hk using hsel
  have hne : ∀ᶠ x in atTop, (J x).Nonempty := by
    filter_upwards [eventually_big hε h hA₀] with x hB
    have hx4 := hB.hx
    have hxe : x ^ ε ≤ x := by
      have h1 : x ^ ε ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hε1.le
      rwa [Real.rpow_one] at h1
    have h2 : x ^ ε ≤ (⌈x⌉₊ : ℝ) := hxe.trans (Nat.le_ceil x)
    have h3 : (⌈x⌉₊ : ℝ) ≤ 4 * x := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
      linarith
    exact ⟨_, block_mem_Jset hB h2 h3⟩
  have hgeh := hC (fun x => a x (k x)) (fun x => betaW ((Real.log x) ^ (-A₀)) (k x)) (ε / 2)
    (by positivity)
    (by
      refine ⟨Ca, 0, ?_⟩
      filter_upwards [hbound, hne] with x hx h1 n
      rw [Real.rpow_zero, mul_one]
      exact hx _ (hk x h1).1 n)
    (by
      refine ⟨3, 1, ?_⟩
      filter_upwards [eventually_big hε h hA₀, hne] with x hB h1 m
      have hkJ := (hk x h1).1
      refine ⟨betaW_nonneg _ _ _, ?_⟩
      rw [Real.rpow_one]
      have hlx := log_x_ge hB
      by_cases h2 : betaW ((Real.log x) ^ (-A₀)) (k x) m = 0
      · rw [h2]; linarith
      obtain ⟨hp, hpj⟩ := betaW_ne_zero h2
      have h3 := ((block_eq_iff hB.hδ0 hp.one_le).mp hpj).2
      have h4 := mul_le_of_mem_Jset hB hkJ
      have h5 := log_four_mul_le hB
      have h6 := hB.hδ1
      unfold betaW chebyshevTheta
      rw [if_pos hpj, if_pos hp]
      rw [add_mul, one_mul] at h3
      linarith)
    (by
      filter_upwards [hsupp, hne] with x hx h1 n hn
      exact hx _ (hk x h1).1 n hn)
    (by
      intro A' hA'
      obtain ⟨C, K, hC0, hev⟩ := betaW_siegelWalfisz hSW hε h hA₀ A' hA'
      refine ⟨C, K, hC0, ?_⟩
      filter_upwards [hev, hne] with x hx h1 M₁ M₂ hM₁ hM₁₂ q hq r hr b hb
      exact hx _ (hk x h1).1 M₁ M₂ hM₁ hM₁₂ q hq r hr b hb)
  obtain ⟨C, hCpos, hev⟩ := hgeh A₁ hA₁
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hev, eventually_big hε h hA₀, hne] with x hx hB h1 j hj
  have h2 := hx (x + (h : ℝ)) (2 * x + (h : ℝ))
    (le_add_of_nonneg_right (Nat.cast_nonneg h)) (by linarith [hB.hh])
  have h3 : score x (k x) ≤ C * x * (Real.log x) ^ (-A₁) := h2
  exact ((hk x h1).2 j hj).trans h3

/-! ### 10. The two families -/

lemma abs_alphaW_le {F G : ℝ → ℝ} {ε δ x M : ℝ} {h j : ℕ} (hF : ∀ t, |F t| ≤ M)
    (hG : ∀ t, |G t| ≤ M) (hM0 : 0 ≤ M) (hB : Big ε δ h x) (hε : 0 < ε)
    (hj : j ∈ Jset ε δ x) (m : ℕ) :
    |alphaW F G ε δ x j m| ≤ (2 * M * tauBound ε) ^ 2 := by
  have hjd := one_le_mul_of_mem_Jset hB hj
  have hx4 := hB.hx
  have hT := one_le_tauBound ε
  unfold alphaW
  split_ifs with hc
  swap
  · rw [abs_zero]; exact sq_nonneg _
  obtain ⟨hm1, hrough, _, _, hsize⟩ := hc
  have hm3 : (m : ℝ) ≤ 3 * x := by
    have h1 : x ^ (1 - ε / 2) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  have hτ := card_divisors_le_tauBound hB hε (by omega : m ≠ 0) hrough hm3
  have h1 : ∀ (H : ℝ → ℝ), (∀ t, |H t| ≤ M) → ∀ t, |psiF H x m t| ≤ 2 * M * tauBound ε :=
    fun H hH t => (abs_psiF_le hH x m t).trans (mul_le_mul_of_nonneg_left hτ (by linarith))
  rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < (j : ℝ) * δ by linarith),
    div_le_iff₀ (by linarith), sq]
  have h2 := mul_le_mul (h1 F hF ((j : ℝ) * δ / Real.log x))
    (h1 G hG ((j : ℝ) * δ / Real.log x)) (abs_nonneg _) (mul_nonneg (by linarith) (by linarith))
  refine h2.trans (le_mul_of_one_le_right ?_ hjd)
  exact mul_self_nonneg _

lemma alphaW_supp {F G : ℝ → ℝ} {ε δ x : ℝ} {j m : ℕ} (hε : 0 ≤ ε) (hx : 1 ≤ x)
    (hne : alphaW F G ε δ x j m ≠ 0) :
    x ^ (ε / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ (1 - ε / 2) := by
  unfold alphaW at hne
  split_ifs at hne with hc
  swap
  · exact absurd rfl hne
  obtain ⟨hm1, hrough, _, _, hsize⟩ := hc
  refine ⟨?_, hsize⟩
  have h1 : x ^ (ε / 2) ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : (m.minFac : ℝ) ≤ m := by exact_mod_cast Nat.minFac_le (by omega : 0 < m)
  linarith

lemma alphaB_supp {ε δ x : ℝ} {j m : ℕ} (hε : 0 ≤ ε) (hx : 1 ≤ x)
    (hne : alphaB ε δ x j m ≠ 0) :
    x ^ (ε / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ (1 - ε / 2) := by
  unfold alphaB at hne
  split_ifs at hne with hc
  swap
  · exact absurd rfl hne
  obtain ⟨hm1, hrough, hsize⟩ := hc
  refine ⟨?_, hsize⟩
  have h1 : x ^ (ε / 2) ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : (m.minFac : ℝ) ≤ m := by exact_mod_cast Nat.minFac_le (by omega : 0 < m)
  linarith

lemma abs_alphaB_le {ε δ x : ℝ} {h j : ℕ} (hB : Big ε δ h x) (hε : 0 < ε) (e : ℕ) :
    |alphaB ε δ x j e| ≤ tauBound ε := by
  have hx4 := hB.hx
  have hT := one_le_tauBound ε
  rw [abs_of_nonneg (alphaB_nonneg _ _ _ _ _)]
  unfold alphaB
  split_ifs with hc
  swap
  · linarith
  obtain ⟨he1, hrough, hsize⟩ := hc
  have he3 : (e : ℝ) ≤ 3 * x := by
    have h1 : x ^ (1 - ε / 2) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  refine le_trans ?_ (card_divisors_le_tauBound hB hε (by omega : e ≠ 0) hrough he3)
  refine Nat.cast_le.mpr (card_le_card fun p hp => ?_)
  have h1 := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
  exact Nat.mem_divisors.mpr ⟨h1, by omega⟩

end RoughProof

/-! ### 11. The theorem -/

open RoughProof in
/-- **Polymath8b (63)** from the windowed `GEH`, `EH` for `θ` and Siegel–Walfisz. -/
theorem roughLevel_of_cutoff {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hC : GEHCutoff ϑ) (hθ : ThetaLevelU ϑ) (hSW : SiegelWalfiszTheta) : RoughLevel ϑ := by
  intro F G hF hG ε hε hε2 h A hA
  have hε1 : ε < 1 := by linarith
  obtain ⟨MF, LF, hMF0, hLF0, hFM, hFL⟩ := exists_bound_lipschitz hF
  obtain ⟨MG, LG, hMG0, hLG0, hGM, hGL⟩ := exists_bound_lipschitz hG
  set M := max MF MG with hMdef
  set L := max LF LG with hLdef
  have hM0 : 0 ≤ M := hMF0.trans (le_max_left _ _)
  have hL0 : 0 ≤ L := hLF0.trans (le_max_left _ _)
  have hFM' : ∀ t, |F t| ≤ M := fun t => (hFM t).trans (le_max_left _ _)
  have hGM' : ∀ t, |G t| ≤ M := fun t => (hGM t).trans (le_max_right _ _)
  have hFL' : ∀ s t, |F s - F t| ≤ L * |s - t| := fun s t =>
    (hFL s t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hGL' : ∀ s t, |G s - G t| ≤ L * |s - t| := fun s t =>
    (hGL s t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  set A₀ := A + 3 with hA₀def
  set A₁ := 2 * A + 4 with hA₁def
  have hA₀ : 0 ≤ A₀ := by linarith
  have hA₁ : 1 ≤ A₁ := by linarith
  obtain ⟨Cθ, hCθ, hevθ⟩ := hθ A₁ hA₁
  obtain ⟨Cm, hCm, hevm⟩ := uniform_blocks (ϑ := ϑ) hC hSW hε hε1 h hA₀
    (fun x j => alphaW F G ε ((Real.log x) ^ (-A₀)) x j) ((2 * M * tauBound ε) ^ 2)
    (by
      filter_upwards [eventually_big hε h hA₀] with x hB j hj n
      exact abs_alphaW_le hFM' hGM' hM0 hB hε hj n)
    (by
      filter_upwards [eventually_big hε h hA₀] with x hB j _ n hn
      exact alphaW_supp hε.le (by linarith [hB.hx]) hn)
    A₁ hA₁
  obtain ⟨Cb, hCb, hevb⟩ := uniform_blocks (ϑ := ϑ) hC hSW hε hε1 h hA₀
    (fun x j => alphaB ε ((Real.log x) ^ (-A₀)) x j) (tauBound ε)
    (by
      filter_upwards [eventually_big hε h hA₀] with x hB j _ n
      exact abs_alphaB_le hB hε n)
    (by
      filter_upwards [eventually_big hε h hA₀] with x hB j _ n hn
      exact alphaB_supp hε.le (by linarith [hB.hx]) hn)
    A₁ hA₁
  set CE := M ^ 2 + (4 * M ^ 2 + 3 * L * M) * (tauBound ε) ^ 2 with hCE
  set C₀ := (M * tauBound ε) ^ 2 with hC₀
  set K := 3 * M ^ 2 * Cθ + 3 * Cm + CE * 31 + C₀ * (3 * Cb + 2592) with hK
  have hT := one_le_tauBound ε
  have hCE0 : 0 ≤ CE := by
    have h1 : 0 ≤ 3 * L * M := by positivity
    have h2 : 0 ≤ (4 * M ^ 2 + 3 * L * M) * (tauBound ε) ^ 2 :=
      mul_nonneg (by nlinarith [sq_nonneg M]) (sq_nonneg _)
    have h3 := sq_nonneg M
    linarith
  have hC₀0 : 0 ≤ C₀ := sq_nonneg _
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ 3 * M ^ 2 * Cθ := mul_nonneg (by positivity) hCθ.le
    have h2 : 0 ≤ C₀ * (3 * Cb + 2592) := mul_nonneg hC₀0 (by linarith)
    linarith
  refine ⟨K + 1, by linarith, ?_⟩
  filter_upwards [eventually_big hε h hA₀, hevθ, hevm, hevb] with x hB hxθ hxm hxb
  change levelSum ⌊x ^ ϑ⌋₊ (roughWindow F G ε h x) ≤ (K + 1) * x * (Real.log x) ^ (-A)
  set δ := (Real.log x) ^ (-A₀) with hδdef
  set Q := ⌊x ^ ϑ⌋₊ with hQdef
  set J := Jset ε δ x with hJ
  have hδ := hB.hδ0
  have hx4 := hB.hx
  have hx : (0 : ℝ) < x := by linarith
  have hlx := log_x_ge hB
  have hlx0 : 0 < Real.log x := by linarith
  have hxϑ1 : (1 : ℝ) ≤ x ^ ϑ := Real.one_le_rpow (by linarith) hϑ0.le
  have hQ1 : 1 ≤ Q := Nat.le_floor (by exact_mod_cast hxϑ1)
  have hQx : (Q : ℝ) ≤ x := by
    have h1 : (Q : ℝ) ≤ x ^ ϑ := Nat.floor_le (by linarith)
    have h2 : x ^ ϑ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hϑ1.le
    rw [Real.rpow_one] at h2
    linarith
  set S := Finset.Icc 1 ⌊3 * x⌋₊ with hS
  -- supports
  have hPs : ∀ n, primePart F G ε δ h x n ≠ 0 → n ∈ S := by
    intro n hne
    refine window_mem_Icc hB ?_
    by_contra hw
    exact hne (primePart_eq_zero hw)
  have hMs : ∀ n, mainPart F G ε δ h x n ≠ 0 → n ∈ S := by
    intro n hne
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact window_mem_Icc hB (cutW_supp hj)
  have hBs : ∀ n, badPart F G ε δ h x n ≠ 0 → n ∈ S := by
    intro n hne
    unfold badPart at hne
    split_ifs at hne
    · exact absurd rfl hne
    · exact window_mem_Icc hB (roughWindow_supp hne)
  have hEs : ∀ n, errPart F G ε δ h x n ≠ 0 → n ∈ S := fun n hne =>
    window_mem_Icc hB (errPart_supp hne)
  have hadd : ∀ f g : ℕ → ℝ, (∀ n, f n ≠ 0 → n ∈ S) → (∀ n, g n ≠ 0 → n ∈ S) →
      ∀ n, f n + g n ≠ 0 → n ∈ S := by
    intro f g hf hg n hne
    by_contra hn
    apply hne
    have h1 : f n = 0 := by_contra fun h2 => hn (hf n h2)
    have h2 : g n = 0 := by_contra fun h3 => hn (hg n h3)
    rw [h1, h2, add_zero]
  have hdecomp : roughWindow F G ε h x = fun n =>
      primePart F G ε δ h x n + mainPart F G ε δ h x n + errPart F G ε δ h x n +
        badPart F G ε δ h x n := by
    funext n
    unfold errPart
    ring
  have hsplit : levelSum Q (roughWindow F G ε h x) ≤
      levelSum Q (primePart F G ε δ h x) + levelSum Q (mainPart F G ε δ h x) +
        levelSum Q (errPart F G ε δ h x) + levelSum Q (badPart F G ε δ h x) := by
    rw [hdecomp]
    refine (levelSum_add_le (hadd _ _ (hadd _ _ hPs hMs) hEs) hBs Q).trans
      (add_le_add ?_ le_rfl)
    refine (levelSum_add_le (hadd _ _ hPs hMs) hEs Q).trans (add_le_add ?_ le_rfl)
    exact levelSum_add_le hPs hMs Q
  set X := x * (Real.log x) ^ (-A₁) with hX
  set Y := x * (Real.log x) ^ (-A) with hY
  have hX0 : 0 ≤ X := mul_nonneg hx.le (Real.rpow_nonneg hlx0.le _)
  have hY0 : 0 ≤ Y := mul_nonneg hx.le (Real.rpow_nonneg hlx0.le _)
  -- the number of blocks
  have hcard : (J.card : ℝ) * X ≤ 3 * Y := by
    have h1 : (J.card : ℝ) ≤ 3 * (Real.log x) ^ (A₀ + 1) := by
      refine (card_Jset_le hB).trans (le_of_eq ?_)
      rw [hδdef, Real.rpow_neg hlx0.le, div_inv_eq_mul, Real.rpow_add hlx0 A₀ 1, Real.rpow_one]
      ring
    have h2 : (Real.log x) ^ (A₀ + 1) * (Real.log x) ^ (-A₁) = (Real.log x) ^ (-A) := by
      rw [← Real.rpow_add hlx0]
      congr 1
      rw [hA₀def, hA₁def]
      ring
    refine (mul_le_mul_of_nonneg_right h1 hX0).trans (le_of_eq ?_)
    rw [hX, hY, ← h2]
    ring
  -- primes
  have hP : levelSum Q (primePart F G ε δ h x) ≤ 3 * M ^ 2 * Cθ * Y := by
    have hWs : ∀ j ∈ J, ∀ n, (1 / ((j : ℝ) * δ)) * primePartW δ h x j n ≠ 0 → n ∈ S := by
      intro j _ n hne
      exact window_mem_Icc hB (primePartW_supp (right_ne_zero_of_mul hne))
    have h1 : levelSum Q (primePart F G ε δ h x) ≤
        |F 0 * G 0| * ∑ j ∈ J, levelSum Q (fun n =>
          (1 / ((j : ℝ) * δ)) * primePartW δ h x j n) :=
      (levelSum_smul_le _ _ _).trans
        (mul_le_mul_of_nonneg_left (levelSum_sum_le J _ S hWs Q) (abs_nonneg _))
    have h2 : ∀ j ∈ J, levelSum Q (fun n => (1 / ((j : ℝ) * δ)) * primePartW δ h x j n) ≤
        Cθ * X := by
      intro j hj
      have hjd := one_le_mul_of_mem_Jset hB hj
      have h3 : levelSum Q (primePartW δ h x j) ≤ Cθ * x * (Real.log x) ^ (-A₁) := by
        have h4 := hxθ (max (x + (h : ℝ)) (⌈Real.exp ((j : ℝ) * δ)⌉₊ : ℝ))
          (min (2 * x + (h : ℝ)) ((⌈Real.exp (((j : ℝ) + 1) * δ)⌉₊ - 1 : ℕ) : ℝ))
          ((le_add_of_nonneg_right (Nat.cast_nonneg h)).trans (le_max_left _ _))
          ((min_le_left _ _).trans (by linarith [hB.hh]))
        exact h4
      have h5 : |1 / ((j : ℝ) * δ)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith)), div_le_one (by linarith)]
        exact hjd
      refine (levelSum_smul_le _ _ _).trans ?_
      refine (mul_le_of_le_one_left (levelSum_nonneg _ _) h5).trans (h3.trans (le_of_eq ?_))
      rw [hX]; ring
    have h6 : |F 0 * G 0| ≤ M ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hFM' 0) (hGM' 0) (abs_nonneg _) hM0
    have h7 : ∑ j ∈ J, levelSum Q (fun n => (1 / ((j : ℝ) * δ)) * primePartW δ h x j n) ≤
        (J.card : ℝ) * (Cθ * X) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum h2
    refine h1.trans ((mul_le_mul h6 h7 (sum_nonneg fun _ _ => levelSum_nonneg _ _)
      (sq_nonneg _)).trans ?_)
    have h8 : M ^ 2 * Cθ * ((J.card : ℝ) * X) ≤ M ^ 2 * Cθ * (3 * Y) :=
      mul_le_mul_of_nonneg_left hcard (mul_nonneg (sq_nonneg _) hCθ.le)
    have e1 : M ^ 2 * ((J.card : ℝ) * (Cθ * X)) = M ^ 2 * Cθ * ((J.card : ℝ) * X) := by ring
    have e2 : 3 * M ^ 2 * Cθ * Y = M ^ 2 * Cθ * (3 * Y) := by ring
    rw [e1, e2]
    exact h8
  -- main term
  have hMain : levelSum Q (mainPart F G ε δ h x) ≤ 3 * Cm * Y := by
    have hs : ∀ j ∈ J, ∀ n, cutW h x (dirichletConv (alphaW F G ε δ x j) (betaW δ j)) n ≠ 0 →
        n ∈ S := fun j _ n hne => window_mem_Icc hB (cutW_supp hne)
    refine (levelSum_sum_le J _ S hs Q).trans ?_
    have h1 : ∑ j ∈ J, levelSum Q (cutW h x (dirichletConv (alphaW F G ε δ x j) (betaW δ j))) ≤
        (J.card : ℝ) * (Cm * X) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun j hj => (hxm j hj).trans (le_of_eq ?_)
      rw [hX]; ring
    refine h1.trans ?_
    have h2 : Cm * ((J.card : ℝ) * X) ≤ Cm * (3 * Y) := mul_le_mul_of_nonneg_left hcard hCm.le
    have e1 : (J.card : ℝ) * (Cm * X) = Cm * ((J.card : ℝ) * X) := by ring
    have e2 : 3 * Cm * Y = Cm * (3 * Y) := by ring
    rw [e1, e2]
    exact h2
  -- error term
  have hδlog : ∀ k : ℕ, (k : ℝ) + A ≤ A₀ → δ * (Real.log x) ^ k ≤ (Real.log x) ^ (-A) := by
    intro k hk
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_add hlx0]
    exact Real.rpow_le_rpow_of_exponent_le hlx (by linarith)
  have hErr : levelSum Q (errPart F G ε δ h x) ≤ CE * 31 * Y := by
    have h1 := levelSum_pointwise (g := errPart F G ε δ h x) (N := ⌊3 * x⌋₊) (η := CE * δ)
      hQ1 hQx (Nat.floor_le (by linarith)) hlx (by linarith)
      (fun n hne => mem_Icc.mp (hEs n hne))
      (fun n => abs_errPart_le hF hG hFM' hGM' hM0 hL0 hFL' hGL' hε hε1 hB n)
    refine h1.trans ?_
    have h2 := hδlog 2 (by rw [hA₀def]; push_cast; linarith)
    have h3 : CE * 31 * x * (δ * (Real.log x) ^ 2) ≤ CE * 31 * x * (Real.log x) ^ (-A) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hCE0 (by norm_num)) hx.le)
    have e1 : CE * δ * (31 * x * (Real.log x) ^ 2) = CE * 31 * x * (δ * (Real.log x) ^ 2) := by
      ring
    have e2 : CE * 31 * Y = CE * 31 * x * (Real.log x) ^ (-A) := by rw [hY]; ring
    rw [e1, e2]
    exact h3
  -- bad term
  have hBad : levelSum Q (badPart F G ε δ h x) ≤ C₀ * (3 * Cb + 2592) * Y := by
    refine (levelSum_badPart_le hFM' hGM' hM0 hB hε hε1 hQ1 hQx).trans ?_
    have h1 : ∑ j ∈ J, levelSum Q (badV ε δ h x j) ≤ (J.card : ℝ) * (Cb * X) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun j hj => (hxb j hj).trans (le_of_eq ?_)
      rw [hX]; ring
    have h2 : Cb * ((J.card : ℝ) * X) ≤ Cb * (3 * Y) := mul_le_mul_of_nonneg_left hcard hCb.le
    have h3 := hδlog 3 (by rw [hA₀def]; push_cast; linarith)
    have h4 : 2592 * x * (δ * (Real.log x) ^ 3) ≤ 2592 * x * (Real.log x) ^ (-A) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : (∑ j ∈ J, levelSum Q (badV ε δ h x j)) + 2592 * x * δ * (Real.log x) ^ 3 ≤
        (3 * Cb + 2592) * Y := by
      have e1 : (J.card : ℝ) * (Cb * X) = Cb * ((J.card : ℝ) * X) := by ring
      have e2 : 2592 * x * δ * (Real.log x) ^ 3 = 2592 * x * (δ * (Real.log x) ^ 3) := by ring
      have e3 : (3 * Cb + 2592) * Y = Cb * (3 * Y) + 2592 * x * (Real.log x) ^ (-A) := by
        rw [hY]; ring
      rw [e2, e3]
      exact add_le_add (h1.trans (e1.le.trans h2)) h4
    refine (mul_le_mul_of_nonneg_left h5 hC₀0).trans (le_of_eq ?_)
    ring
  have htotal := hsplit.trans (add_le_add (add_le_add (add_le_add hP hMain) hErr) hBad)
  refine htotal.trans ?_
  have e1 : 3 * M ^ 2 * Cθ * Y + 3 * Cm * Y + CE * 31 * Y + C₀ * (3 * Cb + 2592) * Y = K * Y := by
    rw [hK]; ring
  have e2 : (K + 1) * x * (Real.log x) ^ (-A) = K * Y + Y := by rw [hY]; ring
  rw [e1, e2]
  linarith

end GEHPrimeGaps
