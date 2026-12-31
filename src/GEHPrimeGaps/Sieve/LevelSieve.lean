/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Interfaces
public import GEHPrimeGaps.Arithmetic.DivisorBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Inserting a weight with a level of distribution into a two-dimensional sieve sum

This is the argument of Polymath8b §4.2, for `k = 3`, with the weight `θ` of the paper replaced by
any weight `f` which

* is supported on the window `x + h₀ ≤ m ≤ 2x + h₀`,
* is bounded by a power of `log x`,
* is supported on integers with no prime factor up to `x ^ δ`,
* has level of distribution `ϑ`, and
* has mean `(κ + o(1)) x / (log x) ^ e`.

## Main results

* `GEHPrimeGaps.tendsto_progSum_of_hasLevel`: the sum of
  `f(n + h₀) λ_{F₁}λ_{G₁}(n + h₁) λ_{F₂}λ_{G₂}(n + h₂)` is
  `(κ c + o(1)) B⁻² x / (log x) ^ e / φ(W)`.
* `GEHPrimeGaps.primeAsymptotic_of_thetaLevel`: Polymath8b Theorem 3.5 for `k = 3`.
-/

@[expose] public section

open Filter Finset Topology MeasureTheory
open scoped ContDiff

namespace GEHPrimeGaps

open Sieve

namespace LevelSieve

/-! ### 1. Finite expansion of the divisor sums -/

/-- The coefficient `μ(d) F(log_x d)`. -/
noncomputable def coef (F : ℝ → ℝ) (x : ℝ) (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * F (logBase x d)

lemma abs_coef_le {F : ℝ → ℝ} {M : ℝ} (hF : ∀ t : ℝ, |F t| ≤ M) (x : ℝ) (d : ℕ) :
    |coef F x d| ≤ M := by
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  unfold coef
  rw [abs_mul]
  calc |(ArithmeticFunction.moebius d : ℝ)| * |F (logBase x d)|
      ≤ 1 * M := mul_le_mul hμ (hF _) (abs_nonneg _) zero_le_one
    _ = M := one_mul M

lemma smoothWeight_eq_sum_Icc {F : ℝ → ℝ} {x s : ℝ} (hx : 1 < x)
    (hF : ∀ t, s < t → F t = 0) {m : ℕ} (hm : m ≠ 0) :
    smoothWeight F x m = ∑ d ∈ Icc 1 ⌊x ^ s⌋₊, if d ∣ m then coef F x d else 0 := by
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg (by linarith) s
  rw [smoothWeight_eq_sum_le hx hF m, ← sum_filter]
  refine sum_congr ?_ fun d _ => rfl
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Icc, Nat.le_floor_iff hxs]
  constructor
  · rintro ⟨⟨hd, _⟩, hle⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm), hle⟩, hd⟩
  · rintro ⟨⟨_, hle⟩, hd⟩
    exact ⟨⟨hd, hm⟩, hle⟩

/-- A value of the logarithmic coordinate at which `F` does not vanish is inside the support. -/
lemma mem_Icc_of_ne_zero {F : ℝ → ℝ} {x s : ℝ} (hx : 1 < x) (hF : ∀ t, s < t → F t = 0)
    {d : ℕ} (hd : 1 ≤ d) (hne : F (logBase x d) ≠ 0) : d ∈ Icc 1 ⌊x ^ s⌋₊ := by
  have hle : logBase x d ≤ s := by
    by_contra h
    exact hne (hF _ (not_le.mp h))
  exact mem_Icc.mpr ⟨hd, Nat.le_floor ((logBase_le_iff_le_rpow hx hd).mp hle)⟩

/-- The quadruples `((d₁, d₁'), (d₂, d₂'))` which can contribute. -/
noncomputable def quadSet (x s₁ t₁ s₂ t₂ : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Icc 1 ⌊x ^ s₁⌋₊ ×ˢ Icc 1 ⌊x ^ t₁⌋₊) ×ˢ (Icc 1 ⌊x ^ s₂⌋₊ ×ˢ Icc 1 ⌊x ^ t₂⌋₊)

/-- The coefficient of a quadruple. -/
noncomputable def quadCoef (F₁ G₁ F₂ G₂ : ℝ → ℝ) (x : ℝ) (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  coef F₁ x q.1.1 * coef G₁ x q.1.2 * (coef F₂ x q.2.1 * coef G₂ x q.2.2)

lemma mem_quadSet {x s₁ t₁ s₂ t₂ : ℝ} {q : (ℕ × ℕ) × (ℕ × ℕ)} :
    q ∈ quadSet x s₁ t₁ s₂ t₂ ↔
      (q.1.1 ∈ Icc 1 ⌊x ^ s₁⌋₊ ∧ q.1.2 ∈ Icc 1 ⌊x ^ t₁⌋₊) ∧
        (q.2.1 ∈ Icc 1 ⌊x ^ s₂⌋₊ ∧ q.2.2 ∈ Icc 1 ⌊x ^ t₂⌋₊) := by
  simp only [quadSet, mem_product]

lemma pairWeight_eq_sum {F G : ℝ → ℝ} {x s t : ℝ} (hx : 1 < x)
    (hF : ∀ u, s < u → F u = 0) (hG : ∀ u, t < u → G u = 0) {m : ℕ} (hm : m ≠ 0) :
    pairWeight F G x m = ∑ p ∈ Icc 1 ⌊x ^ s⌋₊ ×ˢ Icc 1 ⌊x ^ t⌋₊,
      if Nat.lcm p.1 p.2 ∣ m then coef F x p.1 * coef G x p.2 else 0 := by
  unfold pairWeight
  rw [smoothWeight_eq_sum_Icc hx hF hm, smoothWeight_eq_sum_Icc hx hG hm, sum_mul_sum,
    sum_product]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  by_cases h1 : d ∣ m <;> by_cases h2 : e ∣ m <;> simp [h1, h2, Nat.lcm_dvd_iff]

lemma pairWeight_mul_eq_sum {F₁ G₁ F₂ G₂ : ℝ → ℝ} {x s₁ t₁ s₂ t₂ : ℝ} (hx : 1 < x)
    (hF₁ : ∀ u, s₁ < u → F₁ u = 0) (hG₁ : ∀ u, t₁ < u → G₁ u = 0)
    (hF₂ : ∀ u, s₂ < u → F₂ u = 0) (hG₂ : ∀ u, t₂ < u → G₂ u = 0)
    {m₁ m₂ : ℕ} (h1 : m₁ ≠ 0) (h2 : m₂ ≠ 0) :
    pairWeight F₁ G₁ x m₁ * pairWeight F₂ G₂ x m₂ = ∑ q ∈ quadSet x s₁ t₁ s₂ t₂,
      if Nat.lcm q.1.1 q.1.2 ∣ m₁ ∧ Nat.lcm q.2.1 q.2.2 ∣ m₂ then
        quadCoef F₁ G₁ F₂ G₂ x q else 0 := by
  rw [pairWeight_eq_sum hx hF₁ hG₁ h1, pairWeight_eq_sum hx hF₂ hG₂ h2, sum_mul_sum, quadSet,
    sum_product (s := Icc 1 ⌊x ^ s₁⌋₊ ×ˢ Icc 1 ⌊x ^ t₁⌋₊)]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  rw [ite_zero_mul_ite_zero]
  rfl

/-- Expansion of the sieve sum into congruence sums. -/
lemma progSum_expand (b : ℝ → ℕ) {F₁ G₁ F₂ G₂ : ℝ → ℝ} {x s₁ t₁ s₂ t₂ : ℝ} (hx : 1 < x)
    (hF₁ : ∀ u, s₁ < u → F₁ u = 0) (hG₁ : ∀ u, t₁ < u → G₁ u = 0)
    (hF₂ : ∀ u, s₂ < u → F₂ u = 0) (hG₂ : ∀ u, t₂ < u → G₂ u = 0)
    (g : ℕ → ℝ) (h₁ h₂ : ℕ) :
    progSum b x (fun n => g n * (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) =
      ∑ q ∈ quadSet x s₁ t₁ s₂ t₂, quadCoef F₁ G₁ F₂ G₂ x q *
        progSum b x (fun n =>
          if Nat.lcm q.1.1 q.1.2 ∣ n + h₁ ∧ Nat.lcm q.2.1 q.2.2 ∣ n + h₂ then g n else 0) := by
  unfold progSum
  set S := (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n => n % sieveParamW x = b x % sieveParamW x)
    with hSdef
  have hswap : (∑ q ∈ quadSet x s₁ t₁ s₂ t₂, quadCoef F₁ G₁ F₂ G₂ x q *
        ∑ n ∈ S, if Nat.lcm q.1.1 q.1.2 ∣ n + h₁ ∧ Nat.lcm q.2.1 q.2.2 ∣ n + h₂ then g n else 0) =
      ∑ n ∈ S, ∑ q ∈ quadSet x s₁ t₁ s₂ t₂, quadCoef F₁ G₁ F₂ G₂ x q *
        (if Nat.lcm q.1.1 q.1.2 ∣ n + h₁ ∧ Nat.lcm q.2.1 q.2.2 ∣ n + h₂ then g n else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun q _ => mul_sum _ _ _
  rw [hswap]
  refine sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := by
    have h1 := (mem_Icc.mp (mem_filter.mp hn).1).1
    have h2 : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega
  dsimp only
  rw [pairWeight_mul_eq_sum hx hF₁ hG₁ hF₂ hG₂ (show n + h₁ ≠ 0 by omega)
    (show n + h₂ ≠ 0 by omega), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

/-! ### 2. The sum vanishes unless the moduli are coprime -/

lemma le_add_of_dvd_add {p n a c : ℕ} (h1 : p ∣ n + a) (h2 : p ∣ n + c) (hne : a ≠ c) :
    p ≤ a + c := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h3 := Nat.dvd_sub h2 h1
    have e : n + c - (n + a) = c - a := by omega
    rw [e] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  · have h3 := Nat.dvd_sub h1 h2
    have e : n + a - (n + c) = a - c := by omega
    rw [e] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega

lemma coprime_of_dvd_shifts {W D E n a c H : ℕ} (hH : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ W)
    (hD : D.Coprime W) (hDn : D ∣ n + a) (hEn : E ∣ n + c) (hne : a ≠ c) (hac : a + c ≤ H) :
    D.Coprime E := by
  refine Nat.coprime_of_dvd fun p hp hpD hpE => ?_
  have hpH : p ≤ H := (le_add_of_dvd_add (hpD.trans hDn) (hpE.trans hEn) hne).trans hac
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpD, hH p hp hpH⟩ hD

/-- If some `n ≡ c (W)` satisfies the divisibility conditions, then the moduli are coprime to `W`
and to each other, and `n + h₀` is coprime to the combined modulus. -/
lemma coprime_of_mem {W D₁ D₂ n c H h₀ h₁ h₂ : ℕ} (hH : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ W)
    (h01 : h₀ ≠ h₁) (h02 : h₀ ≠ h₂) (h12 : h₁ ≠ h₂) (hsum : h₀ + h₁ + h₂ ≤ H)
    (c0 : (c + h₀).Coprime W) (c1 : (c + h₁).Coprime W) (c2 : (c + h₂).Coprime W)
    (hn : n % W = c % W) (hd1 : D₁ ∣ n + h₁) (hd2 : D₂ ∣ n + h₂) :
    D₁.Coprime W ∧ D₂.Coprime W ∧ D₁.Coprime D₂ ∧ (n + h₀).Coprime (W * D₁ * D₂) := by
  have hmod : n ≡ c [MOD W] := hn
  have hW : ∀ h : ℕ, (c + h).Coprime W → (n + h).Coprime W := by
    intro h hc
    have := (Nat.ModEq.add_right h hmod).gcd_eq
    rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
    rw [this, hc]
  have hD1W : D₁.Coprime W := (hW h₁ c1).coprime_dvd_left hd1
  have hD2W : D₂.Coprime W := (hW h₂ c2).coprime_dvd_left hd2
  refine ⟨hD1W, hD2W, ?_, ?_⟩
  · exact coprime_of_dvd_shifts hH hD1W hd1 hd2 h12 (by omega)
  · have e1 : D₁.Coprime (n + h₀) :=
      coprime_of_dvd_shifts hH hD1W hd1 dvd_rfl h01.symm (by omega)
    have e2 : D₂.Coprime (n + h₀) :=
      coprime_of_dvd_shifts hH hD2W hd2 dvd_rfl h02.symm (by omega)
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (hW h₀ c0) e1.symm) e2.symm

/-! ### 3. The Chinese remainder theorem step -/

/-- In the coprime case the conditions on `n` are a single reduced residue class of `n + h₀`
modulo `W D₁ D₂`. -/
lemma exists_residue {W D₁ D₂ c H h₀ h₁ h₂ : ℕ} (hH : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ W)
    (h01 : h₀ ≠ h₁) (h02 : h₀ ≠ h₂) (h12 : h₁ ≠ h₂) (hsum : h₀ + h₁ + h₂ ≤ H)
    (c0 : (c + h₀).Coprime W) (c1 : (c + h₁).Coprime W) (c2 : (c + h₂).Coprime W)
    (hD1W : D₁.Coprime W) (hD2W : D₂.Coprime W) (hD : D₁.Coprime D₂)
    (hD1 : 0 < D₁) (hD2 : 0 < D₂) :
    ∃ a : ℕ, a.Coprime (W * D₁ * D₂) ∧ ∀ n : ℕ,
      (n % W = c % W ∧ (D₁ ∣ n + h₁ ∧ D₂ ∣ n + h₂)) ↔
        (n + h₀) % (W * D₁ * D₂) = a % (W * D₁ * D₂) := by
  have hr : ∀ h D : ℕ, 0 < D → D ∣ h * (D - 1) + h := by
    intro h D hDpos
    have e : h * (D - 1) + h = h * D := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    rw [e]
    exact dvd_mul_left D h
  have co1 : W.Coprime D₁ := hD1W.symm
  have co2 : (W * D₁).Coprime D₂ := Nat.Coprime.mul_left hD2W.symm hD
  let k := Nat.chineseRemainder co1 c (h₁ * (D₁ - 1))
  let l := Nat.chineseRemainder co2 k.val (h₂ * (D₂ - 1))
  have hlk : l.val ≡ k.val [MOD W * D₁] := l.property.1
  have hlW : l.val ≡ c [MOD W] :=
    (Nat.ModEq.of_dvd (dvd_mul_right W D₁) hlk).trans k.property.1
  have hlD1 : l.val ≡ h₁ * (D₁ - 1) [MOD D₁] :=
    (Nat.ModEq.of_dvd (dvd_mul_left D₁ W) hlk).trans k.property.2
  have hlD2 : l.val ≡ h₂ * (D₂ - 1) [MOD D₂] := l.property.2
  have hn1 : D₁ ∣ l.val + h₁ :=
    ((Nat.ModEq.add_right h₁ hlD1).dvd_iff dvd_rfl).mpr (hr h₁ D₁ hD1)
  have hn2 : D₂ ∣ l.val + h₂ :=
    ((Nat.ModEq.add_right h₂ hlD2).dvd_iff dvd_rfl).mpr (hr h₂ D₂ hD2)
  have hcop := coprime_of_mem hH h01 h02 h12 hsum c0 c1 c2 (n := l.val) hlW hn1 hn2
  refine ⟨l.val + h₀, hcop.2.2.2, fun n => ?_⟩
  constructor
  · rintro ⟨hnW, hd1, hd2⟩
    have e1 : n ≡ l.val [MOD W] := Nat.ModEq.trans hnW hlW.symm
    have e2 : n ≡ l.val [MOD D₁] :=
      Nat.ModEq.add_right_cancel' h₁
        ((Nat.modEq_zero_iff_dvd.mpr hd1).trans (Nat.modEq_zero_iff_dvd.mpr hn1).symm)
    have e3 : n ≡ l.val [MOD D₂] :=
      Nat.ModEq.add_right_cancel' h₂
        ((Nat.modEq_zero_iff_dvd.mpr hd2).trans (Nat.modEq_zero_iff_dvd.mpr hn2).symm)
    have e12 : n ≡ l.val [MOD W * D₁] := (Nat.modEq_and_modEq_iff_modEq_mul co1).mp ⟨e1, e2⟩
    have e123 : n ≡ l.val [MOD W * D₁ * D₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul co2).mp ⟨e12, e3⟩
    exact Nat.ModEq.add_right h₀ e123
  · intro h
    have e : n ≡ l.val [MOD W * D₁ * D₂] := Nat.ModEq.add_right_cancel' h₀ h
    have eW : n ≡ l.val [MOD W] :=
      Nat.ModEq.of_dvd ((dvd_mul_right W D₁).trans (dvd_mul_right _ D₂)) e
    have eD1 : n ≡ l.val [MOD D₁] :=
      Nat.ModEq.of_dvd ((dvd_mul_left D₁ W).trans (dvd_mul_right _ D₂)) e
    have eD2 : n ≡ l.val [MOD D₂] := Nat.ModEq.of_dvd (dvd_mul_left D₂ (W * D₁)) e
    exact ⟨eW.trans hlW, ((Nat.ModEq.add_right h₁ eD1).dvd_iff dvd_rfl).mpr hn1,
      ((Nat.ModEq.add_right h₂ eD2).dvd_iff dvd_rfl).mpr hn2⟩

/-! ### 4. Windows -/

/-- The integers of the window `x + h ≤ m ≤ 2x + h`. -/
noncomputable def window (h : ℕ) (x : ℝ) : Finset ℕ :=
  Icc ⌈x + (h : ℝ)⌉₊ ⌊2 * x + (h : ℝ)⌋₊

lemma windowSum_eq (h : ℕ) (x : ℝ) (f : ℕ → ℝ) : windowSum h x f = ∑ m ∈ window h x, f m := rfl

lemma mem_window {h : ℕ} {x : ℝ} (hx : 0 ≤ x) {m : ℕ} :
    m ∈ window h x ↔ x + (h : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x + (h : ℝ) := by
  have h0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  unfold window
  rw [mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)]

lemma sum_Icc_shift {x : ℝ} (hx : 0 ≤ x) (h : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ Icc ⌈x⌉₊ ⌊2 * x⌋₊, g (n + h) = ∑ m ∈ window h x, g m := by
  unfold window
  rw [Nat.ceil_add_natCast hx, Nat.floor_add_natCast (by linarith : (0 : ℝ) ≤ 2 * x),
    ← Finset.map_add_right_Icc, sum_map]
  rfl

/-- A congruence sum over `n` is a sum over a residue class in the shifted window. -/
lemma progSum_eq_window (b : ℝ → ℕ) {x : ℝ} (hx : 0 ≤ x) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → ℝ) (h₀ Q a : ℕ)
    (hiff : ∀ n : ℕ, (n % sieveParamW x = b x % sieveParamW x ∧ P n) ↔ (n + h₀) % Q = a % Q) :
    progSum b x (fun n => if P n then g (n + h₀) else 0) =
      ∑ m ∈ window h₀ x, if m % Q = a % Q then g m else 0 := by
  rw [← sum_Icc_shift hx h₀ (fun m => if m % Q = a % Q then g m else 0)]
  unfold progSum
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n % sieveParamW x = b x % sieveParamW x
  · rw [if_pos h]
    exact if_congr (by rw [← hiff n]; exact (and_iff_right h).symm) rfl rfl
  · rw [if_neg h, if_neg]
    exact fun h' => h ((hiff n).mpr h').1

lemma window_prog_eq {g : ℕ → ℝ} {S : Finset ℕ} (hS : ∀ m, g m ≠ 0 → m ∈ S) (q a : ℕ) :
    (∑ m ∈ S, if m % q = a % q then g m else 0) =
      discrepancy g q a + (∑ m ∈ S, if m.Coprime q then g m else 0) / (q.totient : ℝ) := by
  rw [discrepancy_eq_finset_sum hS]
  ring

/-! ### 5. The supremum of the discrepancy over reduced classes -/

/-- `sup_{(a, q) = 1} |Δ(g; a (q))|`. -/
noncomputable def discSup (g : ℕ → ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |discrepancy g q a.val.val|

lemma discSup_nonneg (g : ℕ → ℝ) (q : ℕ) : 0 ≤ discSup g q :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma abs_discrepancy_le_discSup (g : ℕ → ℝ) {q a : ℕ} (ha : a.Coprime q) :
    |discrepancy g q a| ≤ discSup g q := by
  have h : discrepancy g q a = discrepancy g q ((ZMod.unitOfCoprime a ha).val.val) := by
    have e : (ZMod.unitOfCoprime a ha).val.val = a % q := by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    rw [e]
    unfold discrepancy
    rw [Nat.mod_mod]
  rw [h]
  exact le_ciSup (f := fun u : (ZMod q)ˣ => |discrepancy g q u.val.val|)
    (Finite.bddAbove_range _) (ZMod.unitOfCoprime a ha)

lemma discSup_le_trivial {g : ℕ → ℝ} {N q : ℕ} {M : ℝ} (hq : 1 ≤ q)
    (hsupp : ∀ n : ℕ, g n ≠ 0 → 1 ≤ n ∧ n ≤ N) (hbound : ∀ n : ℕ, |g n| ≤ M) :
    discSup g q ≤ M * ((N : ℝ) / (q : ℝ) + 1 + (N : ℝ) / (q.totient : ℝ)) :=
  ciSup_le fun _ => discrepancy_trivial_bound hq hsupp hbound

/-! ### 6. Counting quadruples by their modulus, and Cauchy–Schwarz -/

lemma sum_fiber_le (G : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (Qm : (ℕ × ℕ) × (ℕ × ℕ) → ℕ) (N : ℕ)
    (hmaps : ∀ q ∈ G, Qm q ∈ Icc 1 N)
    (hdvd : ∀ q ∈ G, q.1.1 ∣ Qm q ∧ q.1.2 ∣ Qm q ∧ q.2.1 ∣ Qm q ∧ q.2.2 ∣ Qm q)
    (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    ∑ q ∈ G, g (Qm q) ≤ ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ 4 * g m := by
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun m hm => ?_
  have hm0 : m ≠ 0 := by
    have := (mem_Icc.mp hm).1
    omega
  have hsub : G.filter (fun q => Qm q = m) ⊆
      (m.divisors ×ˢ m.divisors) ×ˢ (m.divisors ×ˢ m.divisors) := by
    intro q hq
    obtain ⟨hqG, rfl⟩ := mem_filter.mp hq
    obtain ⟨h1, h2, h3, h4⟩ := hdvd q hqG
    simp only [mem_product, Nat.mem_divisors]
    exact ⟨⟨⟨h1, hm0⟩, ⟨h2, hm0⟩⟩, ⟨h3, hm0⟩, ⟨h4, hm0⟩⟩
  have hcard := card_le_card hsub
  simp only [card_product] at hcard
  have hcard' : (G.filter (fun q => Qm q = m)).card ≤ m.divisors.card ^ 4 :=
    hcard.trans_eq (by ring)
  calc ∑ q ∈ G.filter (fun q => Qm q = m), g (Qm q)
      = ((G.filter (fun q => Qm q = m)).card : ℝ) * g m := by
        rw [sum_congr rfl (fun q hq => by rw [(mem_filter.mp hq).2]), sum_const, nsmul_eq_mul]
    _ ≤ (m.divisors.card : ℝ) ^ 4 * g m := by
        refine mul_le_mul_of_nonneg_right ?_ (hg m)
        exact_mod_cast hcard'

lemma sum_weight_sq_le (s : Finset ℕ) (w S : ℕ → ℝ) (hS : ∀ m, 0 ≤ S m) :
    (∑ m ∈ s, w m * S m) ^ 2 ≤ (∑ m ∈ s, w m ^ 2 * S m) * ∑ m ∈ s, S m := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun m => w m * √(S m)) (fun m => √(S m))
  have e1 : ∀ m, w m * √(S m) * √(S m) = w m * S m := fun m => by
    rw [mul_assoc, Real.mul_self_sqrt (hS m)]
  have e2 : ∀ m, (w m * √(S m)) ^ 2 = w m ^ 2 * S m := fun m => by
    rw [mul_pow, Real.sq_sqrt (hS m)]
  have e3 : ∀ m, √(S m) ^ 2 = S m := fun m => Real.sq_sqrt (hS m)
  simpa only [e1, e2, e3] using h

lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_three.le).trans hx

/-- `1 / φ(q) ≤ 4 log x / q` for `q ≤ x`. -/
lemma inv_totient_le {q : ℕ} {x : ℝ} (hx : 3 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) :
    1 / (q.totient : ℝ) ≤ 4 * Real.log x / q := by
  have hL := one_le_log_of_three_le hx
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hlogq : Real.log q ≤ Real.log x := Real.log_le_log hqpos hqx
  have h := nat_div_totient_le hq
  rw [le_div_iff₀ hqpos, one_div_mul_eq_div]
  linarith

/-- The trivial bound on `sup_a |Δ(g; a (m))|` for a bounded weight on a window. -/
lemma discSup_window_le {g : ℕ → ℝ} {h₀ m : ℕ} {x B₀ : ℝ} (hx : 3 ≤ x) (hh : (h₀ : ℝ) ≤ x)
    (hm : 1 ≤ m) (hmx : (m : ℝ) ≤ x)
    (hsupp : ∀ n : ℕ, g n ≠ 0 → x + (h₀ : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x + (h₀ : ℝ))
    (hbound : ∀ n : ℕ, |g n| ≤ B₀) :
    discSup g m ≤ 16 * B₀ * x * Real.log x / m := by
  have hL := one_le_log_of_three_le hx
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hbound 0)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set N := ⌊2 * x + (h₀ : ℝ)⌋₊ with hN
  have hNx : (N : ℝ) ≤ 3 * x := by
    have h0 : (0 : ℝ) ≤ (h₀ : ℝ) := Nat.cast_nonneg h₀
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 * x + (h₀ : ℝ) by linarith)
    linarith
  have hsupp' : ∀ n : ℕ, g n ≠ 0 → 1 ≤ n ∧ n ≤ N := by
    intro n hn
    obtain ⟨h1, h2⟩ := hsupp n hn
    have h0 : (0 : ℝ) ≤ (h₀ : ℝ) := Nat.cast_nonneg h₀
    refine ⟨?_, Nat.le_floor h2⟩
    have : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  refine (discSup_le_trivial hm hsupp' hbound).trans ?_
  have h1 : (N : ℝ) / (m : ℝ) ≤ 3 * x / m := by gcongr
  have h2 : (1 : ℝ) ≤ x / m := by
    rw [one_le_div hmpos]
    exact hmx
  have h3 : (N : ℝ) / (m.totient : ℝ) ≤ 12 * x * Real.log x / m := by
    have hinv := inv_totient_le hx hm hmx
    calc (N : ℝ) / (m.totient : ℝ) = (N : ℝ) * (1 / (m.totient : ℝ)) := by ring
      _ ≤ (3 * x) * (4 * Real.log x / m) :=
          mul_le_mul hNx hinv (by positivity) (by linarith)
      _ = 12 * x * Real.log x / m := by ring
  have h4 : 4 * x / (m : ℝ) ≤ 4 * x * Real.log x / m := by
    have : 4 * x ≤ 4 * x * Real.log x := by nlinarith
    gcongr
  have htot : (N : ℝ) / (m : ℝ) + 1 + (N : ℝ) / (m.totient : ℝ) ≤ 16 * x * Real.log x / m := by
    calc (N : ℝ) / (m : ℝ) + 1 + (N : ℝ) / (m.totient : ℝ)
        ≤ 3 * x / m + x / m + 12 * x * Real.log x / m := by linarith
      _ = 4 * x / m + 12 * x * Real.log x / m := by ring
      _ ≤ 4 * x * Real.log x / m + 12 * x * Real.log x / m := by linarith
      _ = 16 * x * Real.log x / m := by ring
  calc B₀ * ((N : ℝ) / (m : ℝ) + 1 + (N : ℝ) / (m.totient : ℝ))
      ≤ B₀ * (16 * x * Real.log x / m) := mul_le_mul_of_nonneg_left htot hB0
    _ = 16 * B₀ * x * Real.log x / m := by ring

/-- The divisor-weighted sum of the discrepancies of a weight with a level of distribution is
`O(x (log x)^{-j})` for every `j`. -/
lemma weighted_disc_bound {ϑ : ℝ} (hϑ1 : ϑ < 1) (h₀ : ℕ) (f : ℝ → ℕ → ℝ)
    (hsupp : ∀ᶠ x in atTop, ∀ m : ℕ, f x m ≠ 0 →
      x + (h₀ : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x + (h₀ : ℝ))
    (C : ℝ) (k : ℕ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ x in atTop, ∀ m : ℕ, |f x m| ≤ C * (Real.log x) ^ k)
    (hlevel : HasLevel ϑ f) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in atTop,
      ∑ m ∈ Icc 1 ⌊x ^ ϑ⌋₊, (m.divisors.card : ℝ) ^ 4 * discSup (f x) m ≤
        K * (x / (Real.log x) ^ j) := by
  obtain ⟨C₈, hC₈0, hC₈⟩ := divisor_sum_pow_div_self 8
  have hA : (1 : ℝ) ≤ ((k + 257 + 2 * j : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ k + 257 + 2 * j by omega)
  obtain ⟨CA, hCA0, hCA⟩ := hlevel _ hA
  refine ⟨√(16 * C * C₈ * CA), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (h₀ : ℝ), hsupp, hbound, hCA]
    with x hx3 hxh hs hb hA
  have hL := one_le_log_of_three_le hx3
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  set N := ⌊x ^ ϑ⌋₊ with hNdef
  have hxϑ : x ^ ϑ ≤ x := by
    calc x ^ ϑ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hϑ1.le
      _ = x := Real.rpow_one x
  have hNx : N ≤ ⌊x⌋₊ := Nat.floor_le_floor hxϑ
  have hfirst : ∑ m ∈ Icc 1 N, ((m.divisors.card : ℝ) ^ 4) ^ 2 * discSup (f x) m ≤
      16 * C * x * L ^ (k + 1) * (C₈ * L ^ 256) := by
    have hterm : ∀ m ∈ Icc 1 N, ((m.divisors.card : ℝ) ^ 4) ^ 2 * discSup (f x) m ≤
        16 * C * x * L ^ (k + 1) * ((m.divisors.card : ℝ) ^ 8 / m) := by
      intro m hm
      obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm
      have hmx : (m : ℝ) ≤ x :=
        le_trans ((Nat.le_floor_iff (Real.rpow_nonneg hx0.le ϑ)).mp hmN) hxϑ
      have h := discSup_window_le (g := f x) (h₀ := h₀) hx3 hxh hm1 hmx hs hb
      calc ((m.divisors.card : ℝ) ^ 4) ^ 2 * discSup (f x) m
          ≤ ((m.divisors.card : ℝ) ^ 4) ^ 2 * (16 * (C * L ^ k) * x * L / m) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = 16 * C * x * L ^ (k + 1) * ((m.divisors.card : ℝ) ^ 8 / m) := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hNx)
      (fun _ _ _ => by positivity)) ?_
    have := hC₈ x (by linarith)
    rwa [show (2 : ℕ) ^ 8 = 256 by norm_num] at this
  have hsecond : ∑ m ∈ Icc 1 N, discSup (f x) m ≤ CA * x * (L ^ (k + 257 + 2 * j))⁻¹ := by
    have h := hA
    rw [Real.rpow_neg hL0.le, Real.rpow_natCast] at h
    exact h
  have hsq : (∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ 4 * discSup (f x) m) ^ 2 ≤
      (√(16 * C * C₈ * CA) * (x / L ^ j)) ^ 2 := by
    refine (sum_weight_sq_le (Icc 1 N) (fun m => (m.divisors.card : ℝ) ^ 4)
      (fun m => discSup (f x) m) (fun m => discSup_nonneg _ _)).trans ?_
    refine (mul_le_mul hfirst hsecond (sum_nonneg fun m _ => discSup_nonneg _ _)
      (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow (√(16 * C * C₈ * CA)), Real.sq_sqrt (by positivity)]
    have e1 : L ^ (k + 257 + 2 * j) = L ^ (k + 1) * L ^ 256 * (L ^ j) ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [e1]
    field_simp
  exact (pow_le_pow_iff_left₀ (sum_nonneg fun m _ =>
    mul_nonneg (by positivity) (discSup_nonneg _ _)) (by positivity) two_ne_zero).mp hsq

/-! ### 7. Removing the coprimality condition -/

/-- A weight supported on integers without small prime factors barely notices the condition
`(m, Q) = 1`. -/
lemma abs_coprime_window_sub_le {g : ℕ → ℝ} {h₀ Q : ℕ} {x δ B₀ : ℝ} (hx : 3 ≤ x)
    (hh : (h₀ : ℝ) ≤ x) (hQ : 1 ≤ Q) (hQx : (Q : ℝ) ≤ x) (hB : ∀ m, |g m| ≤ B₀)
    (hrough : ∀ m, g m ≠ 0 → x ^ δ < (m.minFac : ℝ)) :
    |(∑ m ∈ window h₀ x, if m.Coprime Q then g m else 0) - ∑ m ∈ window h₀ x, g m| ≤
      B₀ * (2 * Real.log x) * (3 * x / x ^ δ) := by
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB 0)
  have hx0 : (0 : ℝ) < x := by linarith
  have hxδ : (0 : ℝ) < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  set P := Q.primeFactors.filter (fun p : ℕ => x ^ δ < (p : ℝ)) with hP
  have key : ∀ m : ℕ, |(if m.Coprime Q then g m else 0) - g m| ≤
      ∑ p ∈ P, if p ∣ m then B₀ else 0 := by
    intro m
    have hnonneg : 0 ≤ ∑ p ∈ P, if p ∣ m then B₀ else 0 :=
      sum_nonneg fun p _ => by split_ifs <;> [exact hB0; exact le_rfl]
    by_cases hc : m.Coprime Q
    · rw [if_pos hc, sub_self, abs_zero]
      exact hnonneg
    rw [if_neg hc, zero_sub, abs_neg]
    by_cases hg : g m = 0
    · rw [hg, abs_zero]
      exact hnonneg
    obtain ⟨p, hp, hpm, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpP : p ∈ P := by
      refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpQ, by omega⟩, ?_⟩
      have h1 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
      exact lt_of_lt_of_le (hrough m hg) (by exact_mod_cast h1)
    calc |g m| ≤ B₀ := hB m
      _ = if p ∣ m then B₀ else 0 := by rw [if_pos hpm]
      _ ≤ ∑ p ∈ P, if p ∣ m then B₀ else 0 :=
          single_le_sum (f := fun p => if p ∣ m then B₀ else 0)
            (fun p _ => by split_ifs <;> [exact hB0; exact le_rfl]) hpP
  have hcount : ∀ p ∈ P, (∑ m ∈ window h₀ x, if p ∣ m then B₀ else 0) ≤
      B₀ * (3 * x / x ^ δ) := by
    intro p hp
    have hpδ : x ^ δ < (p : ℝ) := (mem_filter.mp hp).2
    set M := ⌊2 * x + (h₀ : ℝ)⌋₊ with hM
    have h0 : (0 : ℝ) ≤ (h₀ : ℝ) := Nat.cast_nonneg h₀
    have hMx : (M : ℝ) ≤ 3 * x := by
      have := Nat.floor_le (show (0 : ℝ) ≤ 2 * x + (h₀ : ℝ) by linarith)
      linarith
    have hsub : (window h₀ x).filter (fun m => p ∣ m) ⊆ (Ioc 0 M).filter (fun m => p ∣ m) := by
      intro m hm
      obtain ⟨hmw, hpm⟩ := mem_filter.mp hm
      obtain ⟨h1, h2⟩ := (mem_window hx0.le).mp hmw
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, Nat.le_floor h2⟩, hpm⟩
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hcard : ((window h₀ x).filter (fun m => p ∣ m)).card ≤ M / p :=
      (card_le_card hsub).trans_eq (Nat.Ioc_filter_dvd_card_eq_div M p)
    have hcardR : (((window h₀ x).filter (fun m => p ∣ m)).card : ℝ) ≤ 3 * x / x ^ δ := by
      have h1 : (((window h₀ x).filter (fun m => p ∣ m)).card : ℝ) ≤ (M : ℝ) / (p : ℝ) :=
        le_trans (by exact_mod_cast hcard) Nat.cast_div_le
      exact h1.trans (div_le_div₀ (by linarith) hMx hxδ hpδ.le)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hcardR hB0
  have hPcard : (P.card : ℝ) ≤ 2 * Real.log x := by
    have h1 : 2 ^ Q.primeFactors.card ≤ Q := by
      refine le_trans ?_ (Nat.le_of_dvd hQ (Nat.prod_primeFactors_dvd Q))
      exact pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : (2 : ℝ) ^ Q.primeFactors.card ≤ x :=
      le_trans (by exact_mod_cast h1) hQx
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h5 : (P.card : ℝ) ≤ (Q.primeFactors.card : ℝ) := by
      exact_mod_cast card_filter_le _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) Q.primeFactors.card]
  rw [← sum_sub_distrib]
  calc |∑ m ∈ window h₀ x, ((if m.Coprime Q then g m else 0) - g m)|
      ≤ ∑ m ∈ window h₀ x, |(if m.Coprime Q then g m else 0) - g m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ window h₀ x, ∑ p ∈ P, if p ∣ m then B₀ else 0 := sum_le_sum fun m _ => key m
    _ = ∑ p ∈ P, ∑ m ∈ window h₀ x, if p ∣ m then B₀ else 0 := sum_comm
    _ ≤ ∑ _p ∈ P, B₀ * (3 * x / x ^ δ) := sum_le_sum hcount
    _ = (P.card : ℝ) * (B₀ * (3 * x / x ^ δ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log x) * (B₀ * (3 * x / x ^ δ)) := by
        refine mul_le_mul_of_nonneg_right hPcard (mul_nonneg hB0 ?_)
        exact div_nonneg (by linarith) hxδ.le
    _ = B₀ * (2 * Real.log x) * (3 * x / x ^ δ) := by ring

/-! ### 8. Identification with `lemma41Sum` -/

/-- The quadruple `((d₁, d₁'), (d₂, d₂'))` as the pair of tuples `((d₁, d₂), (d₁', d₂'))`. -/
def quadEmb (q : (ℕ × ℕ) × (ℕ × ℕ)) : (Fin 2 → ℕ) × (Fin 2 → ℕ) :=
  (![q.1.1, q.2.1], ![q.1.2, q.2.2])

lemma quadEmb_injective : Function.Injective quadEmb := by
  intro p q h
  unfold quadEmb at h
  have h1 := congrFun (congrArg Prod.fst h) 0
  have h2 := congrFun (congrArg Prod.fst h) 1
  have h3 := congrFun (congrArg Prod.snd h) 0
  have h4 := congrFun (congrArg Prod.snd h) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4
  exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)

lemma lemma41Sum_eq_sum {F₁ G₁ F₂ G₂ : ℝ → ℝ} {x s₁ t₁ s₂ t₂ : ℝ} (hx : 1 < x)
    (hF₁ : ∀ u, s₁ < u → F₁ u = 0) (hG₁ : ∀ u, t₁ < u → G₁ u = 0)
    (hF₂ : ∀ u, s₂ < u → F₂ u = 0) (hG₂ : ∀ u, t₂ < u → G₂ u = 0) :
    lemma41Sum true ![F₁, F₂] ![G₁, G₂] 1 x =
      ∑ q ∈ (quadSet x s₁ t₁ s₂ t₂).filter (fun q =>
          (Nat.lcm q.1.1 q.1.2).Coprime (sieveParamW x) ∧
          (Nat.lcm q.2.1 q.2.2).Coprime (sieveParamW x) ∧
          (Nat.lcm q.1.1 q.1.2).Coprime (Nat.lcm q.2.1 q.2.2)),
        quadCoef F₁ G₁ F₂ G₂ x q /
          (((Nat.lcm q.1.1 q.1.2).totient : ℝ) * ((Nat.lcm q.2.1 q.2.2).totient : ℝ)) := by
  classical
  unfold lemma41Sum
  rw [tsum_eq_sum (s := (quadSet x s₁ t₁ s₂ t₂).image quadEmb),
    sum_image quadEmb_injective.injOn, sum_filter]
  · refine sum_congr rfl fun q hq => ?_
    obtain ⟨⟨h11, h12⟩, h21, h22⟩ := mem_quadSet.mp hq
    have e11 := (mem_Icc.mp h11).1
    have e12 := (mem_Icc.mp h12).1
    have e21 := (mem_Icc.mp h21).1
    have e22 := (mem_Icc.mp h22).1
    refine if_congr ?_ ?_ rfl
    · rw [mul_one]
      constructor
      · rintro ⟨_, hc, hp⟩
        have a := hc 0
        have b := hc 1
        have c := hp (show (0 : Fin 2) ≠ 1 by decide)
        simp only [quadEmb, Matrix.cons_val_zero, Matrix.cons_val_one] at a b c
        exact ⟨a, b, c⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, ?_, ?_⟩
        · intro j
          fin_cases j
          · exact ⟨e11, e12⟩
          · exact ⟨e21, e22⟩
        · intro j
          fin_cases j
          · exact a
          · exact b
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact c
          · exact c.symm
          · exact absurd rfl hij
    · rw [Fin.prod_univ_two]
      simp only [quadEmb, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, quadCoef, coef]
      ring
  · intro p hp
    simp only [if_true]
    split_ifs with hc
    · by_contra hne
      apply hp
      have h0 := (prod_ne_zero_iff.mp hne) 0 (mem_univ _)
      have h1 := (prod_ne_zero_iff.mp hne) 1 (mem_univ _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have a0 := (hc.1 0).1
      have b0 := (hc.1 0).2
      have a1 := (hc.1 1).1
      have b1 := (hc.1 1).2
      have key : ∀ {a b c d e : ℝ}, a * b * c * d / e ≠ 0 → c ≠ 0 ∧ d ≠ 0 := by
        intro a b c d e h
        have h' := (div_ne_zero_iff.mp h).1
        exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h'), right_ne_zero_of_mul h'⟩
      refine mem_image.mpr ⟨((p.1 0, p.2 0), (p.1 1, p.2 1)), mem_quadSet.mpr
        ⟨⟨mem_Icc_of_ne_zero hx hF₁ a0 (key h0).1, mem_Icc_of_ne_zero hx hG₁ b0 (key h0).2⟩,
          mem_Icc_of_ne_zero hx hF₂ a1 (key h1).1, mem_Icc_of_ne_zero hx hG₂ b1 (key h1).2⟩, ?_⟩
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> fin_cases j <;> rfl
    · rfl

/-- The constant of Lemma 4.1 is `pairConst` for test functions. -/
lemma setIntegral_deriv_eq_pairConst {F : ℝ → ℝ} (G : ℝ → ℝ) (hF : IsTestFn F) :
    ∫ t in Set.Ioi (0 : ℝ), deriv F t * deriv G t = pairConst F G := by
  unfold pairConst
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_
  have h1 : 1 < t := by
    obtain ⟨h0, h1⟩ := ht
    by_contra h
    exact h1 ⟨h0, not_lt.mp h⟩
  have : deriv F t = 0 := by
    have : F =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h1] with u hu
      exact hF.2.2 u (le_of_lt hu)
    rw [this.deriv_eq, deriv_const]
  rw [this, zero_mul]

/-! ### 9. Size estimates for the `W`-trick parameters -/

lemma eventually_small_primes_dvd (H : ℕ) :
    ∀ᶠ x in atTop, ∀ p : ℕ, p.Prime → p ≤ H → p ∣ sieveParamW x := by
  have h : Tendsto (fun x : ℝ => ⌊Real.log (Real.log (Real.log x))⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  filter_upwards [h.eventually_ge_atTop H] with x hx p hp hpH
  exact (prime_dvd_sieveParamW_iff x hp).mpr (hpH.trans hx)

/-- The three size bounds used for `W` and `B`. -/
lemma eventually_param_bounds {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in atTop, (sieveParamW x : ℝ) ≤ x ^ η ∧
      (sieveParamW x : ℝ) ≤ (Real.log x) ^ 2 ∧ sieveParamB x ≤ Real.log x := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hη).def one_pos
  filter_upwards [sieveParamW_le_log_log_sq_eventually, h1, eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ)] with x hW h2 hx3 hL3
  have hL := one_le_log_of_three_le hx3
  have hLL : 1 ≤ Real.log (Real.log x) := one_le_log_of_three_le hL3
  have hLLle : Real.log (Real.log x) ≤ Real.log x := Real.log_le_self (by linarith)
  have hW2 : (sieveParamW x : ℝ) ≤ (Real.log x) ^ 2 :=
    hW.trans (pow_le_pow_left₀ (by linarith) hLLle 2)
  refine ⟨?_, hW2, ?_⟩
  · rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_two] at h2
    exact hW2.trans h2
  · unfold sieveParamB
    have hWpos : (0 : ℝ) < sieveParamW x := by exact_mod_cast sieveParamW_pos x
    have hle : ((sieveParamW x).totient : ℝ) / (sieveParamW x : ℝ) ≤ 1 := by
      rw [div_le_one hWpos]
      exact_mod_cast Nat.totient_le _
    exact mul_le_of_le_one_left (by linarith) hle

/-- A lower bound for the normalization. -/
lemma le_scale (e : ℕ) {x : ℝ} (hx : 3 ≤ x) (hW : (sieveParamW x : ℝ) ≤ (Real.log x) ^ 2)
    (hB : sieveParamB x ≤ Real.log x) :
    x / (Real.log x) ^ (e + 4) ≤ (sieveParamB x) ^ (-(2 : ℤ)) * (x / (Real.log x) ^ e) /
      ((sieveParamW x).totient : ℝ) := by
  have hL := one_le_log_of_three_le hx
  have hBpos : 0 < sieveParamB x := sieveParamB_pos_of_one_lt (by linarith)
  have hφpos : (0 : ℝ) < (sieveParamW x).totient := by
    exact_mod_cast Nat.totient_pos.mpr (sieveParamW_pos x)
  have hφ : ((sieveParamW x).totient : ℝ) ≤ (Real.log x) ^ 2 :=
    le_trans (by exact_mod_cast Nat.totient_le _) hW
  have hB2 : (sieveParamB x) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ hBpos.le hB 2
  rw [show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have h1 : ((Real.log x) ^ 2)⁻¹ ≤ ((sieveParamB x) ^ 2)⁻¹ := by
    gcongr
  calc x / (Real.log x) ^ (e + 4)
      = ((Real.log x) ^ 2)⁻¹ * (x / (Real.log x) ^ e) / (Real.log x) ^ 2 := by
        rw [pow_add]
        field_simp
    _ ≤ ((sieveParamB x) ^ 2)⁻¹ * (x / (Real.log x) ^ e) / ((sieveParamW x).totient : ℝ) := by
        refine div_le_div₀ ?_ (mul_le_mul_of_nonneg_right h1 ?_) hφpos hφ
        · exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
            (div_nonneg (by linarith) (pow_nonneg (by linarith) _))
        · exact div_nonneg (by linarith) (pow_nonneg (by linarith) _)

/-! ### 10. The decomposition of the sieve sum -/

/-- The sieve sum is the sum of a discrepancy error, a coprimality error, and the main term
`(∑_{window} f) Σ / φ(W)`, with `Σ` the sum of Lemma 4.1. -/
lemma abs_progSum_sub_main_le
    (h₀ h₁ h₂ : ℕ) (h01 : h₀ ≠ h₁) (h02 : h₀ ≠ h₂) (h12 : h₁ ≠ h₂)
    (b : ℝ → ℕ) (hb : CompatibleResidue b h₀ h₁ h₂)
    (F₁ G₁ F₂ G₂ : ℝ → ℝ) (s₁ t₁ s₂ t₂ M ϑ δ B₀ x : ℝ)
    (hF₁s : ∀ t, s₁ < t → F₁ t = 0) (hG₁s : ∀ t, t₁ < t → G₁ t = 0)
    (hF₂s : ∀ t, s₂ < t → F₂ t = 0) (hG₂s : ∀ t, t₂ < t → G₂ t = 0)
    (hM : ∀ q, |quadCoef F₁ G₁ F₂ G₂ x q| ≤ M)
    (hϑ1 : ϑ < 1) (hx : 3 ≤ x) (hh : (h₀ : ℝ) ≤ x)
    (hH : ∀ p : ℕ, p.Prime → p ≤ h₀ + h₁ + h₂ → p ∣ sieveParamW x)
    (hW : (sieveParamW x : ℝ) ≤ x ^ (ϑ - (s₁ + t₁ + s₂ + t₂)))
    (g : ℕ → ℝ)
    (hsupp : ∀ m : ℕ, g m ≠ 0 → x + (h₀ : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x + (h₀ : ℝ))
    (hB : ∀ m, |g m| ≤ B₀) (hrough : ∀ m, g m ≠ 0 → x ^ δ < (m.minFac : ℝ)) :
    |progSum b x (fun n => g (n + h₀) *
          (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) -
        windowSum h₀ x g * lemma41Sum true ![F₁, F₂] ![G₁, G₂] 1 x /
          ((sieveParamW x).totient : ℝ)| ≤
      M * (∑ m ∈ Icc 1 ⌊x ^ ϑ⌋₊, (m.divisors.card : ℝ) ^ 4 * discSup g m) +
        M * (B₀ * (2 * Real.log x) * (3 * x / x ^ δ) * (4 * Real.log x)) *
          (∑ m ∈ Icc 1 ⌊x ^ ϑ⌋₊, (m.divisors.card : ℝ) ^ 4 / m) := by
  have hx1 : 1 < x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hL := one_le_log_of_three_le hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ((1, 1), (1, 1)))
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB 0)
  set W := sieveParamW x with hWdef
  have hWpos : 0 < W := sieveParamW_pos x
  set Gs := (quadSet x s₁ t₁ s₂ t₂).filter (fun q =>
      (Nat.lcm q.1.1 q.1.2).Coprime W ∧ (Nat.lcm q.2.1 q.2.2).Coprime W ∧
      (Nat.lcm q.1.1 q.1.2).Coprime (Nat.lcm q.2.1 q.2.2)) with hGs
  set c := quadCoef F₁ G₁ F₂ G₂ x with hc
  set Qm : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun q => W * Nat.lcm q.1.1 q.1.2 * Nat.lcm q.2.1 q.2.2
    with hQm
  set T : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun q => progSum b x (fun n =>
    if Nat.lcm q.1.1 q.1.2 ∣ n + h₁ ∧ Nat.lcm q.2.1 q.2.2 ∣ n + h₂ then g (n + h₀) else 0)
    with hT
  set co : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun q =>
    ∑ m ∈ window h₀ x, if m.Coprime (Qm q) then g m else 0 with hco
  set X := windowSum h₀ x g with hX
  -- positivity and size of the moduli
  have hpos : ∀ q ∈ quadSet x s₁ t₁ s₂ t₂,
      0 < Nat.lcm q.1.1 q.1.2 ∧ 0 < Nat.lcm q.2.1 q.2.2 := by
    intro q hq
    obtain ⟨⟨h11, h12⟩, h21, h22⟩ := mem_quadSet.mp hq
    exact ⟨Nat.lcm_pos (mem_Icc.mp h11).1 (mem_Icc.mp h12).1,
      Nat.lcm_pos (mem_Icc.mp h21).1 (mem_Icc.mp h22).1⟩
  have hQpos : ∀ q ∈ quadSet x s₁ t₁ s₂ t₂, 0 < Qm q := fun q hq =>
    Nat.mul_pos (Nat.mul_pos hWpos (hpos q hq).1) (hpos q hq).2
  have hlcm : ∀ (d e : ℕ) (s t : ℝ), d ∈ Icc 1 ⌊x ^ s⌋₊ → e ∈ Icc 1 ⌊x ^ t⌋₊ →
      (Nat.lcm d e : ℝ) ≤ x ^ s * x ^ t := by
    intro d e s t hd he
    obtain ⟨hd1, hds⟩ := mem_Icc.mp hd
    obtain ⟨he1, het⟩ := mem_Icc.mp he
    have h1 : Nat.lcm d e ≤ d * e :=
      Nat.le_of_dvd (Nat.mul_pos hd1 he1) (Nat.lcm_dvd_mul d e)
    have h2 : (d : ℝ) ≤ x ^ s := (Nat.le_floor_iff (Real.rpow_nonneg hx0.le s)).mp hds
    have h3 : (e : ℝ) ≤ x ^ t := (Nat.le_floor_iff (Real.rpow_nonneg hx0.le t)).mp het
    calc (Nat.lcm d e : ℝ) ≤ (d : ℝ) * (e : ℝ) := by exact_mod_cast h1
      _ ≤ x ^ s * x ^ t :=
          mul_le_mul h2 h3 (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le s)
  have hQle : ∀ q ∈ quadSet x s₁ t₁ s₂ t₂, (Qm q : ℝ) ≤ x ^ ϑ := by
    intro q hq
    obtain ⟨⟨h11, h12⟩, h21, h22⟩ := mem_quadSet.mp hq
    have hA := hlcm _ _ _ _ h11 h12
    have hB' := hlcm _ _ _ _ h21 h22
    have e : x ^ ϑ = x ^ (ϑ - (s₁ + t₁ + s₂ + t₂)) * (x ^ s₁ * x ^ t₁) * (x ^ s₂ * x ^ t₂) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring
    rw [e, hQm]
    push_cast
    refine mul_le_mul (mul_le_mul hW hA (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)) hB'
      (Nat.cast_nonneg _) ?_
    exact mul_nonneg (Real.rpow_nonneg hx0.le _)
      (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _))
  have hxϑ : x ^ ϑ ≤ x := by
    calc x ^ ϑ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hϑ1.le
      _ = x := Real.rpow_one x
  have hmaps : ∀ q ∈ Gs, Qm q ∈ Icc 1 ⌊x ^ ϑ⌋₊ := by
    intro q hq
    have hq' := (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨hQpos q hq', Nat.le_floor (hQle q hq')⟩
  have hdvd : ∀ q ∈ Gs, q.1.1 ∣ Qm q ∧ q.1.2 ∣ Qm q ∧ q.2.1 ∣ Qm q ∧ q.2.2 ∣ Qm q := by
    intro q _
    have h1 : Nat.lcm q.1.1 q.1.2 ∣ Qm q := (dvd_mul_left _ W).trans (dvd_mul_right _ _)
    have h2 : Nat.lcm q.2.1 q.2.2 ∣ Qm q := dvd_mul_left _ _
    exact ⟨(Nat.dvd_lcm_left _ _).trans h1, (Nat.dvd_lcm_right _ _).trans h1,
      (Nat.dvd_lcm_left _ _).trans h2, (Nat.dvd_lcm_right _ _).trans h2⟩
  -- only the coprime quadruples contribute
  have hexpand : progSum b x (fun n => g (n + h₀) *
        (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) =
      ∑ q ∈ Gs, c q * T q := by
    rw [progSum_expand b hx1 hF₁s hG₁s hF₂s hG₂s (fun n => g (n + h₀)) h₁ h₂]
    refine (sum_filter_of_ne fun q hq hne => ?_).symm
    have hTne : T q ≠ 0 := right_ne_zero_of_mul hne
    simp only [hT, progSum] at hTne
    obtain ⟨n, hn, hne'⟩ := exists_ne_zero_of_sum_ne_zero hTne
    split_ifs at hne' with hdiv
    · have hcop := coprime_of_mem hH h01 h02 h12 le_rfl (hb x).1 (hb x).2.1 (hb x).2.2
        (mem_filter.mp hn).2 hdiv.1 hdiv.2
      exact ⟨hcop.1, hcop.2.1, hcop.2.2.1⟩
    · exact absurd rfl hne'
  -- each surviving congruence sum is a discrepancy plus a mean
  have hE : ∀ q ∈ Gs, |T q - co q / ((Qm q).totient : ℝ)| ≤ discSup g (Qm q) := by
    intro q hq
    obtain ⟨hq', hD1, hD2, hD⟩ := mem_filter.mp hq
    obtain ⟨a, ha, hiff⟩ := exists_residue hH h01 h02 h12 le_rfl (hb x).1 (hb x).2.1 (hb x).2.2
      hD1 hD2 hD (hpos q hq').1 (hpos q hq').2
    have h1 : T q = ∑ m ∈ window h₀ x, if m % Qm q = a % Qm q then g m else 0 :=
      progSum_eq_window b hx0.le
        (fun n => Nat.lcm q.1.1 q.1.2 ∣ n + h₁ ∧ Nat.lcm q.2.1 q.2.2 ∣ n + h₂) g h₀ (Qm q) a hiff
    have h2 := window_prog_eq (g := g) (S := window h₀ x)
      (fun m hm => (mem_window hx0.le).mpr (hsupp m hm)) (Qm q) a
    have h3 : T q - co q / ((Qm q).totient : ℝ) = discrepancy g (Qm q) a := by
      rw [h1, h2]
      simp only [hco]
      ring
    rw [h3]
    exact abs_discrepancy_le_discSup g ha
  -- the main term
  have hsigma : lemma41Sum true ![F₁, F₂] ![G₁, G₂] 1 x =
      ∑ q ∈ Gs, c q /
        (((Nat.lcm q.1.1 q.1.2).totient : ℝ) * ((Nat.lcm q.2.1 q.2.2).totient : ℝ)) :=
    lemma41Sum_eq_sum hx1 hF₁s hG₁s hF₂s hG₂s
  have htot : ∀ q ∈ Gs, ((Qm q).totient : ℝ) = (W.totient : ℝ) *
      (((Nat.lcm q.1.1 q.1.2).totient : ℝ) * ((Nat.lcm q.2.1 q.2.2).totient : ℝ)) := by
    intro q hq
    obtain ⟨_, hD1, hD2, hD⟩ := mem_filter.mp hq
    have co1 : W.Coprime (Nat.lcm q.1.1 q.1.2) := hD1.symm
    have co2 : (W * Nat.lcm q.1.1 q.1.2).Coprime (Nat.lcm q.2.1 q.2.2) :=
      Nat.Coprime.mul_left hD2.symm hD
    simp only [hQm]
    rw [Nat.totient_mul co2, Nat.totient_mul co1]
    push_cast
    ring
  have hmain : X * lemma41Sum true ![F₁, F₂] ![G₁, G₂] 1 x / (W.totient : ℝ) =
      ∑ q ∈ Gs, c q * (X / ((Qm q).totient : ℝ)) := by
    rw [hsigma, mul_sum, sum_div]
    refine sum_congr rfl fun q hq => ?_
    rw [htot q hq]
    ring
  have hdecomp : progSum b x (fun n => g (n + h₀) *
          (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) -
        X * lemma41Sum true ![F₁, F₂] ![G₁, G₂] 1 x / (W.totient : ℝ) =
      (∑ q ∈ Gs, c q * (T q - co q / ((Qm q).totient : ℝ))) +
        ∑ q ∈ Gs, c q * ((co q - X) / ((Qm q).totient : ℝ)) := by
    rw [hexpand, hmain, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc |∑ q ∈ Gs, c q * (T q - co q / ((Qm q).totient : ℝ))|
        ≤ ∑ q ∈ Gs, |c q * (T q - co q / ((Qm q).totient : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Gs, M * discSup g (Qm q) := by
          refine sum_le_sum fun q hq => ?_
          rw [abs_mul]
          exact mul_le_mul (hM q) (hE q hq) (abs_nonneg _) hM0
      _ = M * ∑ q ∈ Gs, discSup g (Qm q) := (mul_sum _ _ _).symm
      _ ≤ M * (∑ m ∈ Icc 1 ⌊x ^ ϑ⌋₊, (m.divisors.card : ℝ) ^ 4 * discSup g m) :=
          mul_le_mul_of_nonneg_left
            (sum_fiber_le Gs Qm _ hmaps hdvd (discSup g) (discSup_nonneg g)) hM0
  · set K := B₀ * (2 * Real.log x) * (3 * x / x ^ δ) * (4 * Real.log x) with hK
    have hK0 : 0 ≤ K := by
      have hxδ : (0 : ℝ) < x ^ δ := Real.rpow_pos_of_pos hx0 δ
      have h1 : 0 ≤ 3 * x / x ^ δ := div_nonneg (by linarith) hxδ.le
      exact mul_nonneg (mul_nonneg (mul_nonneg hB0 (by linarith)) h1) (by linarith)
    calc |∑ q ∈ Gs, c q * ((co q - X) / ((Qm q).totient : ℝ))|
        ≤ ∑ q ∈ Gs, |c q * ((co q - X) / ((Qm q).totient : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Gs, M * K * (1 / (Qm q : ℝ)) := by
          refine sum_le_sum fun q hq => ?_
          have hq' := (mem_filter.mp hq).1
          have hQx : (Qm q : ℝ) ≤ x := (hQle q hq').trans hxϑ
          have h1 : |co q - X| ≤ B₀ * (2 * Real.log x) * (3 * x / x ^ δ) :=
            abs_coprime_window_sub_le hx hh (hQpos q hq') hQx hB hrough
          have h2 := inv_totient_le hx (hQpos q hq') hQx
          have h3 : |(co q - X) / ((Qm q).totient : ℝ)| ≤ K * (1 / (Qm q : ℝ)) := by
            rw [abs_div, Nat.abs_cast, div_eq_mul_one_div]
            calc |co q - X| * (1 / ((Qm q).totient : ℝ))
                ≤ (B₀ * (2 * Real.log x) * (3 * x / x ^ δ)) *
                    (4 * Real.log x / (Qm q : ℝ)) :=
                  mul_le_mul h1 h2 (by positivity) ((abs_nonneg _).trans h1)
              _ = K * (1 / (Qm q : ℝ)) := by
                  rw [hK]
                  ring
          rw [abs_mul, mul_assoc]
          exact mul_le_mul (hM q) h3 (abs_nonneg _) hM0
      _ = M * K * ∑ q ∈ Gs, (1 / (Qm q : ℝ)) := (mul_sum _ _ _).symm
      _ ≤ M * K * ∑ m ∈ Icc 1 ⌊x ^ ϑ⌋₊, (m.divisors.card : ℝ) ^ 4 * (1 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sum_fiber_le Gs Qm _ hmaps hdvd (fun m => 1 / (m : ℝ)) (fun m => by positivity))
            (mul_nonneg hM0 hK0)
      _ = M * K * ∑ m ∈ Icc 1 ⌊x ^ ϑ⌋₊, (m.divisors.card : ℝ) ^ 4 / m := by
          refine congrArg _ (sum_congr rfl fun m _ => ?_)
          rw [mul_one_div]

end LevelSieve

open LevelSieve

/-! ### 11. The main theorems -/

/-- A weight with level of distribution `ϑ`, supported on integers without small prime factors,
can be inserted at the shift `h₀` of a two-dimensional sieve sum. -/
theorem tendsto_progSum_of_hasLevel
    {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hS : SieveSumAsymptotic)
    (h₀ h₁ h₂ : ℕ) (h01 : h₀ ≠ h₁) (h02 : h₀ ≠ h₂) (h12 : h₁ ≠ h₂)
    (hadm : IsAdmissibleTuple {h₀, h₁, h₂}) (b : ℝ → ℕ) (hb : CompatibleResidue b h₀ h₁ h₂)
    (F₁ G₁ F₂ G₂ : ℝ → ℝ) (s₁ t₁ s₂ t₂ : ℝ)
    (hF₁ : IsTestFn F₁) (hG₁ : IsTestFn G₁) (hF₂ : IsTestFn F₂) (hG₂ : IsTestFn G₂)
    (hs₁ : 0 ≤ s₁) (ht₁ : 0 ≤ t₁) (hs₂ : 0 ≤ s₂) (ht₂ : 0 ≤ t₂)
    (hF₁s : ∀ t, s₁ < t → F₁ t = 0) (hG₁s : ∀ t, t₁ < t → G₁ t = 0)
    (hF₂s : ∀ t, s₂ < t → F₂ t = 0) (hG₂s : ∀ t, t₂ < t → G₂ t = 0)
    (hsum : s₁ + t₁ + s₂ + t₂ < ϑ)
    (f : ℝ → ℕ → ℝ) (e : ℕ) (κ : ℝ)
    (hsupp : ∀ᶠ x in atTop, ∀ m : ℕ, f x m ≠ 0 →
      x + (h₀ : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x + (h₀ : ℝ))
    (hbound : ∃ C L : ℝ, ∀ᶠ x in atTop, ∀ m : ℕ, |f x m| ≤ C * (Real.log x) ^ L)
    (hrough : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in atTop, ∀ m : ℕ, f x m ≠ 0 → x ^ δ < (Nat.minFac m : ℝ))
    (hlevel : HasLevel ϑ f)
    (hmean : Tendsto (fun x : ℝ => windowSum h₀ x (f x) / (x / (Real.log x) ^ e)) atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ =>
      progSum b x (fun n => f x (n + h₀) *
          (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) /
        ((sieveParamB x) ^ (-(2 : ℤ)) * (x / (Real.log x) ^ e) /
          ((sieveParamW x).totient : ℝ)))
      atTop (𝓝 (κ * (pairConst F₁ G₁ * pairConst F₂ G₂))) := by
  -- the test functions are bounded
  have hbdd : ∀ F : ℝ → ℝ, IsTestFn F → ∃ M : ℝ, ∀ t, |F t| ≤ M := by
    intro F hF
    obtain ⟨M, hM⟩ := hF.2.1.exists_bound_of_continuous hF.1.continuous
    exact ⟨M, fun t => by simpa [Real.norm_eq_abs] using hM t⟩
  obtain ⟨M₁, hM₁⟩ := hbdd F₁ hF₁
  obtain ⟨M₂, hM₂⟩ := hbdd G₁ hG₁
  obtain ⟨M₃, hM₃⟩ := hbdd F₂ hF₂
  obtain ⟨M₄, hM₄⟩ := hbdd G₂ hG₂
  set M := M₁ * M₂ * (M₃ * M₄) with hMdef
  have hM : ∀ x q, |quadCoef F₁ G₁ F₂ G₂ x q| ≤ M := by
    intro x q
    have h1 := abs_coef_le hM₁ x q.1.1
    have h2 := abs_coef_le hM₂ x q.1.2
    have h3 := abs_coef_le hM₃ x q.2.1
    have h4 := abs_coef_le hM₄ x q.2.2
    have n1 : 0 ≤ M₁ := (abs_nonneg _).trans h1
    have n2 : 0 ≤ M₂ := (abs_nonneg _).trans h2
    have n3 : 0 ≤ M₃ := (abs_nonneg _).trans h3
    unfold quadCoef
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) n1)
      (mul_le_mul h3 h4 (abs_nonneg _) n3) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg n1 n2)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ((1, 1), (1, 1)))
  -- the bound on `f` with a natural exponent
  obtain ⟨C₀, L₀, hb₀⟩ := hbound
  set k := ⌈L₀⌉₊ with hk
  set C := |C₀| with hC
  have hC0 : 0 ≤ C := abs_nonneg _
  have hbnd : ∀ᶠ x in atTop, ∀ m : ℕ, |f x m| ≤ C * (Real.log x) ^ k := by
    filter_upwards [hb₀, eventually_ge_atTop (3 : ℝ)] with x hx hx3 m
    have hL := one_le_log_of_three_le hx3
    have hL0 : (0 : ℝ) ≤ Real.log x := by linarith
    refine (hx m).trans (mul_le_mul (le_abs_self _) ?_ (Real.rpow_nonneg hL0 _) hC0)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil _)
  obtain ⟨δ, hδ, hr⟩ := hrough
  obtain ⟨K₁, hK₁0, hK₁⟩ := weighted_disc_bound hϑ1 h₀ f hsupp C k hC0 hbnd hlevel (e + 5)
  obtain ⟨C₄, hC₄0, hC₄⟩ := divisor_sum_pow_div_self 4
  set K₂ := 24 * M * C * C₄ with hK₂
  set η := ϑ - (s₁ + t₁ + s₂ + t₂) with hη
  have hη0 : 0 < η := by
    rw [hη]
    linarith
  -- the main term
  have hsig : Tendsto (fun x : ℝ => lemma41Sum true ![F₁, F₂] ![G₁, G₂] 1 x /
      (sieveParamB x) ^ (-(2 : ℤ))) atTop (𝓝 (pairConst F₁ G₁ * pairConst F₂ G₂)) := by
    have h := hS ![F₁, F₂] ![G₁, G₂] (by
      intro j
      fin_cases j
      · exact ⟨hF₁.1, hF₁.2.1, hG₁.1, hG₁.2.1⟩
      · exact ⟨hF₂.1, hF₂.2.1, hG₂.1, hG₂.2.1⟩)
    rw [Fin.prod_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rwa [setIntegral_deriv_eq_pairConst G₁ hF₁, setIntegral_deriv_eq_pairConst G₂ hF₂] at h
  have hmainlim := hmean.mul hsig
  -- the error term
  have herr : Tendsto (fun x : ℝ => M * K₁ / Real.log x +
      K₂ * ((Real.log x) ^ (((k + 22 + e : ℕ) : ℝ)) / x ^ δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => M * K₁ / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 := ((isLittleO_log_rpow_rpow_atTop (((k + 22 + e : ℕ) : ℝ)) hδ
      ).tendsto_div_nhds_zero).const_mul K₂
    have := h1.add h2
    rwa [mul_zero, add_zero] at this
  have hdiff : Tendsto (fun x : ℝ =>
      progSum b x (fun n => f x (n + h₀) *
            (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) /
          ((sieveParamB x) ^ (-(2 : ℤ)) * (x / (Real.log x) ^ e) /
            ((sieveParamW x).totient : ℝ)) -
        windowSum h₀ x (f x) / (x / (Real.log x) ^ e) *
          (lemma41Sum true ![F₁, F₂] ![G₁, G₂] 1 x / (sieveParamB x) ^ (-(2 : ℤ))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (h₀ : ℝ),
      eventually_small_primes_dvd (h₀ + h₁ + h₂), eventually_param_bounds hη0, hbnd, hsupp, hr, hK₁]
      with x hx3 hxh hH hpar hb' hs' hr' hK
    obtain ⟨hWη, hW2, hBL⟩ := hpar
    have hx0 : (0 : ℝ) < x := by linarith
    have hx1 : (1 : ℝ) < x := by linarith
    have hL := one_le_log_of_three_le hx3
    have hL0 : (0 : ℝ) < Real.log x := by linarith
    set R := progSum b x (fun n => f x (n + h₀) *
      (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) with hR
    set Sg := lemma41Sum true ![F₁, F₂] ![G₁, G₂] 1 x with hSg
    set X := windowSum h₀ x (f x) with hX
    have hkey := abs_progSum_sub_main_le h₀ h₁ h₂ h01 h02 h12 b hb F₁ G₁ F₂ G₂ s₁ t₁ s₂ t₂ M ϑ δ
      (C * (Real.log x) ^ k) x hF₁s hG₁s hF₂s hG₂s (hM x) hϑ1 hx3 hxh hH hWη (f x) hs' hb' hr'
    rw [← hR, ← hSg, ← hX] at hkey
    set L := Real.log x with hLdef
    have hxδ : (0 : ℝ) < x ^ δ := Real.rpow_pos_of_pos hx0 δ
    have hBpos : 0 < sieveParamB x := sieveParamB_pos_of_one_lt hx1
    have hBz : (sieveParamB x) ^ (-(2 : ℤ)) ≠ 0 := (zpow_pos hBpos _).ne'
    have hφpos : (0 : ℝ) < (sieveParamW x).totient := by
      exact_mod_cast Nat.totient_pos.mpr (sieveParamW_pos x)
    have hsc := le_scale e hx3 hW2 hBL
    rw [← hLdef] at hsc
    set sc := (sieveParamB x) ^ (-(2 : ℤ)) * (x / L ^ e) / ((sieveParamW x).totient : ℝ) with hscdef
    have hsc0 : 0 < sc := lt_of_lt_of_le (div_pos hx0 (pow_pos hL0 _)) hsc
    have hsplit : R / sc - X / (x / L ^ e) * (Sg / (sieveParamB x) ^ (-(2 : ℤ))) =
        (R - X * Sg / ((sieveParamW x).totient : ℝ)) / sc := by
      have h1 : (X * Sg / ((sieveParamW x).totient : ℝ)) / sc =
          X / (x / L ^ e) * (Sg / (sieveParamB x) ^ (-(2 : ℤ))) := by
        have hLe : L ^ e ≠ 0 := (pow_pos hL0 _).ne'
        have hφ0 : ((sieveParamW x).totient : ℝ) ≠ 0 := hφpos.ne'
        have hx' : x ≠ 0 := hx0.ne'
        rw [hscdef]
        field_simp
      rw [sub_div, h1]
    rw [hsplit, Real.norm_eq_abs, abs_div, abs_of_pos hsc0, div_le_iff₀ hsc0]
    have hC4x : ∑ m ∈ Icc 1 ⌊x ^ ϑ⌋₊, (m.divisors.card : ℝ) ^ 4 / m ≤ C₄ * L ^ 16 := by
      have hxϑ : x ^ ϑ ≤ x := by
        calc x ^ ϑ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hϑ1.le
          _ = x := Real.rpow_one x
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (Nat.floor_le_floor hxϑ)) (fun _ _ _ => by positivity)) ?_
      have := hC₄ x (by linarith)
      rwa [show (2 : ℕ) ^ 4 = 16 by norm_num] at this
    have hE1 : M * (∑ m ∈ Icc 1 ⌊x ^ ϑ⌋₊, (m.divisors.card : ℝ) ^ 4 * discSup (f x) m) ≤
        M * K₁ / L * sc := by
      refine (mul_le_mul_of_nonneg_left hK hM0).trans ?_
      have h1 : M * (K₁ * (x / L ^ (e + 5))) = M * K₁ / L * (x / L ^ (e + 4)) := by
        rw [show e + 5 = (e + 4) + 1 from rfl, pow_succ]
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hsc (div_nonneg (mul_nonneg hM0 hK₁0) hL0.le)
    have hE2 : M * (C * L ^ k * (2 * L) * (3 * x / x ^ δ) * (4 * L)) *
          (∑ m ∈ Icc 1 ⌊x ^ ϑ⌋₊, (m.divisors.card : ℝ) ^ 4 / m) ≤
        K₂ * (L ^ (((k + 22 + e : ℕ) : ℝ)) / x ^ δ) * sc := by
      have h0 : 0 ≤ M * (C * L ^ k * (2 * L) * (3 * x / x ^ δ) * (4 * L)) := by
        have : 0 ≤ 3 * x / x ^ δ := div_nonneg (by linarith) hxδ.le
        positivity
      refine (mul_le_mul_of_nonneg_left hC4x h0).trans ?_
      have h1 : M * (C * L ^ k * (2 * L) * (3 * x / x ^ δ) * (4 * L)) * (C₄ * L ^ 16) =
          K₂ * (L ^ (k + 22 + e) / x ^ δ) * (x / L ^ (e + 4)) := by
        have e1 : L ^ (k + 22 + e) = L ^ k * L * L * L ^ 16 * L ^ (e + 4) := by
          rw [← pow_succ, ← pow_succ, ← pow_add, ← pow_add]
          congr 1
          omega
        have hLe : L ^ (e + 4) ≠ 0 := (pow_pos hL0 _).ne'
        rw [e1, hK₂]
        field_simp
        ring
      rw [h1, Real.rpow_natCast]
      refine mul_le_mul_of_nonneg_left hsc (mul_nonneg ?_ (div_nonneg (pow_nonneg hL0.le _) hxδ.le))
      rw [hK₂]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) hC0) hC₄0.le
    calc |R - X * Sg / ((sieveParamW x).totient : ℝ)|
        ≤ _ := hkey
      _ ≤ M * K₁ / L * sc + K₂ * (L ^ (((k + 22 + e : ℕ) : ℝ)) / x ^ δ) * sc :=
          add_le_add hE1 hE2
      _ = (M * K₁ / L + K₂ * (L ^ (((k + 22 + e : ℕ) : ℝ)) / x ^ δ)) * sc := by ring
  have := hdiff.add hmainlim
  rw [zero_add] at this
  exact this.congr fun x => sub_add_cancel _ _

/-- Polymath8b Theorem 3.5 for `k = 3`. -/
theorem primeAsymptotic_of_thetaLevel {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hS : SieveSumAsymptotic) (hθ : ThetaLevel ϑ) (hPNT : ChebyshevWindow) :
    PrimeAsymptotic ϑ := by
  intro h₀ h₁ h₂ h01 h02 h12 hadm b hb F₁ G₁ F₂ G₂ s₁ t₁ s₂ t₂ hF₁ hG₁ hF₂ hG₂ hs₁ ht₁ hs₂ ht₂
    hF₁s hG₁s hF₂s hG₂s hsum
  have hsupp : ∀ᶠ x in atTop, ∀ m : ℕ, thetaWindow h₀ x m ≠ 0 →
      x + (h₀ : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x + (h₀ : ℝ) := by
    refine Eventually.of_forall fun x m hm => ?_
    unfold thetaWindow at hm
    split_ifs at hm with h
    · exact h
    · exact absurd rfl hm
  have hbound : ∃ C L : ℝ, ∀ᶠ x in atTop, ∀ m : ℕ, |thetaWindow h₀ x m| ≤ C * (Real.log x) ^ L := by
    refine ⟨2, 1, ?_⟩
    filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (h₀ : ℝ)] with x hx3 hxh m
    have hL := one_le_log_of_three_le hx3
    have h0 : (0 : ℝ) ≤ (h₀ : ℝ) := Nat.cast_nonneg h₀
    have hlog : Real.log (2 * x + (h₀ : ℝ)) ≤ 2 * Real.log x := by
      have h1 : 2 * x + (h₀ : ℝ) ≤ x ^ 2 := by nlinarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      exact_mod_cast h2
    rw [Real.rpow_one]
    unfold thetaWindow
    split_ifs with h
    · rw [abs_of_nonneg (chebyshevTheta_nonneg m)]
      exact (chebyshevTheta_le_log (by linarith) h.2).trans hlog
    · rw [abs_zero]
      linarith
  have hrough : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in atTop, ∀ m : ℕ, thetaWindow h₀ x m ≠ 0 →
      x ^ δ < (Nat.minFac m : ℝ) := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx m hm
    unfold thetaWindow at hm
    split_ifs at hm with h
    · have hp : m.Prime := by
        by_contra hnp
        exact hm (by simp [chebyshevTheta, hnp])
      have h0 : (0 : ℝ) ≤ (h₀ : ℝ) := Nat.cast_nonneg h₀
      have h1 : x ^ (1 / 2 : ℝ) < x ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)
      rw [Real.rpow_one] at h1
      rw [hp.minFac_eq]
      linarith [h.1]
    · exact absurd rfl hm
  have hmean : Tendsto (fun x : ℝ => windowSum h₀ x (thetaWindow h₀ x) / (x / (Real.log x) ^ 0))
      atTop (𝓝 1) := by
    refine (hPNT h₀).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h1 : windowSum h₀ x (thetaWindow h₀ x) = windowSum h₀ x chebyshevTheta := by
      rw [windowSum_eq, windowSum_eq]
      refine sum_congr rfl fun m hm => ?_
      unfold thetaWindow
      rw [if_pos ((mem_window hx).mp hm)]
    rw [h1, pow_zero, div_one]
  have key := tendsto_progSum_of_hasLevel hϑ0 hϑ1 hS h₀ h₁ h₂ h01 h02 h12 hadm b hb F₁ G₁ F₂ G₂
    s₁ t₁ s₂ t₂ hF₁ hG₁ hF₂ hG₂ hs₁ ht₁ hs₂ ht₂ hF₁s hG₁s hF₂s hG₂s hsum (thetaWindow h₀) 0 1
    hsupp hbound hrough (hθ h₀) hmean
  rw [one_mul] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have h1 : progSum b x (fun n => thetaWindow h₀ x (n + h₀) *
        (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) =
      progSum b x (fun n => chebyshevTheta (n + h₀) *
        (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))) := by
    unfold progSum
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have e1 : x ≤ (n : ℝ) := Nat.ceil_le.mp hn1
    have e2 : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith)).mp hn2
    have : thetaWindow h₀ x (n + h₀) = chebyshevTheta (n + h₀) := by
      unfold thetaWindow
      rw [if_pos]
      push_cast
      exact ⟨by linarith, by linarith⟩
    dsimp only
    rw [this]
  rw [h1, pow_zero, div_one]

end GEHPrimeGaps
