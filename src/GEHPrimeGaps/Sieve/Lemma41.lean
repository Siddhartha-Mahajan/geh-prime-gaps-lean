/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Arithmetic.Admissible
public import GEHPrimeGaps.Sieve.FourierRep
public import GEHPrimeGaps.Sieve.Interfaces
public import GEHPrimeGaps.Sieve.Lemma41Defs

/-!
# Polymath8b §4.0 Lemma 4.1 (Sieve sum asymptotic)

Proves Polymath8b Lemma 4.1 (eq. (36)) for both `[d_j, d_j']` (`useTotient = false`) and
`φ([d_j, d_j'])` (`useTotient = true`) denominators, uniformly in all `N : ℕ` satisfying
`1 ≤ N`, `N.Coprime (sieveParamW x)`, and `Real.log N ≤ C * (Real.log x) ^ K`.

Main results:
* `lemma41Sum`: the pairwise-coprime Möbius sieve sum from eq. (36).
* `lemma_4_1_uniform`: uniform asymptotic in `N` with `1 ≤ N`, `N.Coprime (W x)`,
  `Real.log N ≤ C * (Real.log x) ^ K`.
* `lemma_4_1`: `Tendsto` corollary for any sequence `N : ℝ → ℕ` with polynomial-in-`log x`
  bound on `log (N x)`.
* `lemma_4_1_N_one`: specialization to `N = 1`.
* `GEHPrimeGaps.sieveSumAsymptotic`: the interface proposition `SieveSumAsymptotic`.
-/

@[expose] public section

open Filter MeasureTheory Finset Real Complex
open scoped Topology ContDiff

namespace GEHPrimeGaps.Sieve

/-! ### 1. Denominator and sum definition -/

/-- Sieve denominator: `n` when `useTotient = false`, `φ(n)` when `useTotient = true`. -/
def sieveDenom (useTotient : Bool) (n : ℕ) : ℕ :=
  if useTotient then n.totient else n

@[simp]
lemma sieveDenom_one (useTotient : Bool) : sieveDenom useTotient 1 = 1 := by
  cases useTotient <;> simp [sieveDenom]

lemma sieveDenom_mul_of_coprime (useTotient : Bool) {m n : ℕ} (h : m.Coprime n) :
    sieveDenom useTotient (m * n) = sieveDenom useTotient m * sieveDenom useTotient n := by
  cases useTotient
  · simp [sieveDenom]
  · simp [sieveDenom, Nat.totient_mul h]

lemma sieveDenom_pos (useTotient : Bool) {n : ℕ} (hn : 1 ≤ n) :
    0 < sieveDenom useTotient n := by
  cases useTotient
  · simpa [sieveDenom] using Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  · exact Nat.totient_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)

lemma sieveDenom_prime (useTotient : Bool) {p : ℕ} (hp : p.Prime) :
    sieveDenom useTotient p = if useTotient then p - 1 else p := by
  cases useTotient <;> simp [sieveDenom, Nat.totient_prime hp]

lemma sieveDenom_inv_le (useTotient : Bool) {p : ℕ} (hp : p.Prime) :
    (sieveDenom useTotient p : ℝ)⁻¹ ≤ 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  cases useTotient
  · simp only [sieveDenom, Bool.false_eq_true, ↓reduceIte]
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  · simp only [sieveDenom, ↓reduceIte, Nat.totient_prime hp]
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    calc ((p : ℝ) - 1)⁻¹ ≤ ((p : ℝ) / 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ = 2 / (p : ℝ) := by rw [inv_div]

lemma sieveDenom_inv_sub_inv_le (useTotient : Bool) {p : ℕ} (hp : p.Prime) :
    |(sieveDenom useTotient p : ℝ)⁻¹ - (p : ℝ)⁻¹| ≤ 2 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  cases useTotient
  · simp only [sieveDenom, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]
    positivity
  · simp only [sieveDenom, ↓reduceIte, Nat.totient_prime hp]
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have hdiff : ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp_ne, hp1_ne]; ring
    rw [hdiff, abs_of_pos (div_pos one_pos (mul_pos (by linarith) (by linarith)))]
    calc 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) * ((p : ℝ) / 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      _ = 2 / (p : ℝ) ^ 2 := by ring

/-! ### 2. Multiplicative Dirichlet series and Euler product -/

/-- General summand of the Dirichlet series `K(s, s')` in Polymath8b eq. (38). -/
noncomputable def eulerTerm (useTotient : Bool) {k : ℕ} (M : ℕ)
    (s s' : Fin k → ℂ) (q : (Fin k → ℕ) × (Fin k → ℕ)) : ℂ :=
  open Classical in
  if eulerCond M q then
    ∏ j : Fin k,
      (ArithmeticFunction.moebius (q.1 j) : ℂ) * (ArithmeticFunction.moebius (q.2 j) : ℂ) /
      ((sieveDenom useTotient (Nat.lcm (q.1 j) (q.2 j)) : ℂ) *
        (q.1 j : ℂ) ^ (s j) * (q.2 j : ℂ) ^ (s' j))
  else 0

/-- The global Dirichlet series `K(s, s')` in Polymath8b eq. (38). -/
noncomputable def eulerGlobal (useTotient : Bool) {k : ℕ} (M : ℕ)
    (s s' : Fin k → ℂ) : ℂ :=
  ∑' q : (Fin k → ℕ) × (Fin k → ℕ), eulerTerm useTotient M s s' q

/-- The local Euler factor `K_p(s, s')` at a prime `p` (eq. (39)). -/
noncomputable def localFactor (useTotient : Bool) {k : ℕ} (p : ℕ)
    (s s' : Fin k → ℂ) : ℂ :=
  1 + (sieveDenom useTotient p : ℂ)⁻¹ *
    ∑ j : Fin k, (-(p : ℂ) ^ (-s j) - (p : ℂ) ^ (-s' j) + (p : ℂ) ^ (-s j - s' j))

/-- The zeta main factor at a prime `p` (eq. (40)). -/
noncomputable def mainFactor {k : ℕ} (p : ℕ) (s s' : Fin k → ℂ) : ℂ :=
  ∏ j : Fin k,
    (1 - (p : ℂ) ^ (-(1 + s j))) * (1 - (p : ℂ) ^ (-(1 + s' j))) /
    (1 - (p : ℂ) ^ (-(1 + s j + s' j)))

private lemma norm_nat_cpow_eq (n : ℕ) (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'), Complex.norm_exp,
      Real.rpow_def_of_pos hn_pos]
  congr 1
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simp [Complex.ofReal_log hn_pos.le]
  rw [hlog, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

private lemma lcm_prod_pos {k : ℕ} {q : (Fin k → ℕ) × (Fin k → ℕ)}
    (hq : ∀ j, 1 ≤ q.1 j ∧ 1 ≤ q.2 j) :
    1 ≤ ∏ j : Fin k, Nat.lcm (q.1 j) (q.2 j) :=
  Finset.prod_pos fun j _ => Nat.lcm_pos (hq j).1 (hq j).2

private lemma coprime_lcm_mul {a₁ a₂ b₁ b₂ : ℕ}
    (h1 : (Nat.lcm a₁ a₂).Coprime (Nat.lcm b₁ b₂)) :
    Nat.lcm (a₁ * b₁) (a₂ * b₂) = Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ :=
  Nat.dvd_antisymm
    (Nat.lcm_dvd
      (Nat.mul_dvd_mul (Nat.dvd_lcm_left a₁ a₂) (Nat.dvd_lcm_left b₁ b₂))
      (Nat.mul_dvd_mul (Nat.dvd_lcm_right a₁ a₂) (Nat.dvd_lcm_right b₁ b₂)))
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd h1
      (Nat.lcm_dvd
        ((dvd_mul_right a₁ b₁).trans (Nat.dvd_lcm_left _ _))
        ((dvd_mul_right a₂ b₂).trans (Nat.dvd_lcm_right _ _)))
      (Nat.lcm_dvd
        ((dvd_mul_left b₁ a₁).trans (Nat.dvd_lcm_left _ _))
        ((dvd_mul_left b₂ a₂).trans (Nat.dvd_lcm_right _ _))))

private lemma gcd_mul_eq_mul_gcd_of_coprime {a m n : ℕ} (hcop : m.Coprime n) :
    a.gcd (m * n) = a.gcd m * a.gcd n := by
  have hc : (a.gcd m).Coprime (a.gcd n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right a m)).coprime_dvd_right (Nat.gcd_dvd_right a n)
  refine Nat.dvd_antisymm ?_ ?_
  · have h1 : a.gcd (m * n) = (a.gcd (m * n)).gcd m * (a.gcd (m * n)).gcd n := by
      have hd : a.gcd (m * n) ∣ m * n := Nat.gcd_dvd_right a (m * n)
      have ha : a.gcd (m * n) ∣ a := Nat.gcd_dvd_left a (m * n)
      refine Nat.dvd_antisymm ?_ ?_
      · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        intro p e hp hpe
        have hpmn : p ^ e ∣ m * n := hpe.trans hd
        have hdisj : p ^ e ∣ m ∨ p ^ e ∣ n := by
          by_cases hpm : p ∣ m
          · left
            have hpn : ¬ p ∣ n := fun hn =>
              hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hn)
            exact (hp.coprime_iff_not_dvd.mpr hpn).pow_left e |>.dvd_of_dvd_mul_right hpmn
          · right
            exact (hp.coprime_iff_not_dvd.mpr hpm).pow_left e |>.dvd_of_dvd_mul_left hpmn
        rcases hdisj with hm | hn
        · exact (Nat.dvd_gcd hpe hm).trans (dvd_mul_right _ _)
        · exact (Nat.dvd_gcd hpe hn).trans (dvd_mul_left _ _)
      · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _))
          (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    rw [h1]
    exact Nat.mul_dvd_mul
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
  · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc
      (Nat.dvd_gcd (Nat.gcd_dvd_left a m) ((Nat.gcd_dvd_right a m).trans (dvd_mul_right m n)))
      (Nat.dvd_gcd (Nat.gcd_dvd_left a n) ((Nat.gcd_dvd_right a n).trans (dvd_mul_left n m)))

private lemma gcd_mul_left_of_coprime {a b m : ℕ} (h : b.Coprime m) :
    (a * b).gcd m = a.gcd m := by
  exact Nat.Coprime.gcd_mul_right_cancel a h

private lemma moebius_ne_zero_iff_squarefree {n : ℕ} :
    ArithmeticFunction.moebius n ≠ 0 ↔ Squarefree n := by
  constructor
  · intro h
    by_contra hnsq
    exact h (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
  · intro hsq
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    exact pow_ne_zero _ (by decide)

private lemma lcm_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hge : 2 ≤ (Nat.lcm a b).factorization p := by
    have hdiv : p ^ 2 ∣ Nat.lcm a b := by simpa [sq] using hsq
    exact (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero)).mp hdiv
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply] at hge
  rcases le_max_iff.mp hge with h | h
  · exact Nat.squarefree_iff_prime_squarefree.mp ha p hp
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization ha.ne_zero).mpr h)
  · exact Nat.squarefree_iff_prime_squarefree.mp hb p hp
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hb.ne_zero).mpr h)

/-- Finite fiber of squarefree pairwise-coprime tuples with `∏ j, lcm (q.1 j) (q.2 j) = n`. -/
private noncomputable def eulerFiber {k : ℕ} (n : ℕ) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  open Classical in
  ((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n) ×ˢ
    (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n)).filter fun q =>
    (∀ j, 1 ≤ q.1 j ∧ 1 ≤ q.2 j) ∧
    (∀ j, Squarefree (q.1 j) ∧ Squarefree (q.2 j)) ∧
    Pairwise (fun i j => (Nat.lcm (q.1 i) (q.2 i)).Coprime (Nat.lcm (q.1 j) (q.2 j))) ∧
    ∏ j : Fin k, Nat.lcm (q.1 j) (q.2 j) = n

private lemma mem_eulerFiber_iff {k : ℕ} {n : ℕ} {q : (Fin k → ℕ) × (Fin k → ℕ)} :
    q ∈ eulerFiber n ↔
      (∀ j, 1 ≤ q.1 j ∧ 1 ≤ q.2 j) ∧
      (∀ j, Squarefree (q.1 j) ∧ Squarefree (q.2 j)) ∧
      Pairwise (fun i j => (Nat.lcm (q.1 i) (q.2 i)).Coprime (Nat.lcm (q.1 j) (q.2 j))) ∧
      ∏ j : Fin k, Nat.lcm (q.1 j) (q.2 j) = n := by
  classical
  unfold eulerFiber
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    have hprod_pos : 0 < n := by rw [← h.2.2.2]; exact lcm_prod_pos h.1
    refine ⟨⟨fun j => ⟨(h.1 j).1, Nat.le_of_dvd hprod_pos ?_⟩,
             fun j => ⟨(h.1 j).2, Nat.le_of_dvd hprod_pos ?_⟩⟩, h⟩
    · rw [← h.2.2.2]
      exact (Nat.dvd_lcm_left (q.1 j) (q.2 j)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    · rw [← h.2.2.2]
      exact (Nat.dvd_lcm_right (q.1 j) (q.2 j)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

private lemma eulerFiber_zero {k : ℕ} : eulerFiber (k := k) 0 = ∅ := by
  ext q
  simp only [mem_eulerFiber_iff, Finset.notMem_empty, iff_false]
  rintro ⟨h1, _, _, hprod⟩
  have := lcm_prod_pos h1; omega

private lemma eulerFiber_one {k : ℕ} :
    eulerFiber (k := k) 1 = {(fun _ => 1, fun _ => 1)} := by
  ext q
  simp only [mem_eulerFiber_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, _, hprod⟩
    have hlcm : ∀ j : Fin k, Nat.lcm (q.1 j) (q.2 j) = 1 := fun j =>
      Nat.dvd_one.mp (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    ext j
    · exact Nat.dvd_one.mp ((Nat.dvd_lcm_left _ _).trans (hlcm j).dvd)
    · exact Nat.dvd_one.mp ((Nat.dvd_lcm_right _ _).trans (hlcm j).dvd)
  · rintro rfl
    exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨squarefree_one, squarefree_one⟩,
      fun _ _ _ => by simp, by simp⟩

private lemma eulerTerm_eq_zero_of_not_mem_eulerFiber (useTotient : Bool) {k : ℕ}
    (M : ℕ) (s s' : Fin k → ℂ) (q : (Fin k → ℕ) × (Fin k → ℕ))
    (hnot : q ∉ eulerFiber (∏ j : Fin k, Nat.lcm (q.1 j) (q.2 j))) :
    eulerTerm useTotient M s s' q = 0 := by
  classical
  unfold eulerTerm
  split_ifs with hcond
  · rw [mem_eulerFiber_iff] at hnot
    push Not at hnot
    by_contra hne
    have hall_sq : ∀ j, Squarefree (q.1 j) ∧ Squarefree (q.2 j) := by
      intro j
      have hfac := Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ j)
      have hnum := (div_ne_zero_iff.mp hfac).1
      have h1 : ArithmeticFunction.moebius (q.1 j) ≠ 0 := fun h0 => hnum (by simp [h0])
      have h2 : ArithmeticFunction.moebius (q.2 j) ≠ 0 := fun h0 => hnum (by simp [h0])
      exact ⟨moebius_ne_zero_iff_squarefree.mp h1, moebius_ne_zero_iff_squarefree.mp h2⟩
    exact hnot hcond.1 hall_sq hcond.2.2 rfl
  · rfl

/-- Multiplicative arithmetic function encoding the Dirichlet series `eulerGlobal`. -/
private noncomputable def eulerArith (useTotient : Bool) {k : ℕ} (M : ℕ)
    (s s' : Fin k → ℂ) : ArithmeticFunction ℂ where
  toFun n := ∑ q ∈ eulerFiber (k := k) n, eulerTerm useTotient M s s' q
  map_zero' := by simp [eulerFiber_zero]

private lemma eulerArith_one (useTotient : Bool) {k : ℕ} (M : ℕ) (s s' : Fin k → ℂ) :
    eulerArith useTotient M s s' 1 = 1 := by
  classical
  change ∑ q ∈ eulerFiber (k := k) 1, eulerTerm useTotient M s s' q = 1
  rw [eulerFiber_one, Finset.sum_singleton]
  simp [eulerTerm, eulerCond, Pairwise]

private lemma eulerTerm_mul_of_mem_eulerFiber (useTotient : Bool) {k : ℕ} (M : ℕ)
    (s s' : Fin k → ℂ) {m n : ℕ} (hcop : m.Coprime n)
    {q r : (Fin k → ℕ) × (Fin k → ℕ)}
    (hq : q ∈ eulerFiber (k := k) m) (hr : r ∈ eulerFiber (k := k) n) :
    eulerTerm useTotient M s s' (fun j => q.1 j * r.1 j, fun j => q.2 j * r.2 j) =
      eulerTerm useTotient M s s' q * eulerTerm useTotient M s s' r := by
  classical
  rw [mem_eulerFiber_iff] at hq hr
  have hlcm_cop : ∀ i j, (Nat.lcm (q.1 i) (q.2 i)).Coprime (Nat.lcm (r.1 j) (r.2 j)) := fun i j =>
    (hcop.coprime_dvd_left (hq.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))).coprime_dvd_right
      (hr.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have h1_cop : ∀ j, (q.1 j).Coprime (r.1 j) := fun j =>
    ((hlcm_cop j j).coprime_dvd_left (Nat.dvd_lcm_left _ _)).coprime_dvd_right (Nat.dvd_lcm_left _ _)
  have h2_cop : ∀ j, (q.2 j).Coprime (r.2 j) := fun j =>
    ((hlcm_cop j j).coprime_dvd_left (Nat.dvd_lcm_right _ _)).coprime_dvd_right (Nat.dvd_lcm_right _ _)
  have hlcm_eq : ∀ j, Nat.lcm (q.1 j * r.1 j) (q.2 j * r.2 j) =
      Nat.lcm (q.1 j) (q.2 j) * Nat.lcm (r.1 j) (r.2 j) := fun j =>
    coprime_lcm_mul (hlcm_cop j j)
  have hcond_eq : eulerCond M (fun j => q.1 j * r.1 j, fun j => q.2 j * r.2 j) ↔
      eulerCond M q ∧ eulerCond M r := by
    unfold eulerCond
    constructor
    · rintro ⟨_, hM, _⟩
      refine ⟨⟨hq.1, fun j => ?_, hq.2.2.1⟩, ⟨hr.1, fun j => ?_, hr.2.2.1⟩⟩
      · have h := hM j; dsimp only at h; rw [hlcm_eq j] at h; exact h.coprime_mul_right
      · have h := hM j; dsimp only at h; rw [hlcm_eq j] at h; exact h.coprime_mul_left
    · rintro ⟨⟨_, hMq, _⟩, ⟨_, hMr, _⟩⟩
      refine ⟨fun j => ⟨Nat.mul_pos (hq.1 j).1 (hr.1 j).1, Nat.mul_pos (hq.1 j).2 (hr.1 j).2⟩,
        fun j => by dsimp only; rw [hlcm_eq j]; exact (hMq j).mul_left (hMr j),
        fun i j hij => by
          dsimp only; rw [hlcm_eq i, hlcm_eq j]
          exact ((hq.2.2.1 hij).mul_left (hlcm_cop j i).symm).mul_right
            ((hlcm_cop i j).mul_left (hr.2.2.1 hij))⟩
  unfold eulerTerm
  by_cases hMq : eulerCond M q
  · by_cases hMr : eulerCond M r
    · rw [if_pos (hcond_eq.mpr ⟨hMq, hMr⟩), if_pos hMq, if_pos hMr, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (h1_cop j),
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (h2_cop j),
          hlcm_eq j, sieveDenom_mul_of_coprime useTotient (hlcm_cop j j)]
      simp only [Int.cast_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    · rw [if_neg (fun h => hMr (hcond_eq.mp h).2), if_neg hMr, mul_zero]
  · rw [if_neg (fun h => hMq (hcond_eq.mp h).1), if_neg hMq, zero_mul]

private lemma gcd_finset_prod_of_pairwise {ι : Type*} (s : Finset ι) (f : ι → ℕ) (m : ℕ)
    (hpw : Pairwise (fun i j => (f i).Coprime (f j))) :
    ∏ i ∈ s, (f i).gcd m = (∏ i ∈ s, f i).gcd m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, ih]
    have hcop : (f a).Coprime (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb => hpw (fun heq => has (heq ▸ hb))
    rw [Nat.gcd_comm (f a), Nat.gcd_comm (∏ i ∈ s, f i), Nat.gcd_comm (f a * _)]
    exact (gcd_mul_eq_mul_gcd_of_coprime hcop).symm

private lemma eulerFiber_mul_bij {k : ℕ} {m n : ℕ} (hcop : m.Coprime n)
    (g : (Fin k → ℕ) × (Fin k → ℕ) → ℂ) :
    ∑ t ∈ eulerFiber (k := k) (m * n), g t =
      ∑ q ∈ eulerFiber (k := k) m, ∑ r ∈ eulerFiber (k := k) n,
        g (fun j => q.1 j * r.1 j, fun j => q.2 j * r.2 j) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => (fun j => p.1.1 j * p.2.1 j, fun j => p.1.2 j * p.2.2 j))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨q, r⟩ hp
    rw [Finset.mem_product, mem_eulerFiber_iff, mem_eulerFiber_iff] at hp
    obtain ⟨hq, hr⟩ := hp
    have hlcm_cop : ∀ i j, (Nat.lcm (q.1 i) (q.2 i)).Coprime (Nat.lcm (r.1 j) (r.2 j)) := fun i j =>
      (hcop.coprime_dvd_left (hq.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))).coprime_dvd_right
        (hr.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    have hlcm_eq : ∀ j, Nat.lcm (q.1 j * r.1 j) (q.2 j * r.2 j) =
        Nat.lcm (q.1 j) (q.2 j) * Nat.lcm (r.1 j) (r.2 j) := fun j =>
      coprime_lcm_mul (hlcm_cop j j)
    rw [mem_eulerFiber_iff]
    refine ⟨fun j => ⟨Nat.mul_pos (hq.1 j).1 (hr.1 j).1, Nat.mul_pos (hq.1 j).2 (hr.1 j).2⟩,
      fun j => ⟨Nat.squarefree_mul_iff.mpr
          ⟨((hlcm_cop j j).coprime_dvd_left (Nat.dvd_lcm_left _ _)).coprime_dvd_right
              (Nat.dvd_lcm_left _ _), (hq.2.1 j).1, (hr.2.1 j).1⟩,
        Nat.squarefree_mul_iff.mpr
          ⟨((hlcm_cop j j).coprime_dvd_left (Nat.dvd_lcm_right _ _)).coprime_dvd_right
              (Nat.dvd_lcm_right _ _), (hq.2.1 j).2, (hr.2.1 j).2⟩⟩,
      fun i j hij => by
        dsimp only; rw [hlcm_eq i, hlcm_eq j]
        exact ((hq.2.2.1 hij).mul_left (hlcm_cop j i).symm).mul_right
          ((hlcm_cop i j).mul_left (hr.2.2.1 hij)),
      by dsimp only; simp_rw [hlcm_eq, Finset.prod_mul_distrib, hq.2.2.2, hr.2.2.2]⟩
  · rintro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
    rw [Finset.mem_product, mem_eulerFiber_iff, mem_eulerFiber_iff] at hp₁ hp₂
    have hsplit : ∀ {a b c d : ℕ}, a ∣ m → c ∣ m → b ∣ n → d ∣ n → a * b = c * d →
        a = c ∧ b = d := by
      intro a b c d ha hc hb hd hab
      have hga : (a * b).gcd m = a := by
        rw [gcd_mul_left_of_coprime (hcop.coprime_dvd_right hb).symm, Nat.gcd_eq_left ha]
      have hgc : (c * d).gcd m = c := by
        rw [gcd_mul_left_of_coprime (hcop.coprime_dvd_right hd).symm, Nat.gcd_eq_left hc]
      have hac : a = c := by rw [← hga, hab, hgc]
      subst hac
      have hm_pos : 0 < m := hp₁.1.2.2.2 ▸ lcm_prod_pos hp₁.1.1
      have ha_ne : a ≠ 0 := fun h0 => by subst h0; exact (Nat.ne_of_gt hm_pos) (zero_dvd_iff.mp ha)
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha_ne) hab⟩
    have hq_eq : ∀ j, q₁.1 j = q₂.1 j ∧ r₁.1 j = r₂.1 j := fun j =>
      hsplit
        ((Nat.dvd_lcm_left _ _).trans (hp₁.1.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
        ((Nat.dvd_lcm_left _ _).trans (hp₂.1.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
        ((Nat.dvd_lcm_left _ _).trans (hp₁.2.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
        ((Nat.dvd_lcm_left _ _).trans (hp₂.2.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
        (congrFun (congrArg Prod.fst heq) j)
    have hr_eq : ∀ j, q₁.2 j = q₂.2 j ∧ r₁.2 j = r₂.2 j := fun j =>
      hsplit
        ((Nat.dvd_lcm_right _ _).trans (hp₁.1.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
        ((Nat.dvd_lcm_right _ _).trans (hp₂.1.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
        ((Nat.dvd_lcm_right _ _).trans (hp₁.2.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
        ((Nat.dvd_lcm_right _ _).trans (hp₂.2.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
        (congrFun (congrArg Prod.snd heq) j)
    ext j
    · exact (hq_eq j).1
    · exact (hr_eq j).1
    · exact (hq_eq j).2
    · exact (hr_eq j).2
  · intro t ht
    rw [mem_eulerFiber_iff] at ht
    let q : (Fin k → ℕ) × (Fin k → ℕ) := (fun j => (t.1 j).gcd m, fun j => (t.2 j).gcd m)
    let r : (Fin k → ℕ) × (Fin k → ℕ) := (fun j => (t.1 j).gcd n, fun j => (t.2 j).gcd n)
    have hmul_eq : ∀ a : ℕ, a ∣ m * n → a.gcd m * a.gcd n = a := fun a ha => by
      rw [← gcd_mul_eq_mul_gcd_of_coprime hcop, Nat.gcd_eq_left ha]
    have hlcm_gcd : ∀ a b d : ℕ, a ≠ 0 → b ≠ 0 →
        Nat.lcm (a.gcd d) (b.gcd d) = (Nat.lcm a b).gcd d := by
      intro a b d ha0 hb0
      refine Nat.dvd_antisymm ?_ ?_
      · exact Nat.lcm_dvd
          (Nat.dvd_gcd ((Nat.gcd_dvd_left a d).trans (Nat.dvd_lcm_left a b)) (Nat.gcd_dvd_right a d))
          (Nat.dvd_gcd ((Nat.gcd_dvd_left b d).trans (Nat.dvd_lcm_right a b)) (Nat.gcd_dvd_right b d))
      · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        intro p e hp hpe
        have hd : p ^ e ∣ d := hpe.trans (Nat.gcd_dvd_right _ _)
        have hl : p ^ e ∣ Nat.lcm a b := hpe.trans (Nat.gcd_dvd_left _ _)
        have hv := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hb0)).mp hl
        rw [Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply] at hv
        rcases le_max_iff.mp hv with h | h
        · exact (Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization ha0).mpr h) hd).trans
            (Nat.dvd_lcm_left _ _)
        · exact (Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization hb0).mpr h) hd).trans
            (Nat.dvd_lcm_right _ _)
    have ht1_ne : ∀ j, t.1 j ≠ 0 := fun j => Nat.ne_of_gt (ht.1 j).1
    have ht2_ne : ∀ j, t.2 j ≠ 0 := fun j => Nat.ne_of_gt (ht.1 j).2
    have hmn_pos : 0 < m * n := ht.2.2.2 ▸ lcm_prod_pos ht.1
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_right hmn_pos
    have hn_pos : 0 < n := Nat.pos_of_mul_pos_left hmn_pos
    refine ⟨(q, r), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_eulerFiber_iff]
      refine ⟨fun j => ⟨Nat.gcd_pos_of_pos_left m (ht.1 j).1, Nat.gcd_pos_of_pos_left m (ht.1 j).2⟩,
        fun j => ⟨(ht.2.1 j).1.squarefree_of_dvd (Nat.gcd_dvd_left _ _),
          (ht.2.1 j).2.squarefree_of_dvd (Nat.gcd_dvd_left _ _)⟩,
        fun i j hij => by
          dsimp only [q]
          rw [hlcm_gcd _ _ m (ht1_ne i) (ht2_ne i), hlcm_gcd _ _ m (ht1_ne j) (ht2_ne j)]
          exact ((ht.2.2.1 hij).coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right
            (Nat.gcd_dvd_left _ _),
        by
          dsimp only [q]
          simp_rw [hlcm_gcd _ _ m (ht1_ne _) (ht2_ne _)]
          rw [gcd_finset_prod_of_pairwise Finset.univ (fun j => Nat.lcm (t.1 j) (t.2 j)) m ht.2.2.1,
              ht.2.2.2, Nat.gcd_eq_right (dvd_mul_right m n)]⟩
    · rw [mem_eulerFiber_iff]
      refine ⟨fun j => ⟨Nat.gcd_pos_of_pos_left n (ht.1 j).1, Nat.gcd_pos_of_pos_left n (ht.1 j).2⟩,
        fun j => ⟨(ht.2.1 j).1.squarefree_of_dvd (Nat.gcd_dvd_left _ _),
          (ht.2.1 j).2.squarefree_of_dvd (Nat.gcd_dvd_left _ _)⟩,
        fun i j hij => by
          dsimp only [r]
          rw [hlcm_gcd _ _ n (ht1_ne i) (ht2_ne i), hlcm_gcd _ _ n (ht1_ne j) (ht2_ne j)]
          exact ((ht.2.2.1 hij).coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right
            (Nat.gcd_dvd_left _ _),
        by
          dsimp only [r]
          simp_rw [hlcm_gcd _ _ n (ht1_ne _) (ht2_ne _)]
          rw [gcd_finset_prod_of_pairwise Finset.univ (fun j => Nat.lcm (t.1 j) (t.2 j)) n ht.2.2.1,
              ht.2.2.2, Nat.gcd_eq_right (dvd_mul_left n m)]⟩
    · ext j
      · exact hmul_eq (t.1 j)
          ((Nat.dvd_lcm_left _ _).trans (ht.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
      · exact hmul_eq (t.2 j)
          ((Nat.dvd_lcm_right _ _).trans (ht.2.2.2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))

private lemma eulerArith_isMultiplicative (useTotient : Bool) {k : ℕ} (M : ℕ)
    (s s' : Fin k → ℂ) :
    (eulerArith useTotient M s s').IsMultiplicative := by
  refine ⟨eulerArith_one useTotient M s s', fun {m n} hcop => ?_⟩
  change ∑ t ∈ eulerFiber (k := k) (m * n), eulerTerm useTotient M s s' t =
    (∑ q ∈ eulerFiber (k := k) m, eulerTerm useTotient M s s' q) *
    (∑ r ∈ eulerFiber (k := k) n, eulerTerm useTotient M s s' r)
  rw [eulerFiber_mul_bij hcop, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r hr =>
    eulerTerm_mul_of_mem_eulerFiber useTotient M s s' hcop hq hr

private lemma eulerFiber_prime_pow_ge_two {k : ℕ} {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    eulerFiber (k := k) (p ^ r) = ∅ := by
  ext q
  simp only [mem_eulerFiber_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, hsq, hpw, hprod⟩
  have hsq_prod : Squarefree (∏ j : Fin k, Nat.lcm (q.1 j) (q.2 j)) := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact Nat.squarefree_mul_iff.mpr
        ⟨Nat.Coprime.prod_right fun b hb => hpw (fun heq => has (heq ▸ hb)),
         lcm_squarefree (hsq a).1 (hsq a).2, ih⟩
  rw [hprod] at hsq_prod
  exact Nat.squarefree_iff_prime_squarefree.mp hsq_prod p hp
    (by simpa [sq] using Nat.pow_dvd_pow p hr)

private lemma eulerArith_prime_pow_ge_two (useTotient : Bool) {k : ℕ} (M : ℕ)
    (s s' : Fin k → ℂ) {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    eulerArith useTotient M s s' (p ^ r) = 0 := by
  change ∑ q ∈ eulerFiber (k := k) (p ^ r), eulerTerm useTotient M s s' q = 0
  rw [eulerFiber_prime_pow_ge_two hp hr, Finset.sum_empty]

private lemma eulerFiber_prime {k : ℕ} {p : ℕ} (hp : p.Prime) :
    eulerFiber (k := k) p =
      (Finset.univ : Finset (Fin k)).biUnion fun j =>
        { (Function.update (fun _ => 1) j p, fun _ => 1),
          (fun _ => 1, Function.update (fun _ => 1) j p),
          (Function.update (fun _ => 1) j p, Function.update (fun _ => 1) j p) } := by
  ext q
  simp only [mem_eulerFiber_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, _, hprod⟩
    obtain ⟨j, _, hj⟩ := (hp.prime.dvd_finsetProd_iff (fun x : Fin k => Nat.lcm (q.1 x) (q.2 x))).mp
      (by rw [hprod])
    have hj_eq : Nat.lcm (q.1 j) (q.2 j) = p :=
      Nat.dvd_antisymm (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) hj
    have hother : ∀ i : Fin k, i ≠ j → q.1 i = 1 ∧ q.2 i = 1 := by
      intro i hij
      have hdiv : Nat.lcm (q.1 j) (q.2 j) * Nat.lcm (q.1 i) (q.2 i) ∣ p := by
        rw [← hprod]
        have h := Finset.prod_dvd_prod_of_subset ({j, i} : Finset (Fin k)) Finset.univ
          (fun x => Nat.lcm (q.1 x) (q.2 x)) (Finset.subset_univ _)
        rwa [Finset.prod_pair hij.symm] at h
      rw [hj_eq] at hdiv
      have hdiv' : p * Nat.lcm (q.1 i) (q.2 i) ∣ p * 1 := by simpa using hdiv
      have hlcm_i : Nat.lcm (q.1 i) (q.2 i) = 1 :=
        Nat.dvd_one.mp ((mul_dvd_mul_iff_left hp.ne_zero).mp hdiv')
      exact ⟨Nat.dvd_one.mp ((Nat.dvd_lcm_left _ _).trans hlcm_i.dvd),
             Nat.dvd_one.mp ((Nat.dvd_lcm_right _ _).trans hlcm_i.dvd)⟩
    have hq1_cases := hp.eq_one_or_self_of_dvd _ ((Nat.dvd_lcm_left _ _).trans hj_eq.dvd)
    have hq2_cases := hp.eq_one_or_self_of_dvd _ ((Nat.dvd_lcm_right _ _).trans hj_eq.dvd)
    refine ⟨j, ?_⟩
    rcases hq1_cases with hq1 | hq1 <;> rcases hq2_cases with hq2 | hq2
    · rw [hq1, hq2, Nat.lcm_one_left] at hj_eq
      exact absurd hj_eq hp.ne_one.symm
    · right; left
      ext i
      · by_cases hi : i = j
        · subst hi; simp [hq1]
        · simp [hi, (hother i hi).1]
      · by_cases hi : i = j
        · subst hi; simp [hq2]
        · simp [hi, (hother i hi).2]
    · left
      ext i
      · by_cases hi : i = j
        · subst hi; simp [hq1]
        · simp [hi, (hother i hi).1]
      · by_cases hi : i = j
        · subst hi; simp [hq2]
        · simp [hi, (hother i hi).2]
    · right; right
      ext i
      · by_cases hi : i = j
        · subst hi; simp [hq1]
        · simp [hi, (hother i hi).1]
      · by_cases hi : i = j
        · subst hi; simp [hq2]
        · simp [hi, (hother i hi).2]
  · rintro ⟨j, rfl | rfl | rfl⟩ <;>
    exact ⟨fun i => ⟨by by_cases hi : i = j <;> simp [hi, hp.one_le],
        by by_cases hi : i = j <;> simp [hi, hp.one_le]⟩,
      fun i => ⟨by by_cases hi : i = j <;> simp [hi, hp.squarefree],
        by by_cases hi : i = j <;> simp [hi, hp.squarefree]⟩,
      fun i₁ i₂ hne => by by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j <;> simp_all,
      by rw [Finset.prod_eq_single j (fun i _ hi => by simp [Function.update_of_ne hi])
          (fun h => absurd (Finset.mem_univ j) h)]; simp⟩

private lemma eulerArith_prime (useTotient : Bool) {k : ℕ} (M : ℕ)
    (s s' : Fin k → ℂ) {p : ℕ} (hp : p.Prime) :
    eulerArith useTotient M s s' p =
      if p ∣ M then 0 else localFactor useTotient p s s' - 1 := by
  classical
  change ∑ q ∈ eulerFiber (k := k) p, eulerTerm useTotient M s s' q = _
  rw [eulerFiber_prime hp, Finset.sum_biUnion]
  · have hterm_sum : ∀ j : Fin k,
        ∑ q ∈ ({ (Function.update (fun _ => 1) j p, fun _ => 1),
                 (fun _ => 1, Function.update (fun _ => 1) j p),
                 (Function.update (fun _ => 1) j p, Function.update (fun _ => 1) j p) } :
            Finset ((Fin k → ℕ) × (Fin k → ℕ))), eulerTerm useTotient M s s' q =
        if p ∣ M then 0 else
          (sieveDenom useTotient p : ℂ)⁻¹ *
            (-(p : ℂ) ^ (-s j) - (p : ℂ) ^ (-s' j) + (p : ℂ) ^ (-s j - s' j)) := by
      intro j
      have hne12 : (Function.update (fun _ : Fin k => 1) j p, fun _ : Fin k => 1) ≠
          (fun _ : Fin k => 1, Function.update (fun _ : Fin k => 1) j p) := by
        intro h; have := congrFun (congrArg Prod.fst h) j; simp [hp.ne_one] at this
      have hne13 : (Function.update (fun _ : Fin k => 1) j p, fun _ : Fin k => 1) ≠
          (Function.update (fun _ : Fin k => 1) j p, Function.update (fun _ : Fin k => 1) j p) := by
        intro h; have := congrFun (congrArg Prod.snd h) j; simp at this; exact hp.ne_one this.symm
      have hne23 : (fun _ : Fin k => 1, Function.update (fun _ : Fin k => 1) j p) ≠
          (Function.update (fun _ : Fin k => 1) j p, Function.update (fun _ : Fin k => 1) j p) := by
        intro h; have := congrFun (congrArg Prod.fst h) j; simp at this; exact hp.ne_one this.symm
      rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
          Finset.sum_singleton]
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      by_cases hpM : p ∣ M
      · rw [if_pos hpM]
        have hncop : ¬ p.Coprime M := fun h =>
          hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpM)
        have h01 : eulerTerm useTotient M s s' (Function.update (fun _ => 1) j p, fun _ => 1) = 0 := by
          unfold eulerTerm; rw [if_neg]; rintro ⟨_, hM, _⟩; exact hncop (by simpa using hM j)
        have h02 : eulerTerm useTotient M s s' (fun _ => 1, Function.update (fun _ => 1) j p) = 0 := by
          unfold eulerTerm; rw [if_neg]; rintro ⟨_, hM, _⟩; exact hncop (by simpa using hM j)
        have h03 : eulerTerm useTotient M s s'
            (Function.update (fun _ => 1) j p, Function.update (fun _ => 1) j p) = 0 := by
          unfold eulerTerm; rw [if_neg]; rintro ⟨_, hM, _⟩; exact hncop (by simpa using hM j)
        rw [h01, h02, h03]; ring
      · rw [if_neg hpM]
        have hcop : p.Coprime M := hp.coprime_iff_not_dvd.mpr hpM
        have hv1 : eulerTerm useTotient M s s' (Function.update (fun _ => 1) j p, fun _ => 1) =
            (sieveDenom useTotient p : ℂ)⁻¹ * (-(p : ℂ) ^ (-s j)) := by
          unfold eulerTerm
          rw [if_pos ⟨fun i => ⟨by by_cases hi : i = j <;> simp [hi, hp.one_le], le_rfl⟩,
            fun i => by by_cases hi : i = j <;> simp [hi] <;> exact hcop,
            fun i₁ i₂ hne => by by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j <;> simp_all⟩,
            Finset.prod_eq_single j (fun i _ hi => by simp [Function.update_of_ne hi])
              (fun h => absurd (Finset.mem_univ j) h)]
          simp [ArithmeticFunction.moebius_apply_prime hp, Complex.cpow_neg, div_eq_mul_inv]
          ring
        have hv2 : eulerTerm useTotient M s s' (fun _ => 1, Function.update (fun _ => 1) j p) =
            (sieveDenom useTotient p : ℂ)⁻¹ * (-(p : ℂ) ^ (-s' j)) := by
          unfold eulerTerm
          rw [if_pos ⟨fun i => ⟨le_rfl, by by_cases hi : i = j <;> simp [hi, hp.one_le]⟩,
            fun i => by by_cases hi : i = j <;> simp [hi] <;> exact hcop,
            fun i₁ i₂ hne => by by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j <;> simp_all⟩,
            Finset.prod_eq_single j (fun i _ hi => by simp [Function.update_of_ne hi])
              (fun h => absurd (Finset.mem_univ j) h)]
          simp [ArithmeticFunction.moebius_apply_prime hp, Complex.cpow_neg, div_eq_mul_inv]
          ring
        have hv3 : eulerTerm useTotient M s s'
            (Function.update (fun _ => 1) j p, Function.update (fun _ => 1) j p) =
            (sieveDenom useTotient p : ℂ)⁻¹ * ((p : ℂ) ^ (-s j - s' j)) := by
          unfold eulerTerm
          rw [if_pos ⟨fun i => ⟨by by_cases hi : i = j <;> simp [hi, hp.one_le],
              by by_cases hi : i = j <;> simp [hi, hp.one_le]⟩,
            fun i => by by_cases hi : i = j <;> simp [hi] <;> exact hcop,
            fun i₁ i₂ hne => by by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j <;> simp_all⟩,
            Finset.prod_eq_single j (fun i _ hi => by simp [Function.update_of_ne hi])
              (fun h => absurd (Finset.mem_univ j) h)]
          simp only [Function.update_self, Nat.lcm_self, ArithmeticFunction.moebius_apply_prime hp]
          rw [show -s j - s' j = -s j + -s' j by ring, Complex.cpow_add _ _ hp_ne,
              Complex.cpow_neg, Complex.cpow_neg]
          push_cast; ring
        rw [hv1, hv2, hv3]; ring
    simp_rw [hterm_sum]
    by_cases hpM : p ∣ M
    · simp [hpM]
    · simp [hpM, localFactor, Finset.mul_sum]
  · intro i _ j _ hij
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro q (rfl | rfl | rfl) (h | h | h)
    · have := congrFun (congrArg Prod.fst h) i; simp [Function.update_of_ne hij, hp.ne_one] at this
    · have := congrFun (congrArg Prod.fst h) i; simp [hp.ne_one] at this
    · have := congrFun (congrArg Prod.fst h) i; simp [Function.update_of_ne hij, hp.ne_one] at this
    · have := congrFun (congrArg Prod.snd h) i; simp [hp.ne_one] at this
    · have := congrFun (congrArg Prod.snd h) i; simp [Function.update_of_ne hij, hp.ne_one] at this
    · have := congrFun (congrArg Prod.snd h) i; simp [Function.update_of_ne hij, hp.ne_one] at this
    · have := congrFun (congrArg Prod.fst h) i; simp [Function.update_of_ne hij, hp.ne_one] at this
    · have := congrFun (congrArg Prod.fst h) i; simp [hp.ne_one] at this
    · have := congrFun (congrArg Prod.fst h) i; simp [Function.update_of_ne hij, hp.ne_one] at this

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
    linarith

private lemma sum_norm_fiber_summable (useTotient : Bool) {k : ℕ} (M : ℕ)
    {s s' : Fin k → ℂ} (hs : ∀ j, 0 < (s j).re) (hs' : ∀ j, 0 < (s' j).re) :
    Summable (fun n : ℕ => ∑ q ∈ eulerFiber (k := k) n, ‖eulerTerm useTotient M s s' q‖) := by
  classical
  by_cases hk : k = 0
  · subst hk
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    have h1 : n ≠ 1 := by simpa using hn
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [mem_eulerFiber_iff] at hq
    simp at hq
    exact absurd hq.symm h1
  · have hpos_k : 0 < k := Nat.pos_of_ne_zero hk
    set δ : ℝ := min (Finset.univ.inf' ⟨⟨0, hpos_k⟩, Finset.mem_univ _⟩ (fun j => (s j).re))
                     (Finset.univ.inf' ⟨⟨0, hpos_k⟩, Finset.mem_univ _⟩ (fun j => (s' j).re))
    have hδ_pos : 0 < δ := lt_min
      ((Finset.lt_inf'_iff _).mpr fun j _ => hs j)
      ((Finset.lt_inf'_iff _).mpr fun j _ => hs' j)
    have hδ_s : ∀ j, δ ≤ (s j).re := fun j =>
      (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    have hδ_s' : ∀ j, δ ≤ (s' j).re := fun j =>
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    let g : ℕ → ℝ := fun n => ∑ q ∈ eulerFiber (k := k) n, ‖eulerTerm useTotient M s s' q‖
    have hg0 : g 0 = 0 := by simp [g, eulerFiber_zero]
    have hg1 : g 1 = 1 := by simp [g, eulerFiber_one, eulerTerm, eulerCond, Pairwise]
    have hg_mul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := by
      intro m n hcop
      dsimp only [g]
      have hbij_r := congrArg Complex.re
        (eulerFiber_mul_bij hcop (fun t => (‖eulerTerm useTotient M s s' t‖ : ℂ)))
      simp only [Complex.re_sum, Complex.ofReal_re] at hbij_r
      rw [hbij_r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr => by
        rw [eulerTerm_mul_of_mem_eulerFiber useTotient M s s' hcop hq hr, norm_mul]
    have hg_pp : ∀ {p r : ℕ}, p.Prime → 2 ≤ r → g (p ^ r) = 0 := fun hp hr => by
      simp [g, eulerFiber_prime_pow_ge_two hp hr]
    have hg_prime : ∀ {p : ℕ}, p.Prime → g p ≤ (6 * k : ℝ) * (p : ℝ) ^ (-(1 + δ)) := by
      intro p hp
      dsimp only [g]
      rw [eulerFiber_prime hp]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
      have hcard : ∀ j : Fin k,
          ∑ q ∈ ({ (Function.update (fun _ => 1) j p, fun _ => 1),
                   (fun _ => 1, Function.update (fun _ => 1) j p),
                   (Function.update (fun _ => 1) j p, Function.update (fun _ => 1) j p) } :
            Finset ((Fin k → ℕ) × (Fin k → ℕ))), ‖eulerTerm useTotient M s s' q‖ ≤
          3 * (sieveDenom useTotient p : ℝ)⁻¹ * (p : ℝ) ^ (-δ) := by
        intro j
        have hbd : ∀ q ∈ ({ (Function.update (fun _ => 1) j p, fun _ => 1),
                   (fun _ => 1, Function.update (fun _ => 1) j p),
                   (Function.update (fun _ => 1) j p, Function.update (fun _ => 1) j p) } :
            Finset ((Fin k → ℕ) × (Fin k → ℕ))),
            ‖eulerTerm useTotient M s s' q‖ ≤ (sieveDenom useTotient p : ℝ)⁻¹ * (p : ℝ) ^ (-δ) := by
          intro q hq
          unfold eulerTerm
          split_ifs with hcond
          · rw [norm_prod]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · rw [Finset.prod_eq_single j (fun i _ hi => by simp [Function.update_of_ne hi])
                (fun h => absurd (Finset.mem_univ j) h)]
              simp only [Function.update_self, Nat.lcm_one_right,
                ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
                Int.cast_neg, Int.cast_one, mul_one, norm_div, norm_neg, norm_one, norm_mul,
                Complex.norm_natCast, norm_nat_cpow_eq p hp.one_le, one_div, mul_inv, norm_inv]
              rw [Nat.cast_one, Complex.one_cpow, norm_one, inv_one, mul_one,
                  ← Real.rpow_neg hp_pos.le]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [hδ_s j])) (by positivity)
            · rw [Finset.prod_eq_single j (fun i _ hi => by simp [Function.update_of_ne hi])
                (fun h => absurd (Finset.mem_univ j) h)]
              simp only [Function.update_self, Nat.lcm_one_left,
                ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
                Int.cast_neg, Int.cast_one, one_mul, norm_div, norm_neg, norm_one, norm_mul,
                Complex.norm_natCast, norm_nat_cpow_eq p hp.one_le, one_div, mul_inv, norm_inv]
              rw [Nat.cast_one, Complex.one_cpow, norm_one, inv_one, mul_one,
                  ← Real.rpow_neg hp_pos.le]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [hδ_s' j])) (by positivity)
            · rw [Finset.prod_eq_single j (fun i _ hi => by simp [Function.update_of_ne hi])
                (fun h => absurd (Finset.mem_univ j) h)]
              simp only [Function.update_self, Nat.lcm_self,
                ArithmeticFunction.moebius_apply_prime hp,
                Int.cast_neg, Int.cast_one, neg_mul_neg, mul_one, norm_div, norm_one, norm_mul,
                Complex.norm_natCast, norm_nat_cpow_eq p hp.one_le, one_div, mul_inv, norm_inv]
              rw [← Real.rpow_neg hp_pos.le, ← Real.rpow_neg hp_pos.le, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc (p : ℝ) ^ (-(s j).re) * (p : ℝ) ^ (-(s' j).re)
                  ≤ (p : ℝ) ^ (-(s j).re) * 1 := mul_le_mul_of_nonneg_left
                    (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith [hs' j])) (by positivity)
                _ = (p : ℝ) ^ (-(s j).re) := mul_one _
                _ ≤ (p : ℝ) ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [hδ_s j])
          · simp only [norm_zero]; positivity
        calc ∑ q ∈ ({ _, _, _ } : Finset _), ‖eulerTerm useTotient M s s' q‖
            ≤ ∑ _q ∈ ({ _, _, _ } : Finset _), ((sieveDenom useTotient p : ℝ)⁻¹ * (p : ℝ) ^ (-δ)) :=
              Finset.sum_le_sum hbd
          _ ≤ 3 * ((sieveDenom useTotient p : ℝ)⁻¹ * (p : ℝ) ^ (-δ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : ({ (Function.update (fun _ : Fin k => 1) j p, fun _ : Fin k => 1),
                   (fun _ : Fin k => 1, Function.update (fun _ : Fin k => 1) j p),
                   (Function.update (fun _ : Fin k => 1) j p,
                    Function.update (fun _ : Fin k => 1) j p) } : Finset _).card ≤ 3 :=
                (Finset.card_insert_le _ _).trans
                  (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
              exact_mod_cast hc
          _ = 3 * (sieveDenom useTotient p : ℝ)⁻¹ * (p : ℝ) ^ (-δ) := by ring
      have hbi : ∑ q ∈ (Finset.univ : Finset (Fin k)).biUnion (fun j =>
            ({ (Function.update (fun _ => 1) j p, fun _ => 1),
               (fun _ => 1, Function.update (fun _ => 1) j p),
               (Function.update (fun _ => 1) j p, Function.update (fun _ => 1) j p) } : Finset _)),
          ‖eulerTerm useTotient M s s' q‖ ≤
          ∑ j : Fin k, ∑ q ∈ ({ (Function.update (fun _ => 1) j p, fun _ => 1),
               (fun _ => 1, Function.update (fun _ => 1) j p),
               (Function.update (fun _ => 1) j p, Function.update (fun _ => 1) j p) } : Finset _),
          ‖eulerTerm useTotient M s s' q‖ := by
        exact sum_biUnion_le_sum _ _ _ (fun _ => norm_nonneg _)
      calc _ ≤ ∑ j : Fin k, ∑ q ∈ _, ‖eulerTerm useTotient M s s' q‖ := hbi
        _ ≤ ∑ _j : Fin k, (3 * (sieveDenom useTotient p : ℝ)⁻¹ * (p : ℝ) ^ (-δ)) :=
            Finset.sum_le_sum fun j _ => hcard j
        _ = (3 * k : ℝ) * (sieveDenom useTotient p : ℝ)⁻¹ * (p : ℝ) ^ (-δ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (3 * k : ℝ) * (2 / (p : ℝ)) * (p : ℝ) ^ (-δ) := by
            gcongr; exact sieveDenom_inv_le useTotient hp
        _ = (6 * k : ℝ) * (p : ℝ) ^ (-(1 + δ)) := by
            rw [show -(1 + δ) = -1 + -δ by ring, Real.rpow_add hp_pos, Real.rpow_neg_one]; ring
    have hg_sqfree : ∀ n : ℕ, 1 ≤ n → g n =
        if Squarefree n then ∏ p ∈ n.primeFactors, g p else 0 := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases h1 : n = 1
        · subst h1; simp [hg1]
        · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
          have hn_ne : n ≠ 0 := by omega
          set v : ℕ := n.factorization p
          have hv_pos : 1 ≤ v := hp.factorization_pos_of_dvd hn_ne hpn
          set m : ℕ := n / p ^ v
          have hpow_dvd : p ^ v ∣ n := Nat.ordProj_dvd n p
          have hcop : (p ^ v).Coprime m := (Nat.coprime_ordCompl hp hn_ne).pow_left v
          have hmul : p ^ v * m = n := Nat.mul_div_cancel' hpow_dvd
          have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn hpow_dvd) (pow_pos hp.pos v)
          have hm_lt : m < n := by
            have hgt1 : 1 < p ^ v := lt_of_lt_of_le hp.one_lt
              (by simpa using Nat.pow_le_pow_right hp.pos hv_pos)
            nlinarith
          by_cases hv2 : 2 ≤ v
          · have hnsq : ¬ Squarefree n := fun hsq =>
              Nat.squarefree_iff_prime_squarefree.mp hsq p hp
                (by simpa [sq] using (Nat.pow_dvd_pow p hv2).trans hpow_dvd)
            rw [if_neg hnsq, ← hmul, hg_mul hcop, hg_pp hp hv2, zero_mul]
          · have hv1 : v = 1 := by omega
            have hcop1 : p.Coprime m := by simpa [hv1] using hcop
            have hmul1 : p * m = n := by simpa [hv1] using hmul
            have hnotdvd : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hcop1
            have hpf : n.primeFactors = insert p m.primeFactors := by
              rw [← hmul1, Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
              simp
            have hp_not_m : p ∉ m.primeFactors := fun hm =>
              hnotdvd (Nat.dvd_of_mem_primeFactors hm)
            have hsq_iff : Squarefree n ↔ Squarefree m := by
              rw [← hmul1, Nat.squarefree_mul_iff]
              exact ⟨fun h => h.2.2, fun h => ⟨hcop1, hp.squarefree, h⟩⟩
            have hstep : g n = g p * (if Squarefree m then ∏ q ∈ m.primeFactors, g q else 0) := by
              rw [← hmul1, hg_mul hcop1, ih m hm_lt hm_pos]
            rw [hstep]
            by_cases hsm : Squarefree m
            · rw [if_pos hsm, if_pos (hsq_iff.mpr hsm), hpf, Finset.prod_insert hp_not_m]
            · rw [if_neg hsm, if_neg (mt hsq_iff.mp hsm), mul_zero]
    have hsum_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)).congr fun n =>
        (Real.rpow_neg (by positivity) _).symm
    refine summable_of_sum_range_le
      (c := Real.exp ((6 * k : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ))))
      (fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun N => ?_
    let P : Finset ℕ := (Finset.range N).filter Nat.Prime
    have hsub : (Finset.range N).filter (fun n => 1 ≤ n ∧ Squarefree n) ⊆
        P.powerset.image (fun T => ∏ p ∈ T, p) := by
      intro n hn
      have ⟨hnr, hn1, hnsq⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_image.mpr ⟨n.primeFactors, Finset.mem_powerset.mpr ?_,
        Nat.prod_primeFactors_of_squarefree hnsq⟩
      intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt
          (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)) (Finset.mem_range.mp hnr)),
         Nat.prime_of_mem_primeFactors hp⟩
    calc ∑ n ∈ Finset.range N, g n
        = ∑ n ∈ (Finset.range N).filter (fun n => 1 ≤ n ∧ Squarefree n), g n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hn0 : n = 0
          · subst hn0; simp [hg0]
          · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
            rw [hg_sqfree n hn1]
            split_ifs with h1 h2 <;> simp_all
      _ ≤ ∑ n ∈ P.powerset.image (fun T => ∏ p ∈ T, p), g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => norm_nonneg _
      _ ≤ ∑ T ∈ P.powerset, g (∏ p ∈ T, p) :=
          Finset.sum_image_le_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      _ = ∑ T ∈ P.powerset, ∏ p ∈ T, g p := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hPT : ∀ p ∈ T, p.Prime := fun p hp =>
            (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2
          have hsqT : Squarefree (∏ p ∈ T, p) := by
            clear hT
            induction T using Finset.induction_on with
            | empty => simp
            | @insert p s hps ih =>
              rw [Finset.prod_insert hps]
              exact Nat.squarefree_mul_iff.mpr
                ⟨Nat.Coprime.prod_right fun q hq =>
                  (Nat.coprime_primes (hPT p (Finset.mem_insert_self p s))
                    (hPT q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hps (heq ▸ hq)),
                 (hPT p (Finset.mem_insert_self p s)).squarefree,
                 ih (fun q hq => hPT q (Finset.mem_insert_of_mem hq))⟩
          have hposT : 1 ≤ ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hPT p hp).pos
          rw [hg_sqfree _ hposT, if_pos hsqT]
          have hpfT : (∏ p ∈ T, p).primeFactors = T := by
            ext q
            rw [Nat.mem_primeFactors]
            constructor
            · rintro ⟨hq, hdvd, _⟩
              obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdvd
              exact (Nat.prime_dvd_prime_iff_eq hq (hPT p hp)).mp hqp ▸ hp
            · intro hq
              exact ⟨hPT q hq, Finset.dvd_prod_of_mem _ hq, by omega⟩
          rw [hpfT]
      _ = ∏ p ∈ P, (1 + g p) := (Finset.prod_one_add _).symm
      _ ≤ ∏ p ∈ P, Real.exp (g p) :=
          Finset.prod_le_prod₀ (fun p _ => by
            have : 0 ≤ g p := Finset.sum_nonneg fun _ _ => norm_nonneg _; linarith)
            (fun p _ => by linarith [Real.add_one_le_exp (g p)])
      _ = Real.exp (∑ p ∈ P, g p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((6 * k : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ))) := by
          refine Real.exp_le_exp.mpr ?_
          calc ∑ p ∈ P, g p
              ≤ ∑ p ∈ P, (6 * k : ℝ) * (p : ℝ) ^ (-(1 + δ)) :=
                Finset.sum_le_sum fun p hp => hg_prime (Finset.mem_filter.mp hp).2
            _ = (6 * k : ℝ) * ∑ p ∈ P, (p : ℝ) ^ (-(1 + δ)) := (Finset.mul_sum _ _ _).symm
            _ ≤ (6 * k : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ)) :=
                mul_le_mul_of_nonneg_left (hsum_rpow.sum_le_tsum P fun _ _ => by positivity)
                  (by positivity)

private lemma summable_norm_eulerTerm (useTotient : Bool) {k : ℕ} (M : ℕ)
    {s s' : Fin k → ℂ} (hs : ∀ j, 0 < (s j).re) (hs' : ∀ j, 0 < (s' j).re) :
    Summable (fun q : (Fin k → ℕ) × (Fin k → ℕ) => ‖eulerTerm useTotient M s s' q‖) := by
  classical
  have hg := sum_norm_fiber_summable useTotient M hs hs'
  refine summable_of_sum_le
    (c := ∑' n : ℕ, ∑ q ∈ eulerFiber (k := k) n, ‖eulerTerm useTotient M s s' q‖)
    (fun _ => norm_nonneg _) fun S => ?_
  let f : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun q => ∏ j : Fin k, Nat.lcm (q.1 j) (q.2 j)
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S.image f)
    (fun q hq => Finset.mem_image_of_mem f hq)]
  calc ∑ n ∈ S.image f, ∑ q ∈ S.filter (fun q => f q = n), ‖eulerTerm useTotient M s s' q‖
      ≤ ∑ n ∈ S.image f, ∑ q ∈ eulerFiber (k := k) n, ‖eulerTerm useTotient M s s' q‖ := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hkeep : ∑ q ∈ S.filter (fun q => f q = n), ‖eulerTerm useTotient M s s' q‖ =
            ∑ q ∈ (S.filter (fun q => f q = n)).filter (fun q => q ∈ eulerFiber n),
              ‖eulerTerm useTotient M s s' q‖ := by
          refine (Finset.sum_filter_of_ne fun q hq hne => ?_).symm
          by_contra hmem
          have hfq : f q = n := (Finset.mem_filter.mp hq).2
          exact hne (by
            have hmem' : q ∉ eulerFiber (f q) := by rw [hfq]; exact hmem
            rw [eulerTerm_eq_zero_of_not_mem_eulerFiber useTotient M s s' q hmem', norm_zero])
        rw [hkeep]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
          (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑' n : ℕ, ∑ q ∈ eulerFiber (k := k) n, ‖eulerTerm useTotient M s s' q‖ :=
        hg.sum_le_tsum (S.image f) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

private lemma eulerGlobal_eq_tsum_eulerArith (useTotient : Bool) {k : ℕ} (M : ℕ)
    {s s' : Fin k → ℂ} (hs : ∀ j, 0 < (s j).re) (hs' : ∀ j, 0 < (s' j).re) :
    eulerGlobal useTotient M s s' = ∑' n : ℕ, eulerArith useTotient M s s' n := by
  let f : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun q => ∏ j : Fin k, Nat.lcm (q.1 j) (q.2 j)
  have hsum : Summable (eulerTerm useTotient M s s') :=
    (summable_norm_eulerTerm useTotient M hs hs').of_norm
  rw [eulerGlobal, ← (hsum.hasSum.tsum_fiberwise f).tsum_eq]
  refine tsum_congr fun n => ?_
  change ∑' q : {q // f q = n}, eulerTerm useTotient M s s' q.1 =
    ∑ q ∈ eulerFiber (k := k) n, eulerTerm useTotient M s s' q
  rw [← Finset.tsum_subtype (eulerFiber (k := k) n) (eulerTerm useTotient M s s')]
  refine tsum_eq_tsum_of_ne_zero_bij (fun q => ⟨q.1.1, (mem_eulerFiber_iff.mp q.1.2).2.2.2⟩)
    (fun a b h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')) ?_ (fun _ => rfl)
  intro ⟨q, hfq⟩ hne
  have hmem : q ∈ eulerFiber n := by
    by_contra hnot
    have hnot' : q ∉ eulerFiber (f q) := by rw [show f q = n from hfq]; exact hnot
    exact hne (eulerTerm_eq_zero_of_not_mem_eulerFiber useTotient M s s' q hnot')
  exact ⟨⟨⟨q, hmem⟩, hne⟩, rfl⟩

/-- Exact Euler product factorization of `eulerGlobal` for `0 < (s j).re` and `0 < (s' j).re`. -/
theorem eulerGlobal_hasProd (useTotient : Bool) {k : ℕ} (M : ℕ)
    {s s' : Fin k → ℂ} (hs : ∀ j, 0 < (s j).re) (hs' : ∀ j, 0 < (s' j).re) :
    HasProd (fun p : Nat.Primes =>
      if (p : ℕ) ∣ M then (1 : ℂ) else localFactor useTotient p s s')
      (eulerGlobal useTotient M s s') := by
  have hsum_n : Summable (fun n : ℕ => ‖eulerArith useTotient M s s' n‖) :=
    (sum_norm_fiber_summable useTotient M hs hs').of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => norm_sum_le _ _
  have hep := (eulerArith_isMultiplicative useTotient M s s').eulerProduct_hasProd hsum_n
  rw [← eulerGlobal_eq_tsum_eulerArith useTotient M hs hs'] at hep
  have hfactor : ∀ p : Nat.Primes,
      (∑' r : ℕ, eulerArith useTotient M s s' ((p : ℕ) ^ r)) =
        if (p : ℕ) ∣ M then (1 : ℂ) else localFactor useTotient p s s' := by
    intro p
    rw [tsum_eq_sum (s := {0, 1})]
    · rw [Finset.sum_pair (by decide), pow_zero, pow_one,
          eulerArith_one, eulerArith_prime useTotient M s s' p.2]
      split_ifs <;> ring
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact eulerArith_prime_pow_ge_two useTotient M s s' p.2 (by omega)
  simpa only [hfactor] using hep

/-! ### 3. Local Euler factor comparison (Polymath8b eq. (40)) -/

private lemma norm_prod_one_add_sub_one_sub_sum_le {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ i ∈ s, ‖b i‖ ≤ r) :
    ‖(∏ i ∈ s, (1 + b i)) - (1 + ∑ i ∈ s, b i)‖ ≤
      (1 + r) ^ s.card - 1 - (s.card : ℝ) * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.card_insert_of_notMem has]
    have hba : ‖b a‖ ≤ r := hb a (Finset.mem_insert_self a s)
    have hbs : ∀ i ∈ s, ‖b i‖ ≤ r := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ihs := ih hbs
    set P : ℂ := ∏ i ∈ s, (1 + b i)
    set S : ℂ := ∑ i ∈ s, b i
    have hS : ‖S‖ ≤ (s.card : ℝ) * r :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hbs).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    have hP_sub : ‖P - 1‖ ≤ (1 + r) ^ s.card - 1 := by
      have : P - 1 = (P - (1 + S)) + S := by ring
      rw [this]
      exact (norm_add_le _ _).trans (by linarith)
    rw [show (1 + b a) * P - (1 + (b a + S)) = (P - (1 + S)) + b a * (P - 1) by ring]
    calc ‖(P - (1 + S)) + b a * (P - 1)‖
        ≤ ‖P - (1 + S)‖ + ‖b a‖ * ‖P - 1‖ := by
          simpa [norm_mul] using norm_add_le (P - (1 + S)) (b a * (P - 1))
      _ ≤ ((1 + r) ^ s.card - 1 - (s.card : ℝ) * r) + r * ((1 + r) ^ s.card - 1) :=
          add_le_add ihs (mul_le_mul hba hP_sub (norm_nonneg _) hr)
      _ = (1 + r) ^ (s.card + 1) - 1 - ((s.card + 1 : ℕ) : ℝ) * r := by
          rw [pow_succ]; push_cast; ring

private lemma one_add_pow_sub_one_le (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + r) ^ k - 1 ≤ (2 : ℝ) ^ k * r := by
  induction k with
  | zero => simpa using hr0
  | succ m ih =>
    have hpm : (1 + r) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith

private lemma one_add_pow_sub_lin_le (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + r) ^ k - 1 - (k : ℝ) * r ≤ (2 : ℝ) ^ k * r ^ 2 := by
  induction k with
  | zero => simpa using sq_nonneg r
  | succ m ih =>
    have h1 := one_add_pow_sub_one_le m hr0 hr1
    rw [pow_succ, pow_succ]
    push_cast
    nlinarith

/-- Uniform `O_k(1 / p²)` local Euler factor approximation (Polymath8b eq. (40)),
simultaneously for both `useTotient = false` and `useTotient = true`. -/
theorem norm_localFactor_div_mainFactor_sub_one_le (useTotient : Bool) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, p.Prime → ∀ {s s' : Fin k → ℂ},
      (∀ j, 0 < (s j).re) → (∀ j, 0 < (s' j).re) →
        mainFactor p s s' ≠ 0 ∧
        ‖localFactor useTotient p s s' / mainFactor p s s' - 1‖ ≤ C / (p : ℝ) ^ 2 := by
  set C₀ : ℝ := (6 : ℝ) ^ k * ((6 * k : ℝ) + (8 * k : ℝ) + 245 * (5 : ℝ) ^ k) + 1
  refine ⟨C₀, by positivity, fun {p} hp {s s'} hs hs' => ?_⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu_le : ∀ j, ‖(p : ℂ) ^ (-s j)‖ ≤ 1 := fun j => by
    rw [norm_nat_cpow_eq p hp.one_le]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp; linarith [hs j])
  have hv_le : ∀ j, ‖(p : ℂ) ^ (-s' j)‖ ≤ 1 := fun j => by
    rw [norm_nat_cpow_eq p hp.one_le]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp; linarith [hs' j])
  have hmain_lb : (1 / 6 : ℝ) ^ k ≤ ‖mainFactor p s s'‖ := by
    unfold mainFactor
    rw [norm_prod]
    calc (1 / 6 : ℝ) ^ k = ∏ _j : Fin k, (1 / 6 : ℝ) := by simp
      _ ≤ ∏ j : Fin k,
            ‖(1 - (p : ℂ) ^ (-(1 + s j))) * (1 - (p : ℂ) ^ (-(1 + s' j))) /
              (1 - (p : ℂ) ^ (-(1 + s j + s' j)))‖ := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
          rw [norm_div, norm_mul]
          have hpow_half : ∀ z : ℂ, 1 ≤ z.re → ‖(p : ℂ) ^ (-z)‖ ≤ 1 / 2 := fun z hz => by
            rw [norm_nat_cpow_eq p hp.one_le]
            calc (p : ℝ) ^ (-z).re ≤ (p : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith)
              _ = 1 / (p : ℝ) := by rw [Real.rpow_neg_one, one_div]
              _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp2
          have h1 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + s j))‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(1 + s j)))
            rw [norm_one] at this
            linarith [hpow_half (1 + s j) (by simp; linarith [hs j])]
          have h2 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + s' j))‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(1 + s' j)))
            rw [norm_one] at this
            linarith [hpow_half (1 + s' j) (by simp; linarith [hs' j])]
          have h3_lb : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + s j + s' j))‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(1 + s j + s' j)))
            rw [norm_one] at this
            linarith [hpow_half (1 + s j + s' j) (by simp; linarith [hs j, hs' j])]
          have h3_ub : ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + s j + s' j))‖ ≤ 3 / 2 := by
            have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-(1 + s j + s' j)))
            rw [norm_one] at this
            linarith [hpow_half (1 + s j + s' j) (by simp; linarith [hs j, hs' j])]
          calc (1 / 6 : ℝ) = ((1 / 2) * (1 / 2)) / (3 / 2) := by norm_num
            _ ≤ _ := div_le_div₀ (by positivity)
                (mul_le_mul h1 h2 (by positivity) (by linarith)) (by linarith) h3_ub
  have hmain_ne : mainFactor p s s' ≠ 0 := fun h => by
    rw [h, norm_zero] at hmain_lb
    linarith [show (0 : ℝ) < (1 / 6 : ℝ) ^ k by positivity]
  refine ⟨hmain_ne, ?_⟩
  let u : Fin k → ℂ := fun j => (p : ℂ) ^ (-s j)
  let v : Fin k → ℂ := fun j => (p : ℂ) ^ (-s' j)
  let mid : ℂ := 1 + (p : ℂ)⁻¹ * ∑ j : Fin k, (-u j - v j + u j * v j)
  have hlocal_mid : ‖localFactor useTotient p s s' - mid‖ ≤ (6 * k : ℝ) / (p : ℝ) ^ 2 := by
    have hsub : localFactor useTotient p s s' - mid =
        ((sieveDenom useTotient p : ℂ)⁻¹ - (p : ℂ)⁻¹) * ∑ j : Fin k, (-u j - v j + u j * v j) := by
      simp only [localFactor, mid, u, v]
      have heq_sum : ∑ j : Fin k, (-(p : ℂ) ^ (-s j) - (p : ℂ) ^ (-s' j) + (p : ℂ) ^ (-s j - s' j)) =
          ∑ j : Fin k, (-(p : ℂ) ^ (-s j) - (p : ℂ) ^ (-s' j) + (p : ℂ) ^ (-s j) * (p : ℂ) ^ (-s' j)) :=
        Finset.sum_congr rfl fun j _ => by
          rw [show -s j - s' j = -s j + -s' j by ring, Complex.cpow_add _ _ hp_ne]
      rw [heq_sum]; ring
    rw [hsub, norm_mul]
    have hdenom : ‖(sieveDenom useTotient p : ℂ)⁻¹ - (p : ℂ)⁻¹‖ ≤ 2 / (p : ℝ) ^ 2 := by
      rw [show (sieveDenom useTotient p : ℂ)⁻¹ - (p : ℂ)⁻¹ =
          (((sieveDenom useTotient p : ℝ)⁻¹ - (p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
      exact sieveDenom_inv_sub_inv_le useTotient hp
    have hsum_bd : ‖∑ j : Fin k, (-u j - v j + u j * v j)‖ ≤ (3 * k : ℝ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (3 : ℝ)) fun j _ => by
        have h1 : ‖-u j - v j + u j * v j‖ ≤ ‖u j‖ + ‖v j‖ + ‖u j‖ * ‖v j‖ := by
          calc ‖-u j - v j + u j * v j‖ ≤ ‖-u j - v j‖ + ‖u j * v j‖ := norm_add_le _ _
            _ ≤ (‖-u j‖ + ‖v j‖) + ‖u j‖ * ‖v j‖ := by
                rw [norm_mul]; exact add_le_add_left (norm_sub_le _ _) _
            _ = ‖u j‖ + ‖v j‖ + ‖u j‖ * ‖v j‖ := by rw [norm_neg]
        show ‖-u j - v j + u j * v j‖ ≤ (3 : ℝ)
        nlinarith [hu_le j, hv_le j, norm_nonneg (u j), norm_nonneg (v j)]).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
    exact (mul_le_mul hdenom hsum_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  let a : Fin k → ℂ := fun j => (p : ℂ)⁻¹ * (-u j - v j + u j * v j)
  let e : Fin k → ℂ := fun j =>
    (p : ℂ)⁻¹ ^ 2 * (u j * v j * (1 - u j - v j + u j * v j)) / (1 - (p : ℂ)⁻¹ * (u j * v j))
  have hden_lb : ∀ j, (1 / 2 : ℝ) ≤ ‖1 - (p : ℂ)⁻¹ * (u j * v j)‖ := fun j => by
    have hsub := norm_sub_norm_le (1 : ℂ) ((p : ℂ)⁻¹ * (u j * v j))
    rw [norm_one, norm_mul, norm_mul, norm_inv, Complex.norm_natCast] at hsub
    have hle : (p : ℝ)⁻¹ * (‖u j‖ * ‖v j‖) ≤ 1 / 2 := by
      calc (p : ℝ)⁻¹ * (‖u j‖ * ‖v j‖) ≤ (p : ℝ)⁻¹ * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hu_le j) (hv_le j) (norm_nonneg _) zero_le_one)
              (by positivity)
        _ = 1 / (p : ℝ) := by ring
        _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp2
    linarith
  have hmain_eq : mainFactor p s s' = ∏ j : Fin k, (1 + (a j + e j)) := by
    unfold mainFactor
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : (p : ℂ) ^ (-(1 + s j)) = (p : ℂ)⁻¹ * u j := by
      rw [neg_add, Complex.cpow_add _ _ hp_ne, Complex.cpow_neg_one]
    have h2 : (p : ℂ) ^ (-(1 + s' j)) = (p : ℂ)⁻¹ * v j := by
      rw [neg_add, Complex.cpow_add _ _ hp_ne, Complex.cpow_neg_one]
    have h3 : (p : ℂ) ^ (-(1 + s j + s' j)) = (p : ℂ)⁻¹ * (u j * v j) := by
      rw [show -(1 + s j + s' j) = -1 + (-s j + -s' j) by ring,
          Complex.cpow_add _ _ hp_ne, Complex.cpow_neg_one, Complex.cpow_add _ _ hp_ne]
    have hd_ne : 1 - (p : ℂ)⁻¹ * (u j * v j) ≠ 0 := fun h => by
      have := hden_lb j; rw [h, norm_zero] at this; linarith
    rw [h1, h2, h3, div_eq_iff hd_ne]
    simp only [a, e]
    rw [← add_assoc, add_mul, div_mul_cancel₀ _ hd_ne]
    ring
  have he_le : ∀ j, ‖e j‖ ≤ 8 / (p : ℝ) ^ 2 := fun j => by
    simp only [e, norm_div, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    have h4 : ‖1 - u j - v j + u j * v j‖ ≤ 4 := by
      calc ‖1 - u j - v j + u j * v j‖ ≤ ‖1 - u j - v j‖ + ‖u j * v j‖ := norm_add_le _ _
        _ ≤ (‖1 - u j‖ + ‖v j‖) + ‖u j‖ * ‖v j‖ := by
            rw [norm_mul]; exact add_le_add_left (norm_sub_le _ _) _
        _ ≤ (1 + ‖u j‖ + ‖v j‖) + ‖u j‖ * ‖v j‖ := by
            have := norm_sub_le (1 : ℂ) (u j); rw [norm_one] at this; linarith
        _ ≤ 4 := by nlinarith [hu_le j, hv_le j, norm_nonneg (u j), norm_nonneg (v j)]
    calc (p : ℝ)⁻¹ ^ 2 * (‖u j‖ * ‖v j‖ * ‖1 - u j - v j + u j * v j‖) /
            ‖1 - (p : ℂ)⁻¹ * (u j * v j)‖
        ≤ (p : ℝ)⁻¹ ^ 2 * (1 * 1 * 4) / (1 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul (hu_le j) (hv_le j) (norm_nonneg _) zero_le_one) h4
              (norm_nonneg _) (by positivity)) (by positivity)) (by norm_num) (hden_lb j)
      _ = 8 / (p : ℝ) ^ 2 := by ring
  have hb_le : ∀ j, ‖a j + e j‖ ≤ 7 / (p : ℝ) := fun j => by
    have ha_le : ‖a j‖ ≤ 3 / (p : ℝ) := by
      simp only [a, norm_mul, norm_inv, Complex.norm_natCast]
      have h3 : ‖-u j - v j + u j * v j‖ ≤ 3 := by
        calc ‖-u j - v j + u j * v j‖ ≤ ‖-u j - v j‖ + ‖u j * v j‖ := norm_add_le _ _
          _ ≤ (‖-u j‖ + ‖v j‖) + ‖u j‖ * ‖v j‖ := by
              rw [norm_mul]; exact add_le_add_left (norm_sub_le _ _) _
          _ = ‖u j‖ + ‖v j‖ + ‖u j‖ * ‖v j‖ := by rw [norm_neg]
          _ ≤ 3 := by nlinarith [hu_le j, hv_le j, norm_nonneg (u j), norm_nonneg (v j)]
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
    have h8 : 8 / (p : ℝ) ^ 2 ≤ 8 / (2 * (p : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have he_lin : ‖e j‖ ≤ 4 / (p : ℝ) := (he_le j).trans (h8.trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add ha_le he_lin).trans_eq (by ring))
  have hmain_mid : ‖mainFactor p s s' - mid‖ ≤
      ((8 * k : ℝ) + 245 * (5 : ℝ) ^ k) / (p : ℝ) ^ 2 := by
    have hmid_eq : mid = 1 + ∑ j : Fin k, a j := by simp only [mid, a, Finset.mul_sum]
    rw [hmain_eq, show (∏ j : Fin k, (1 + (a j + e j))) - mid =
        ((∏ j : Fin k, (1 + (a j + e j))) - (1 + ∑ j : Fin k, (a j + e j))) +
        ∑ j : Fin k, e j by rw [hmid_eq, Finset.sum_add_distrib]; ring]
    have hsum_e : ‖∑ j : Fin k, e j‖ ≤ (8 * k : ℝ) / (p : ℝ) ^ 2 :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => he_le j).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
    have hrem : ‖(∏ j : Fin k, (1 + (a j + e j))) - (1 + ∑ j : Fin k, (a j + e j))‖ ≤
        245 * (5 : ℝ) ^ k / (p : ℝ) ^ 2 := by
      by_cases hp7 : (7 : ℝ) ≤ (p : ℝ)
      · have h1 := norm_prod_one_add_sub_one_sub_sum_le (Finset.univ : Finset (Fin k))
          (fun j => a j + e j) (by positivity : 0 ≤ 7 / (p : ℝ)) (fun j _ => hb_le j)
        simp only [Finset.card_fin] at h1
        have h2 := one_add_pow_sub_lin_le k (by positivity : 0 ≤ 7 / (p : ℝ))
          ((div_le_one hp_pos).mpr hp7)
        have h25 : (2 : ℝ) ^ k ≤ (5 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        calc ‖(∏ j : Fin k, (1 + (a j + e j))) - (1 + ∑ j : Fin k, (a j + e j))‖
            ≤ (2 : ℝ) ^ k * (7 / (p : ℝ)) ^ 2 := h1.trans h2
          _ = 49 * (2 : ℝ) ^ k / (p : ℝ) ^ 2 := by ring
          _ ≤ 245 * (5 : ℝ) ^ k / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right
              (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) k]) (by positivity)
      · have hprod_le : ‖∏ j : Fin k, (1 + (a j + e j))‖ ≤ (5 : ℝ) ^ k := by
          rw [norm_prod]
          have h2 : 1 + 7 / (p : ℝ) ≤ 5 := by
            have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 7) (by norm_num) hp2
            linarith
          refine (Finset.prod_le_prod₀ (g := fun _ => (5 : ℝ)) (fun _ _ => norm_nonneg _)
            fun j _ => ?_).trans_eq (by simp)
          refine (norm_add_le 1 _).trans ?_
          rw [norm_one]; linarith [hb_le j]
        have hlin_5k : 1 + (7 / 2 : ℝ) * k ≤ 4 * (5 : ℝ) ^ k := by
          clear * -
          induction k with
          | zero => norm_num
          | succ m ihm =>
            push_cast; rw [pow_succ]
            nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5) (n := m)]
        have hlin_le : ‖1 + ∑ j : Fin k, (a j + e j)‖ ≤ 4 * (5 : ℝ) ^ k := by
          refine ((norm_add_le 1 _).trans (by
            rw [norm_one]
            refine add_le_add_right ((norm_sum_le _ _).trans ?_) 1
            calc ∑ j : Fin k, ‖a j + e j‖ ≤ ∑ _j : Fin k, (7 / (p : ℝ)) :=
                  Finset.sum_le_sum fun j _ => hb_le j
              _ = (7 / (p : ℝ)) * k := by simp [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ (7 / 2 : ℝ) * k := mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2) (by positivity))).trans
            hlin_5k
        calc ‖(∏ j : Fin k, (1 + (a j + e j))) - (1 + ∑ j : Fin k, (a j + e j))‖
            ≤ 5 * (5 : ℝ) ^ k := (norm_sub_le _ _).trans (by linarith)
          _ ≤ 245 * (5 : ℝ) ^ k / (p : ℝ) ^ 2 := by
              rw [le_div_iff₀ (by positivity)]
              have hp2_le : (p : ℝ) ^ 2 ≤ 49 := by nlinarith
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) k]
    exact (norm_add_le _ _).trans ((add_le_add hrem hsum_e).trans_eq (by ring))
  have hdiff : ‖localFactor useTotient p s s' - mainFactor p s s'‖ ≤
      ((6 * k : ℝ) + (8 * k : ℝ) + 245 * (5 : ℝ) ^ k) / (p : ℝ) ^ 2 := by
    rw [show localFactor useTotient p s s' - mainFactor p s s' =
        (localFactor useTotient p s s' - mid) - (mainFactor p s s' - mid) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add hlocal_mid hmain_mid).trans_eq (by ring))
  rw [show localFactor useTotient p s s' / mainFactor p s s' - 1 =
      (localFactor useTotient p s s' - mainFactor p s s') / mainFactor p s s' by
        field_simp [hmain_ne], norm_div]
  calc ‖localFactor useTotient p s s' - mainFactor p s s'‖ / ‖mainFactor p s s'‖
      ≤ (((6 * k : ℝ) + (8 * k : ℝ) + 245 * (5 : ℝ) ^ k) / (p : ℝ) ^ 2) / ((1 / 6 : ℝ) ^ k) :=
        div_le_div₀ (by positivity) hdiff (by positivity) hmain_lb
    _ = ((6 : ℝ) ^ k * ((6 * k : ℝ) + (8 * k : ℝ) + 245 * (5 : ℝ) ^ k)) / (p : ℝ) ^ 2 := by
        rw [one_div, inv_pow, div_inv_eq_mul]; ring
    _ ≤ C₀ / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right (by dsimp [C₀]; linarith) (by positivity)

private lemma hasProd_inv_of_ne_zero {ι : Type*} {f : ι → ℂ} {a : ℂ} (hf : HasProd f a)
    (ha : a ≠ 0) : HasProd (fun i => (f i)⁻¹) a⁻¹ := by
  have h := Filter.Tendsto.inv₀ hf ha
  refine h.congr fun S => ?_
  exact (Finset.prod_inv_distrib _).symm

/-- Zeta-ratio factorization of `eulerGlobal`:
`eulerGlobal = R * ∏ j, modZeta M (1 + s j + s' j) / (modZeta M (1 + s j) * modZeta M (1 + s' j))`
where `‖R - 1‖ ≤ exp (C_k / w) - 1` whenever every prime `p ∤ M` satisfies `w < p`. -/
theorem eulerGlobal_factorization (useTotient : Bool) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (w : ℕ) {s s' : Fin k → ℂ},
      M ≠ 0 → 1 ≤ w →
      (∀ p : ℕ, p.Prime → ¬ p ∣ M → w < p) →
      (∀ j, 0 < (s j).re) → (∀ j, 0 < (s' j).re) →
        ∃ R : ℂ,
          eulerGlobal useTotient M s s' =
            R * ∏ j : Fin k,
              modZeta M (1 + s j + s' j) /
                (modZeta M (1 + s j) * modZeta M (1 + s' j)) ∧
          ‖R - 1‖ ≤ Real.exp (C / (w : ℝ)) - 1 := by
  obtain ⟨C, hC, hC_prop⟩ := norm_localFactor_div_mainFactor_sub_one_le useTotient k
  refine ⟨C, hC, fun M w {s s'} hM hw hwp hs hs' => ?_⟩
  let ratio : Nat.Primes → ℂ := fun p =>
    if (p : ℕ) ∣ M then 1 else localFactor useTotient p s s' / mainFactor p s s'
  have hmain_hasProd : HasProd (fun p : Nat.Primes =>
      if (p : ℕ) ∣ M then (1 : ℂ) else mainFactor p s s')
      (∏ j : Fin k, modZeta M (1 + s j + s' j) /
        (modZeta M (1 + s j) * modZeta M (1 + s' j))) := by
    have hfin : ∀ j : Fin k,
        HasProd (fun p : Nat.Primes =>
          if (p : ℕ) ∣ M then (1 : ℂ) else
            (1 - (p : ℂ) ^ (-(1 + s j))) * (1 - (p : ℂ) ^ (-(1 + s' j))) /
              (1 - (p : ℂ) ^ (-(1 + s j + s' j))))
          (modZeta M (1 + s j + s' j) / (modZeta M (1 + s j) * modZeta M (1 + s' j))) := by
      intro j
      have h1 := hasProd_inv_of_ne_zero
        (modZeta_hasProd (M := M) hM (s := 1 + s j) (by simp; linarith [hs j]))
        (modZeta_ne_zero (by simp; linarith [hs j]))
      have h2 := hasProd_inv_of_ne_zero
        (modZeta_hasProd (M := M) hM (s := 1 + s' j) (by simp; linarith [hs' j]))
        (modZeta_ne_zero (by simp; linarith [hs' j]))
      have h3 := modZeta_hasProd (M := M) hM (s := 1 + s j + s' j) (by simp; linarith [hs j, hs' j])
      have h12 : HasProd (fun p : Nat.Primes =>
          (if (p : ℕ) ∣ M then (1 : ℂ) else (1 - (p : ℂ) ^ (-(1 + s j)))⁻¹)⁻¹ *
          (if (p : ℕ) ∣ M then (1 : ℂ) else (1 - (p : ℂ) ^ (-(1 + s' j)))⁻¹)⁻¹)
          ((modZeta M (1 + s j))⁻¹ * (modZeta M (1 + s' j))⁻¹) :=
        HasProd.mul h1 h2
      convert HasProd.mul h3 h12 using 1
      · funext p
        split_ifs
        · simp
        · rw [inv_inv, inv_inv, div_eq_mul_inv]; ring
      · rw [div_eq_mul_inv, mul_inv]
    have hprod := hasProd_prod (s := (Finset.univ : Finset (Fin k))) (fun j _ => hfin j)
    refine hprod.congr_fun fun p => ?_
    split_ifs <;> simp [mainFactor]
  have hmain_lim_ne : (∏ j : Fin k, modZeta M (1 + s j + s' j) /
      (modZeta M (1 + s j) * modZeta M (1 + s' j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      div_ne_zero (modZeta_ne_zero (by simp; linarith [hs j, hs' j]))
        (mul_ne_zero (modZeta_ne_zero (by simp; linarith [hs j]))
          (modZeta_ne_zero (by simp; linarith [hs' j])))
  have hloc_hasProd := eulerGlobal_hasProd useTotient M hs hs'
  have hratio_hasProd : HasProd ratio
      (eulerGlobal useTotient M s s' /
        ∏ j : Fin k, modZeta M (1 + s j + s' j) /
          (modZeta M (1 + s j) * modZeta M (1 + s' j))) := by
    convert HasProd.mul hloc_hasProd (hasProd_inv_of_ne_zero hmain_hasProd hmain_lim_ne) using 1
    · funext p
      simp only [ratio]
      split_ifs
      · simp
      · rw [div_eq_mul_inv]
    · exact div_eq_mul_inv _ _
  refine ⟨eulerGlobal useTotient M s s' /
      ∏ j : Fin k, modZeta M (1 + s j + s' j) /
        (modZeta M (1 + s j) * modZeta M (1 + s' j)),
    (div_mul_cancel₀ _ hmain_lim_ne).symm, ?_⟩
  have hnorm_lim : Tendsto (fun S : Finset Nat.Primes => ‖(∏ p ∈ S, ratio p) - 1‖) atTop
      (𝓝 ‖(eulerGlobal useTotient M s s' /
        ∏ j : Fin k, modZeta M (1 + s j + s' j) /
          (modZeta M (1 + s j) * modZeta M (1 + s' j))) - 1‖) :=
    (hratio_hasProd.sub_const 1).norm
  refine le_of_tendsto hnorm_lim (Filter.Eventually.of_forall fun S => ?_)
  rw [show ∏ p ∈ S, ratio p = ∏ p ∈ S, (1 + (ratio p - 1)) from
    Finset.prod_congr rfl fun p _ => by ring]
  refine (norm_prod_one_add_sub_one_le S (fun p => ratio p - 1)).trans ?_
  refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
  have hsum_le : ∑ p ∈ S, ‖ratio p - 1‖ ≤
      ∑ p ∈ S.filter (fun p : Nat.Primes => ¬ (p : ℕ) ∣ M), C / ((p : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [ratio]
    by_cases hpM : (p : ℕ) ∣ M
    · simp [hpM]
    · simp only [hpM, ↓reduceIte]; exact (hC_prop p.2 hs hs').2
  refine hsum_le.trans ?_
  have htele : ∀ n : ℕ, 1 ≤ n →
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ hn_pos.ne' hn1_pos.ne', one_mul, mul_one,
        show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by
        have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [sq]; exact mul_le_mul_of_nonneg_right this hn1_pos.le)
  have hnat_sum : ∀ T : Finset ℕ, (∀ n ∈ T, w < n) →
      ∑ n ∈ T, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (w : ℝ) := by
    intro T hT
    by_cases hne : T.Nonempty
    · set M_max : ℕ := T.max' hne
      have hsubT : T ⊆ Finset.Icc (w + 1) M_max := fun n hn =>
        Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (hT n hn), Finset.le_max' T n hn⟩
      calc ∑ n ∈ T, (1 : ℝ) / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Finset.Icc (w + 1) M_max, (1 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ => by positivity
        _ ≤ ∑ n ∈ Finset.Icc (w + 1) M_max, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_ge : w + 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have h := htele (n - 1) (by omega)
            rwa [Nat.sub_add_cancel (by omega)] at h
        _ ≤ 1 / (w : ℝ) := by
            have hlen : ∀ m : ℕ,
                ∑ n ∈ Finset.Icc (w + 1) (w + m), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                  1 / (w : ℝ) - 1 / ((w + m : ℕ) : ℝ) := by
              intro m
              induction m with
              | zero => simp
              | succ r ihr =>
                rw [show Finset.Icc (w + 1) (w + (r + 1)) =
                    insert (w + (r + 1)) (Finset.Icc (w + 1) (w + r)) by
                  ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
                  Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihr,
                  show w + (r + 1) - 1 = w + r by omega]
                try ring
            have hge : w ≤ M_max := by
              obtain ⟨n, hn⟩ := hne
              exact le_trans (hT n hn).le (Finset.le_max' T n hn)
            rw [show M_max = w + (M_max - w) by omega, hlen]
            linarith [show (0 : ℝ) ≤ 1 / ((w + (M_max - w) : ℕ) : ℝ) by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  calc ∑ p ∈ S.filter (fun p : Nat.Primes => ¬ (p : ℕ) ∣ M), C / ((p : ℕ) : ℝ) ^ 2
      = C * ∑ n ∈ (S.filter (fun p : Nat.Primes => ¬ (p : ℕ) ∣ M)).image
            (fun p : Nat.Primes => (p : ℕ)),
          (1 : ℝ) / (n : ℝ) ^ 2 := by
        have himg := Finset.sum_image (s := S.filter (fun p : Nat.Primes => ¬ (p : ℕ) ∣ M))
          (g := fun p : Nat.Primes => (p : ℕ)) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
          (fun _ _ _ _ h => Nat.Primes.coe_nat_injective h)
        refine Eq.trans ?_ (congrArg (fun t => C * t) himg).symm
        refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ C * (1 / (w : ℝ)) := mul_le_mul_of_nonneg_left
        (hnat_sum _ fun n hn => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
          exact hwp p.1 p.2 (Finset.mem_filter.mp hp).2) hC.le
    _ = C / (w : ℝ) := by ring

/-! ### 4. Fubini representation and crude bounds -/

/-- Rewriting `lemma41Sum` via Fubini's theorem as an integral of `eulerGlobal` (eq. (38)). -/
theorem lemma41Sum_eq_integral (useTotient : Bool) {k : ℕ}
    (F G : Fin k → ℝ → ℝ)
    (hFG : ∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧
                ContDiff ℝ ∞ (G j) ∧ HasCompactSupport (G j))
    (N : ℕ) {x : ℝ} (hx : 1 < x) :
    (lemma41Sum useTotient F G N x : ℂ) =
      ∫ v : (Fin k → ℝ) × (Fin k → ℝ),
        eulerGlobal useTotient (sieveParamW x * N)
          (fun j => (1 + Complex.I * v.1 j) / (Real.log x : ℂ))
          (fun j => (1 + Complex.I * v.2 j) / (Real.log x : ℂ)) *
        ∏ j : Fin k, fourierRep (F j) (v.1 j) * fourierRep (G j) (v.2 j) := by
  classical
  have hlogx : 0 < Real.log x := Real.log_pos hx
  set M : ℕ := sieveParamW x * N
  let sFun : (Fin k → ℝ) → Fin k → ℂ := fun ξ j => (1 + Complex.I * ξ j) / (Real.log x : ℂ)
  let W_wt : (Fin k → ℝ) × (Fin k → ℝ) → ℂ := fun v =>
    ∏ j : Fin k, fourierRep (F j) (v.1 j) * fourierRep (G j) (v.2 j)
  let h : (Fin k → ℕ) × (Fin k → ℕ) → (Fin k → ℝ) × (Fin k → ℝ) → ℂ :=
    fun q v => eulerTerm useTotient M (sFun v.1) (sFun v.2) q * W_wt v
  have hW_int : Integrable W_wt := by
    have h1 : Integrable (fun ξ : Fin k → ℝ => ∏ j : Fin k, ‖fourierRep (F j) (ξ j)‖) :=
      Integrable.fintype_prod fun j => (fourierRep_integrable (hFG j).1 (hFG j).2.1).norm
    have h2 : Integrable (fun ξ' : Fin k → ℝ => ∏ j : Fin k, ‖fourierRep (G j) (ξ' j)‖) :=
      Integrable.fintype_prod fun j => (fourierRep_integrable (hFG j).2.2.1 (hFG j).2.2.2).norm
    refine (h1.mul_prod h2).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (continuous_finsetProd _ fun j _ =>
        ((fourierRep_continuous (hFG j).1 (hFG j).2.1).comp
          ((continuous_apply j).comp continuous_fst)).mul
        ((fourierRep_continuous (hFG j).2.2.1 (hFG j).2.2.2).comp
          ((continuous_apply j).comp continuous_snd))).aestronglyMeasurable
    · simp only [W_wt, norm_prod, norm_mul, Finset.prod_mul_distrib, le_refl]
  let s₀ : Fin k → ℂ := fun _ => (1 / Real.log x : ℂ)
  have hs₀_pos : ∀ j, 0 < (s₀ j).re := fun _ => by simp [s₀, hlogx]
  have hnorm_eq : ∀ q v, ‖h q v‖ = ‖eulerTerm useTotient M s₀ s₀ q‖ * ‖W_wt v‖ := by
    intro q v
    simp only [h, norm_mul]; congr 1
    unfold eulerTerm
    split_ifs with hcond
    · simp only [norm_prod, norm_div, norm_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [norm_nat_cpow_eq (q.1 j) (hcond.1 j).1, norm_nat_cpow_eq (q.2 j) (hcond.1 j).2,
          norm_nat_cpow_eq (q.1 j) (hcond.1 j).1, norm_nat_cpow_eq (q.2 j) (hcond.1 j).2]
      simp [sFun, s₀]
    · simp
  have hterm_sum : Summable (fun q => ‖eulerTerm useTotient M s₀ s₀ q‖) :=
    summable_norm_eulerTerm useTotient M hs₀_pos hs₀_pos
  have hswap : ∫ v, (∑' q, h q v) = ∑' q, ∫ v, h q v := by
    refine MeasureTheory.integral_tsum ?_ ?_
    · intro q
      unfold h
      refine ((?_ : Continuous _).mul ?_).aestronglyMeasurable
      · unfold eulerTerm
        split_ifs with hcond
        · refine continuous_finsetProd _ fun j _ => continuous_const.div ?_ ?_
          · refine (continuous_const.mul ?_).mul ?_
            · exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hcond.1 j).1)))
            · exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hcond.1 j).2)))
          · intro v
            refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
            · exact_mod_cast (sieveDenom_pos useTotient
                (Nat.lcm_pos (hcond.1 j).1 (hcond.1 j).2)).ne'
            · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hcond.1 j).1)))
            · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hcond.1 j).2)))
        · exact continuous_const
      · exact continuous_finsetProd _ fun j _ =>
          ((fourierRep_continuous (hFG j).1 (hFG j).2.1).comp
            ((continuous_apply j).comp continuous_fst)).mul
          ((fourierRep_continuous (hFG j).2.2.1 (hFG j).2.2.2).comp
            ((continuous_apply j).comp continuous_snd))
    · have hlint : ∀ q, ∫⁻ v, ‖h q v‖ₑ =
          ENNReal.ofReal ‖eulerTerm useTotient M s₀ s₀ q‖ * ∫⁻ v, ‖W_wt v‖ₑ := by
        intro q
        simp_rw [← ofReal_norm, hnorm_eq q,
          ENNReal.ofReal_mul (norm_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [hlint, ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top
        (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hterm_sum]
            exact ENNReal.ofReal_ne_top)
        (ne_of_lt hW_int.2)
  have hrhs_eq : ∫ v, eulerGlobal useTotient M (sFun v.1) (sFun v.2) * W_wt v =
      ∑' q, ∫ v, h q v := by
    rw [← hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by
      simp only [eulerGlobal, h, tsum_mul_right])
  rw [hrhs_eq, lemma41Sum, Complex.ofReal_tsum]
  refine tsum_congr fun q => ?_
  by_cases hcond : eulerCond M q
  · have hcond' : (∀ j, 1 ≤ q.1 j ∧ 1 ≤ q.2 j) ∧
        (∀ j, (Nat.lcm (q.1 j) (q.2 j)).Coprime (sieveParamW x * N)) ∧
        Pairwise (fun i j => (Nat.lcm (q.1 i) (q.2 i)).Coprime (Nat.lcm (q.1 j) (q.2 j))) := hcond
    rw [if_pos hcond']
    have hq_int : ∫ v : (Fin k → ℝ) × (Fin k → ℝ), h q v =
        (∏ j : Fin k, (ArithmeticFunction.moebius (q.1 j) : ℂ) *
            (ArithmeticFunction.moebius (q.2 j) : ℂ) /
            (sieveDenom useTotient (Nat.lcm (q.1 j) (q.2 j)) : ℂ)) *
        ((∫ ξ : Fin k → ℝ, ∏ j : Fin k, (q.1 j : ℂ) ^ (-sFun ξ j) * fourierRep (F j) (ξ j)) *
         (∫ ξ' : Fin k → ℝ, ∏ j : Fin k, (q.2 j : ℂ) ^ (-sFun ξ' j) * fourierRep (G j) (ξ' j))) := by
      have hrew : (fun v : (Fin k → ℝ) × (Fin k → ℝ) => h q v) =
          fun v => (∏ j : Fin k, (ArithmeticFunction.moebius (q.1 j) : ℂ) *
              (ArithmeticFunction.moebius (q.2 j) : ℂ) /
              (sieveDenom useTotient (Nat.lcm (q.1 j) (q.2 j)) : ℂ)) *
            ((∏ j : Fin k, (q.1 j : ℂ) ^ (-sFun v.1 j) * fourierRep (F j) (v.1 j)) *
             (∏ j : Fin k, (q.2 j : ℂ) ^ (-sFun v.2 j) * fourierRep (G j) (v.2 j))) := by
        ext v
        simp only [h, eulerTerm, if_pos hcond, W_wt, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by rw [Complex.cpow_neg, Complex.cpow_neg]; ring
      rw [hrew, integral_const_mul]
      congr 1
      exact integral_prod_mul (μ := volume) (ν := volume)
        (fun ξ : Fin k → ℝ => ∏ j : Fin k, (q.1 j : ℂ) ^ (-sFun ξ j) * fourierRep (F j) (ξ j))
        (fun ξ' : Fin k → ℝ => ∏ j : Fin k, (q.2 j : ℂ) ^ (-sFun ξ' j) * fourierRep (G j) (ξ' j))
    have hFub1 : (∫ ξ : Fin k → ℝ, ∏ j : Fin k, (q.1 j : ℂ) ^ (-sFun ξ j) * fourierRep (F j) (ξ j)) =
        ∏ j : Fin k, ∫ t : ℝ, (q.1 j : ℂ) ^ (-((1 + Complex.I * t) / (Real.log x : ℂ))) *
          fourierRep (F j) t :=
      MeasureTheory.integral_fintype_prod_volume_eq_prod (fun (j : Fin k) (t : ℝ) =>
        (q.1 j : ℂ) ^ (-((1 + Complex.I * t) / (Real.log x : ℂ))) * fourierRep (F j) t)
    have hFub2 : (∫ ξ : Fin k → ℝ, ∏ j : Fin k, (q.2 j : ℂ) ^ (-sFun ξ j) * fourierRep (G j) (ξ j)) =
        ∏ j : Fin k, ∫ t : ℝ, (q.2 j : ℂ) ^ (-((1 + Complex.I * t) / (Real.log x : ℂ))) *
          fourierRep (G j) t :=
      MeasureTheory.integral_fintype_prod_volume_eq_prod (fun (j : Fin k) (t : ℝ) =>
        (q.2 j : ℂ) ^ (-((1 + Complex.I * t) / (Real.log x : ℂ))) * fourierRep (G j) t)
    rw [hq_int, hFub1, hFub2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    push_cast
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := (fourierRep_logBase (hFG j).1 (hFG j).2.1 hx (hcond.1 j).1).symm
    have h2 := (fourierRep_logBase (hFG j).2.2.1 (hFG j).2.2.2 hx (hcond.1 j).2).symm
    try simp only [neg_div] at h1 h2 ⊢
    rw [h1, h2]
    cases useTotient <;> simp [sieveDenom] <;> ring
  · have hcond' : ¬ ((∀ j, 1 ≤ q.1 j ∧ 1 ≤ q.2 j) ∧
        (∀ j, (Nat.lcm (q.1 j) (q.2 j)).Coprime (sieveParamW x * N)) ∧
        Pairwise (fun i j => (Nat.lcm (q.1 i) (q.2 i)).Coprime (Nat.lcm (q.1 j) (q.2 j)))) := hcond
    rw [if_neg hcond']
    simp [h, eulerTerm, hcond]

private lemma modZeta_log_bound {M : ℕ} {x : ℝ} (hlogx : 1 ≤ Real.log x)
    {z : ℂ} (hz : 1 + 1 / Real.log x ≤ z.re) :
    ‖modZeta M z‖ ≤ 2 * Real.log x ∧ ‖(modZeta M z)⁻¹‖ ≤ 2 * Real.log x := by
  have hlog_pos : 0 < Real.log x := by linarith
  have hδ_pos : 0 < 1 / Real.log x := by positivity
  have hz1 : 1 < z.re := by linarith
  have hzeta_bd : (riemannZeta ((1 + 1 / Real.log x : ℝ) : ℂ)).re ≤ 2 * Real.log x := by
    have h1 := riemannZeta_re_le_one_add_inv hδ_pos
    rw [one_div_one_div] at h1; linarith
  have hmono : (riemannZeta (z.re : ℂ)).re ≤
      (riemannZeta ((1 + 1 / Real.log x : ℝ) : ℂ)).re := by
    have hs1 : 1 < (z.re : ℂ).re := by simpa using hz1
    have hs2 : 1 < ((1 + 1 / Real.log x : ℝ) : ℂ).re := by simp; positivity
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, zeta_eq_tsum_one_div_nat_add_one_cpow hs2]
    have hcast : ∀ (σ : ℝ) (n : ℕ), 1 / ((n : ℂ) + 1) ^ (σ : ℂ) =
        (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) := fun σ n => by
      rw [one_div, ← Complex.cpow_neg,
          show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
    simp_rw [hcast]
    have hsum_of : ∀ σ : ℝ, 1 < σ → Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-σ)) := fun σ hσ =>
      ((Real.summable_nat_rpow_inv.mpr hσ).comp_injective Nat.succ_injective).congr fun n => by
        dsimp only [Function.comp_apply]
        rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]; push_cast; rfl
    have hs1_sum := hsum_of z.re hz1
    have hs2_sum := hsum_of (1 + 1 / Real.log x) (by linarith)
    rw [Complex.re_tsum (Complex.summable_ofReal.mpr hs1_sum),
        Complex.re_tsum (Complex.summable_ofReal.mpr hs2_sum)]
    simp only [Complex.ofReal_re]
    exact hs1_sum.tsum_le_tsum (fun n => Real.rpow_le_rpow_of_exponent_le
      (by linarith : (1 : ℝ) ≤ n + 1) (by linarith)) hs2_sum
  exact ⟨(norm_modZeta_le hz1).trans (hmono.trans hzeta_bd),
         (norm_modZeta_inv_le hz1).trans (hmono.trans hzeta_bd)⟩

private lemma sieveParamW_log_le_eventually :
    ∀ᶠ x in atTop, Real.log (sieveParamW x : ℝ) ≤ 2 * Real.log x := by
  filter_upwards [sieveParamW_le_log_log_sq_eventually,
                  Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)] with x hW hlogx
  have hW_pos : (0 : ℝ) < (sieveParamW x : ℝ) := Nat.cast_pos.mpr (sieveParamW_pos x)
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx
  have hll_pos : 0 < Real.log (Real.log x) := by
    have : (1 : ℝ) ≤ Real.log (Real.log x) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.log x) := Real.log_le_log (Real.exp_pos 1) hlogx
    linarith
  calc Real.log (sieveParamW x : ℝ)
      ≤ Real.log ((Real.log (Real.log x)) ^ 2) := Real.log_le_log hW_pos hW
    _ = 2 * Real.log (Real.log (Real.log x)) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * Real.log (Real.log x) := by linarith [Real.log_le_sub_one_of_pos hll_pos]
    _ ≤ 2 * Real.log x := by linarith [Real.log_le_sub_one_of_pos hlog_pos]

private lemma tendsto_floor_log_log_log_atTop :
    Tendsto (fun x : ℝ => ⌊Real.log (Real.log (Real.log x))⌋₊) atTop atTop := by
  have h : Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  exact Filter.tendsto_atTop.mpr fun n => by
    filter_upwards [h.eventually_ge_atTop (n : ℝ)] with x hx
    exact Nat.le_floor hx

/-! ### 5. Main theorem: Polymath8b Lemma 4.1 (uniform and `Tendsto` forms) -/

private lemma prod_pow_ite_mul {k : ℕ} (a b : Fin k → ℝ) (j : Fin k) (p : ℕ) :
    ∏ i, a i ^ (if i = j then p + 1 else 1) * b i = a j ^ p * ∏ i, a i * b i := by
  have h : ∀ i, a i ^ (if i = j then p + 1 else 1) * b i =
      (if i = j then a j ^ p else 1) * (a i * b i) := by
    intro i
    split_ifs with hi
    · subst hi; rw [pow_succ]; ring
    · rw [pow_one, one_mul]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ j]
  simp

set_option maxHeartbeats 1600000 in
/-- **Polymath8b Lemma 4.1 (eq. (36)), uniform in `N`**:
For any `useTotient : Bool`, `k : ℕ`, smooth (`C^∞`) compactly supported `F G : Fin k → ℝ → ℝ`,
and constants `C K : ℝ`,
`lemma41Sum useTotient F G N x = (c + o(1)) * B(x)^{-k} * (N / φ(N))^k`
uniformly over all `N : ℕ` with `1 ≤ N`, `N.Coprime (sieveParamW x)`, and
`Real.log N ≤ C * (Real.log x) ^ K`. -/
theorem lemma_4_1_uniform (useTotient : Bool) {k : ℕ}
    (F G : Fin k → ℝ → ℝ)
    (hFG : ∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧
                ContDiff ℝ ∞ (G j) ∧ HasCompactSupport (G j))
    (C K : ℝ) :
    let c : ℝ := ∏ j : Fin k, ∫ t in Set.Ioi (0 : ℝ), deriv (F j) t * deriv (G j) t
    ∀ ε > 0, ∀ᶠ x in Filter.atTop, ∀ N : ℕ,
      1 ≤ N → N.Coprime (sieveParamW x) →
      Real.log (N : ℝ) ≤ C * (Real.log x) ^ K →
      |lemma41Sum useTotient F G N x -
        c * (sieveParamB x) ^ (-(k : ℤ)) * ((N : ℝ) / (N.totient : ℝ)) ^ k| ≤
        ε * (sieveParamB x) ^ (-(k : ℤ)) * ((N : ℝ) / (N.totient : ℝ)) ^ k := by
  intro c ε hε
  obtain ⟨CR, hCR, hfac⟩ := eulerGlobal_factorization useTotient k
  set C' : ℝ := max C 0 + 2
  set K' : ℝ := max K 1
  let W_wt : (Fin k → ℝ) × (Fin k → ℝ) → ℂ := fun v =>
    ∏ j : Fin k, fourierRep (F j) (v.1 j) * fourierRep (G j) (v.2 j)
  let ker : (Fin k → ℝ) × (Fin k → ℝ) → ℂ := fun v =>
    ∏ j : Fin k, (1 + Complex.I * v.1 j) * (1 + Complex.I * v.2 j) /
      (2 + Complex.I * v.1 j + Complex.I * v.2 j)
  have hker_norm_le : ∀ v : (Fin k → ℝ) × (Fin k → ℝ),
      ‖ker v‖ ≤ ∏ j : Fin k, (1 + |v.1 j|) * (1 + |v.2 j|) := fun v => by
    simp only [ker, norm_prod, norm_div, norm_mul]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    have hd : (1 : ℝ) ≤ ‖(2 : ℂ) + Complex.I * v.1 j + Complex.I * v.2 j‖ := by
      have := Complex.abs_re_le_norm ((2 : ℂ) + Complex.I * v.1 j + Complex.I * v.2 j)
      simp at this; linarith
    have h1 : ‖(1 : ℂ) + Complex.I * v.1 j‖ ≤ 1 + |v.1 j| :=
      (norm_add_le _ _).trans (by simp [Complex.norm_real])
    have h2 : ‖(1 : ℂ) + Complex.I * v.2 j‖ ≤ 1 + |v.2 j| :=
      (norm_add_le _ _).trans (by simp [Complex.norm_real])
    exact (div_le_self (by positivity) hd).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  let domMain : (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun v =>
    (∏ j : Fin k, (1 + |v.1 j|) * ‖fourierRep (F j) (v.1 j)‖) *
    (∏ j : Fin k, (1 + |v.2 j|) * ‖fourierRep (G j) (v.2 j)‖)
  have hdomMain_int : Integrable domMain :=
    (Integrable.fintype_prod fun j => by
      simpa [pow_one] using fourierRep_pow_norm_integrable (hFG j).1 (hFG j).2.1 1).mul_prod
    (Integrable.fintype_prod fun j => by
      simpa [pow_one] using fourierRep_pow_norm_integrable (hFG j).2.2.1 (hFG j).2.2.2 1)
  have hdomMain_nn : ∀ v, 0 ≤ domMain v := fun v =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hker_W_norm_le : ∀ v, ‖ker v * W_wt v‖ ≤ domMain v := fun v => by
    rw [norm_mul]
    calc ‖ker v‖ * ‖W_wt v‖
        ≤ (∏ j : Fin k, (1 + |v.1 j|) * (1 + |v.2 j|)) *
          (∏ j : Fin k, ‖fourierRep (F j) (v.1 j)‖ * ‖fourierRep (G j) (v.2 j)‖) := by
          gcongr
          · exact hker_norm_le v
          · simp [W_wt, norm_prod, norm_mul]
      _ = domMain v := by simp only [domMain, Finset.prod_mul_distrib]; ring
  have hker_W_cont : Continuous (fun v => ker v * W_wt v) :=
    (continuous_finsetProd _ fun j _ =>
      (((continuous_const.add (continuous_const.mul
          (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)))).mul
        (continuous_const.add (continuous_const.mul
          (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd))))).div
        ((continuous_const.add (continuous_const.mul
          (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_apply j).comp continuous_snd))))
        (fun v h => by have := congrArg Complex.re h; simp at this))).mul
      (continuous_finsetProd _ fun j _ =>
        ((fourierRep_continuous (hFG j).1 (hFG j).2.1).comp
          ((continuous_apply j).comp continuous_fst)).mul
        ((fourierRep_continuous (hFG j).2.2.1 (hFG j).2.2.2).comp
          ((continuous_apply j).comp continuous_snd)))
  have hker_W_int : Integrable (fun v => ker v * W_wt v) :=
    hdomMain_int.mono' hker_W_cont.aestronglyMeasurable (Filter.Eventually.of_forall hker_W_norm_le)
  let I_main : ℝ := ∫ v, domMain v
  have hI_main_nn : 0 ≤ I_main := integral_nonneg hdomMain_nn
  set p_exp : ℕ := 8 * k + 2
  let tailSum : (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun v =>
    ∑ j : Fin k, ((1 + |v.1 j|) ^ p_exp + (1 + |v.2 j|) ^ p_exp)
  let domTail : (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun v => tailSum v * domMain v
  have hdomTail_int : Integrable domTail := by
    rw [show domTail = fun v => ∑ j : Fin k,
        (((1 + |v.1 j|) ^ p_exp * domMain v) + ((1 + |v.2 j|) ^ p_exp * domMain v)) by
      ext v; simp only [domTail, tailSum, Finset.sum_mul, add_mul]]
    refine integrable_finsetSum _ fun j _ => Integrable.add ?_ ?_
    · have h1 := Integrable.fintype_prod fun i : Fin k =>
        fourierRep_pow_norm_integrable (hFG i).1 (hFG i).2.1 (if i = j then p_exp + 1 else 1)
      have h2 := Integrable.fintype_prod fun i : Fin k => by
        simpa [pow_one] using fourierRep_pow_norm_integrable (hFG i).2.2.1 (hFG i).2.2.2 1
      refine (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun v => ?_)
      have key := prod_pow_ite_mul (fun i => 1 + |v.1 i|) (fun i => ‖fourierRep (F i) (v.1 i)‖)
        j p_exp
      simp only [domMain] at key ⊢
      rw [key]; ring
    · have h1 := Integrable.fintype_prod fun i : Fin k => by
        simpa [pow_one] using fourierRep_pow_norm_integrable (hFG i).1 (hFG i).2.1 1
      have h2 := Integrable.fintype_prod fun i : Fin k =>
        fourierRep_pow_norm_integrable (hFG i).2.2.1 (hFG i).2.2.2 (if i = j then p_exp + 1 else 1)
      refine (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun v => ?_)
      have key := prod_pow_ite_mul (fun i => 1 + |v.2 i|) (fun i => ‖fourierRep (G i) (v.2 i)‖)
        j p_exp
      simp only [domMain] at key ⊢
      rw [key]; ring
  let I_tail : ℝ := ∫ v, domTail v
  have hc_eq : ∫ v : (Fin k → ℝ) × (Fin k → ℝ), ker v * W_wt v = (c : ℂ) := by
    let e : (Fin k → ℝ × ℝ) ≃ᵐ ((Fin k → ℝ) × (Fin k → ℝ)) :=
      MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
    have hrew : ∫ v : (Fin k → ℝ) × (Fin k → ℝ), ker v * W_wt v =
        ∫ u : Fin k → ℝ × ℝ,
          ∏ j : Fin k, ((1 + Complex.I * (u j).1) * (1 + Complex.I * (u j).2) /
              (2 + Complex.I * (u j).1 + Complex.I * (u j).2)) *
            fourierRep (F j) (u j).1 * fourierRep (G j) (u j).2 := by
      rw [← hmp.integral_comp']
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [ker, W_wt, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      change (1 + Complex.I * ((u j).1 : ℂ)) * (1 + Complex.I * ((u j).2 : ℂ)) /
          (2 + Complex.I * ((u j).1 : ℂ) + Complex.I * ((u j).2 : ℂ)) *
          (fourierRep (F j) (u j).1 * fourierRep (G j) (u j).2) = _
      rw [← mul_assoc]
    have hFub : (∫ u : Fin k → ℝ × ℝ,
          ∏ j : Fin k, ((1 + Complex.I * (u j).1) * (1 + Complex.I * (u j).2) /
              (2 + Complex.I * (u j).1 + Complex.I * (u j).2)) *
            fourierRep (F j) (u j).1 * fourierRep (G j) (u j).2) =
        ∏ j : Fin k, ∫ p : ℝ × ℝ, ((1 + Complex.I * p.1) * (1 + Complex.I * p.2) /
              (2 + Complex.I * p.1 + Complex.I * p.2)) *
            fourierRep (F j) p.1 * fourierRep (G j) p.2 :=
      MeasureTheory.integral_fintype_prod_volume_eq_prod (fun (j : Fin k) (p : ℝ × ℝ) =>
        ((1 + Complex.I * p.1) * (1 + Complex.I * p.2) /
          (2 + Complex.I * p.1 + Complex.I * p.2)) * fourierRep (F j) p.1 * fourierRep (G j) p.2)
    rw [hrew, hFub]
    simp only [c, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hint_j : Integrable (fun p : ℝ × ℝ =>
        ((1 + Complex.I * p.1) * (1 + Complex.I * p.2) /
          (2 + Complex.I * p.1 + Complex.I * p.2)) *
          fourierRep (F j) p.1 * fourierRep (G j) p.2) := by
      refine ((fourierRep_pow_norm_integrable (hFG j).1 (hFG j).2.1 1).mul_prod
        (fourierRep_pow_norm_integrable (hFG j).2.2.1 (hFG j).2.2.2 1)).mono' ?_
        (Filter.Eventually.of_forall fun p => ?_)
      · exact ((((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_fst))).mul
          (continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_snd)))).div
          ((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_fst))).add
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
          (fun p h => by have := congrArg Complex.re h; simp at this)).mul
          ((fourierRep_continuous (hFG j).1 (hFG j).2.1).comp continuous_fst) |>.mul
          ((fourierRep_continuous (hFG j).2.2.1 (hFG j).2.2.2).comp continuous_snd)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_div, norm_mul]
        have hd : (1 : ℝ) ≤ ‖(2 : ℂ) + Complex.I * p.1 + Complex.I * p.2‖ := by
          have := Complex.abs_re_le_norm ((2 : ℂ) + Complex.I * p.1 + Complex.I * p.2)
          simp at this; linarith
        have h1 : ‖(1 : ℂ) + Complex.I * p.1‖ ≤ 1 + |p.1| :=
          (norm_add_le _ _).trans (by simp [Complex.norm_real])
        have h2 : ‖(1 : ℂ) + Complex.I * p.2‖ ≤ 1 + |p.2| :=
          (norm_add_le _ _).trans (by simp [Complex.norm_real])
        simp only [pow_one]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((div_le_self (by positivity) hd).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)))
          (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
    rw [MeasureTheory.Measure.volume_eq_prod, integral_prod _ hint_j]
    exact fourierRep_bilin_integral (hFG j).1 (hFG j).2.1 (hFG j).2.2.1 (hFG j).2.2.2
  set ε_main : ℝ := ε / (2 * (I_main + 1))
  have hε_main : 0 < ε_main := by positivity
  have hcont_err : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (R : ℂ) (e₁ e₂ e₃ : Fin k → ℂ),
        ‖R - 1‖ ≤ δ → (∀ j, ‖e₁ j‖ ≤ δ) → (∀ j, ‖e₂ j‖ ≤ δ) → (∀ j, ‖e₃ j‖ ≤ δ) →
        ‖R * (∏ j : Fin k, (1 + e₃ j) / ((1 + e₁ j) * (1 + e₂ j))) - 1‖ ≤ ε_main := by
    let Φ : (ℂ × (Fin k → ℂ) × (Fin k → ℂ) × (Fin k → ℂ)) → ℂ := fun p =>
      p.1 * ∏ j : Fin k, (1 + p.2.2.2 j) / ((1 + p.2.1 j) * (1 + p.2.2.1 j)) - 1
    have hΦ_cont : ContinuousAt Φ (1, (0, 0, 0)) := by
      refine ContinuousAt.sub (continuousAt_fst.mul ?_) continuousAt_const
      refine tendsto_finsetProd _ fun j _ => ContinuousAt.div ?_ ?_ (by simp)
      · exact continuousAt_const.add ((continuous_apply j).continuousAt.comp
          (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)))
      · exact (continuousAt_const.add ((continuous_apply j).continuousAt.comp
          (continuousAt_fst.comp continuousAt_snd))).mul
          (continuousAt_const.add ((continuous_apply j).continuousAt.comp
          (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd))))
    rw [Metric.continuousAt_iff] at hΦ_cont
    obtain ⟨δ', hδ', hδ'_prop⟩ := hΦ_cont ε_main hε_main
    refine ⟨min (δ' / 2) (1 / 2), by positivity, min_le_right _ _, fun R e₁ e₂ e₃ hR h1 h2 h3 => ?_⟩
    have hd_lt : dist (R, (e₁, e₂, e₃)) (1, (0, 0, 0)) < δ' := by
      have hd_le : dist (R, (e₁, e₂, e₃)) (1, (0, 0, 0)) ≤ min (δ' / 2) (1 / 2) := by
        simp only [Prod.dist_eq, max_le_iff]
        exact ⟨by simpa [Complex.dist_eq] using hR,
          (dist_pi_le_iff (by positivity)).mpr fun j => by simpa [dist_zero_right] using h1 j,
          (dist_pi_le_iff (by positivity)).mpr fun j => by simpa [dist_zero_right] using h2 j,
          (dist_pi_le_iff (by positivity)).mpr fun j => by simpa [dist_zero_right] using h3 j⟩
      linarith [min_le_left (δ' / 2) (1 / 2)]
    simpa [Φ, dist_zero_right] using (hδ'_prop hd_lt).le
  obtain ⟨δ, hδ_pos, hδ_half, hδ_prop⟩ := hcont_err
  have hzeta1 := riemannZeta_pole_uniform (a := 1) one_pos (ε := δ / 4) (by positivity)
  have hzeta2 := riemannZeta_pole_uniform (a := 2) (by norm_num) (ε := δ / 4) (by positivity)
  have hfin1 := finite_euler_factor_uniform (a := 1) one_pos C' K' (ε := δ / 4) (by positivity)
  have hfin2 := finite_euler_factor_uniform (a := 2) (by norm_num) C' K' (ε := δ / 4) (by positivity)
  have hR_lim : Tendsto (fun x : ℝ => Real.exp (CR / (⌊Real.log (Real.log (Real.log x))⌋₊ : ℝ)) - 1)
      atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := CR).div_atTop
      (tendsto_natCast_atTop_atTop.comp tendsto_floor_log_log_log_atTop)
    simpa using (Real.continuous_exp.tendsto 0).comp h1 |>.sub_const 1
  have htail_lim : Tendsto (fun x : ℝ =>
      (Real.log x)⁻¹ * (Real.exp CR * (2 : ℝ) ^ (3 * k) + 1) * I_tail) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const
      ((Real.exp CR * (2 : ℝ) ^ (3 * k) + 1) * I_tail)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
                  Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
                  sieveParamW_log_le_eventually,
                  tendsto_floor_log_log_log_atTop.eventually_ge_atTop 1,
                  hR_lim.eventually (gt_mem_nhds hδ_pos),
                  hzeta1, hzeta2, hfin1, hfin2,
                  htail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))] with
    x hx hlogx hWlog hw1 hRsmall hz1 hz2 hf1 hf2 htailsmall
  intro N hN hNcop hNlog
  have hlog_pos : 0 < Real.log x := by linarith
  have hB_pos : 0 < sieveParamB x := sieveParamB_pos_of_one_lt hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hφN_pos : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN
  set M : ℕ := sieveParamW x * N
  have hM_ge1 : 1 ≤ M := Nat.mul_pos (sieveParamW_pos x) hN
  have hM_log : Real.log (M : ℝ) ≤ C' * (Real.log x) ^ K' := by
    have hW_pos : (0 : ℝ) < (sieveParamW x : ℝ) := Nat.cast_pos.mpr (sieveParamW_pos x)
    rw [show (M : ℝ) = (sieveParamW x : ℝ) * (N : ℝ) from Nat.cast_mul (sieveParamW x) N,
        Real.log_mul hW_pos.ne' hN_pos.ne']
    have h1 : Real.log (sieveParamW x : ℝ) ≤ 2 * (Real.log x) ^ K' := by
      calc Real.log (sieveParamW x : ℝ) ≤ 2 * Real.log x := hWlog
        _ = 2 * (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ 2 * (Real.log x) ^ K' := by
            gcongr; exact le_max_right K 1
    have h2 : Real.log (N : ℝ) ≤ max C 0 * (Real.log x) ^ K' :=
      (hNlog.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Real.rpow_nonneg hlog_pos.le _))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogx (le_max_left K 1))
          (le_max_right C 0))
    dsimp [C']; linarith
  have htot_M : (M.totient : ℝ) / (M : ℝ) * Real.log x =
      sieveParamB x * ((N.totient : ℝ) / (N : ℝ)) := by
    unfold sieveParamB
    have hW_ne : (sieveParamW x : ℝ) ≠ 0 := by exact_mod_cast (sieveParamW_pos x).ne'
    have hM1 : (M.totient : ℝ) = ((sieveParamW x).totient : ℝ) * (N.totient : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.totient_mul hNcop.symm]
    have hM2 : (M : ℝ) = (sieveParamW x : ℝ) * (N : ℝ) := Nat.cast_mul (sieveParamW x) N
    rw [hM1, hM2]
    field_simp [hW_ne, hN_pos.ne']
  set scale : ℝ := (sieveParamB x) ^ (-(k : ℤ)) * ((N : ℝ) / (N.totient : ℝ)) ^ k
  have hscale_pos : 0 < scale := by positivity
  have hscale_inv : scale⁻¹ = ((M.totient : ℝ) / (M : ℝ) * Real.log x) ^ k := by
    rw [htot_M]; dsimp [scale]
    rw [mul_inv, zpow_neg, zpow_natCast, inv_inv, ← inv_pow, inv_div, mul_pow]
  have hscale_inv_le : scale⁻¹ ≤ (Real.log x) ^ k := by
    rw [hscale_inv]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
    have hφle : (M.totient : ℝ) / (M : ℝ) ≤ 1 :=
      (div_le_one hM_pos).mpr (by exact_mod_cast Nat.totient_le M)
    nlinarith
  have hwp : ∀ p : ℕ, p.Prime → ¬ p ∣ M → ⌊Real.log (Real.log (Real.log x))⌋₊ < p := by
    intro p hp hpM; by_contra hle; push Not at hle
    exact hpM (((prime_dvd_sieveParamW_iff x hp).mpr hle).trans (dvd_mul_right _ _))
  let sFun : (Fin k → ℝ) → Fin k → ℂ := fun ξ j => (1 + Complex.I * ξ j) / (Real.log x : ℂ)
  have hsFun_re : ∀ (ξ : Fin k → ℝ) (j : Fin k), 0 < (sFun ξ j).re := fun ξ j => by
    have h : (sFun ξ j).re = 1 / Real.log x := by
      simp only [sFun, Complex.div_ofReal_re]
      simp
    rw [h]; positivity
  have hK_crude : ∀ v : (Fin k → ℝ) × (Fin k → ℝ),
      ‖eulerGlobal useTotient M (sFun v.1) (sFun v.2)‖ ≤
        Real.exp CR * (2 * Real.log x) ^ (3 * k) := fun v => by
    obtain ⟨R, hR_eq, hR_bd⟩ := @hfac M ⌊Real.log (Real.log (Real.log x))⌋₊ (sFun v.1) (sFun v.2)
      (Nat.one_le_iff_ne_zero.mp hM_ge1) hw1 hwp (hsFun_re v.1) (hsFun_re v.2)
    rw [hR_eq, norm_mul, norm_prod]
    have hR_le : ‖R‖ ≤ Real.exp CR := by
      have h1 : ‖R‖ ≤ 1 + ‖R - 1‖ := by
        calc ‖R‖ = ‖(R - 1) + 1‖ := by ring_nf
          _ ≤ ‖R - 1‖ + 1 := by simpa using norm_add_le (R - 1) 1
          _ = 1 + ‖R - 1‖ := by ring
      linarith [Real.exp_le_exp.mpr (div_le_self hCR.le (Nat.one_le_cast.mpr hw1))]
    calc ‖R‖ * ∏ j : Fin k, ‖modZeta M (1 + sFun v.1 j + sFun v.2 j) /
            (modZeta M (1 + sFun v.1 j) * modZeta M (1 + sFun v.2 j))‖
        ≤ Real.exp CR * ∏ _j : Fin k, (2 * Real.log x) ^ 3 :=
          mul_le_mul hR_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
            rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
            have hA := (modZeta_log_bound (M := M) hlogx (z := 1 + sFun v.1 j + sFun v.2 j)
              (by simp [sFun]; linarith [show 0 < 1 / Real.log x by positivity])).1
            have hB := (modZeta_log_bound (M := M) hlogx (z := 1 + sFun v.1 j) (by simp [sFun])).2
            have hC := (modZeta_log_bound (M := M) hlogx (z := 1 + sFun v.2 j) (by simp [sFun])).2
            calc _ ≤ (2 * Real.log x) * ((2 * Real.log x) * (2 * Real.log x)) :=
                  mul_le_mul hA (mul_le_mul hB hC (norm_nonneg _) (by positivity))
                    (by positivity) (by positivity)
              _ = (2 * Real.log x) ^ 3 := by ring)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp CR * (2 * Real.log x) ^ (3 * k) := by
          rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
  have hK_cont : Continuous (fun v : (Fin k → ℝ) × (Fin k → ℝ) =>
      eulerGlobal useTotient M (sFun v.1) (sFun v.2)) :=
    continuous_tsum (u := fun q => ‖eulerTerm useTotient M (fun _ => (1 / Real.log x : ℂ))
        (fun _ => (1 / Real.log x : ℂ)) q‖)
      (fun q => by
        unfold eulerTerm
        split_ifs with hcond
        · refine continuous_finsetProd _ fun j _ => continuous_const.div ?_ ?_
          · exact (continuous_const.mul
              (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hcond.1 j).1))))).mul
              (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hcond.1 j).2))))
          · intro v
            exact mul_ne_zero (mul_ne_zero
              (by exact_mod_cast (sieveDenom_pos useTotient
                (Nat.lcm_pos (hcond.1 j).1 (hcond.1 j).2)).ne')
              (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hcond.1 j).1)))))
              (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hcond.1 j).2))))
        · exact continuous_const)
      (summable_norm_eulerTerm useTotient M (fun _ => by simp [hlog_pos]) (fun _ => by simp [hlog_pos]))
      (fun q v => by
        unfold eulerTerm
        split_ifs with hcond
        · simp only [norm_prod, norm_div, norm_mul]
          refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
          rw [norm_nat_cpow_eq (q.1 j) (hcond.1 j).1, norm_nat_cpow_eq (q.2 j) (hcond.1 j).2,
              norm_nat_cpow_eq (q.1 j) (hcond.1 j).1, norm_nat_cpow_eq (q.2 j) (hcond.1 j).2]
          simp [sFun]
        · simp)
  have hW_le_dom : ∀ v, ‖W_wt v‖ ≤ domMain v := fun v => by
    simp only [W_wt, domMain, norm_prod, norm_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    exact mul_le_mul
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg (v.1 j))))
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg (v.2 j))))
      (norm_nonneg _) (by positivity)
  have hK_int : Integrable (fun v => eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) * W_wt v) :=
    (hdomMain_int.const_mul (Real.exp CR * (2 * Real.log x) ^ (3 * k) * scale⁻¹)).mono'
      ((hK_cont.div_const _).mul (continuous_finsetProd _ fun j _ =>
        ((fourierRep_continuous (hFG j).1 (hFG j).2.1).comp
          ((continuous_apply j).comp continuous_fst)).mul
        ((fourierRep_continuous (hFG j).2.2.1 (hFG j).2.2.2).comp
          ((continuous_apply j).comp continuous_snd)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le, div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hK_crude v) (by positivity)) (hW_le_dom v)
          (norm_nonneg _) (by positivity))
  have hdiff_eq : ((lemma41Sum useTotient F G N x - c * scale) / scale : ℝ) =
      (∫ v : (Fin k → ℝ) × (Fin k → ℝ),
        (eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) - ker v) * W_wt v).re := by
    have hsub_int : ∫ v, (eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) - ker v) * W_wt v =
        (lemma41Sum useTotient F G N x : ℂ) / (scale : ℂ) - (c : ℂ) := by
      simp_rw [sub_mul]
      rw [integral_sub hK_int hker_W_int, hc_eq]
      congr 1
      rw [show (fun v => eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) * W_wt v) =
          fun v => (scale : ℂ)⁻¹ * (eulerGlobal useTotient M (sFun v.1) (sFun v.2) * W_wt v) by
            ext v; ring,
          integral_const_mul, ← lemma41Sum_eq_integral useTotient F G hFG N hx]; ring
    rw [hsub_int, show (lemma41Sum useTotient F G N x : ℂ) / (scale : ℂ) - (c : ℂ) =
        (((lemma41Sum useTotient F G N x - c * scale) / scale : ℝ) : ℂ) by
          push_cast; field_simp [hscale_pos.ne'], Complex.ofReal_re]
  suffices hdiv_bd : |(lemma41Sum useTotient F G N x - c * scale) / scale| ≤ ε by
    rw [abs_div, abs_of_pos hscale_pos, div_le_iff₀ hscale_pos] at hdiv_bd
    simpa [scale, mul_assoc] using hdiv_bd
  rw [hdiff_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  let Q : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
    {v | ∀ j : Fin k, |v.1 j| ≤ Real.sqrt (Real.log x) ∧ |v.2 j| ≤ Real.sqrt (Real.log x)}
  have hpt_Q : ∀ v ∈ Q,
      ‖(eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) - ker v) * W_wt v‖ ≤
        ε_main * domMain v := by
    intro v hv
    obtain ⟨R, hR_eq, hR_bd⟩ := @hfac M ⌊Real.log (Real.log (Real.log x))⌋₊ (sFun v.1) (sFun v.2)
      (Nat.one_le_iff_ne_zero.mp hM_ge1) hw1 hwp (hsFun_re v.1) (hsFun_re v.2)
    have hmod_asymp : ∀ {a : ℝ}, 0 < a → ∀ {ξ : ℝ}, |ξ| ≤ 2 * Real.sqrt (Real.log x) →
        (∀ y, |y| ≤ 2 * Real.sqrt (Real.log x) →
          ‖((a + Complex.I * y) / (Real.log x : ℂ)) *
            riemannZeta (1 + (a + Complex.I * y) / (Real.log x : ℂ)) - 1‖ ≤ δ / 4) →
        (∀ y, |y| ≤ 2 * Real.sqrt (Real.log x) →
          ‖(∏ p ∈ M.primeFactors,
              (1 - (p : ℂ) ^ (-(1 + (a + Complex.I * y) / (Real.log x : ℂ))))) -
            ((M.totient : ℝ) / (M : ℝ) : ℂ)‖ ≤ (δ / 4) * ((M.totient : ℝ) / (M : ℝ))) →
        ∃ e : ℂ, ‖e‖ ≤ δ ∧
          modZeta M (1 + (a + Complex.I * ξ) / (Real.log x : ℂ)) =
            (1 + e) * (((M.totient : ℝ) / (M : ℝ) * Real.log x : ℝ) : ℂ) /
              ((a : ℂ) + Complex.I * ξ) := by
      intro a ha ξ hξ hz hf
      set u : ℂ := ((a : ℂ) + Complex.I * ξ) / (Real.log x : ℂ)
      set α : ℂ := u * riemannZeta (1 + u) - 1
      have htot_pos : 0 < (M.totient : ℝ) / (M : ℝ) :=
        div_pos (by exact_mod_cast Nat.totient_pos.mpr hM_ge1) (by exact_mod_cast hM_ge1)
      set β : ℂ := (∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-(1 + u)))) /
          (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) - 1
      have hα : ‖α‖ ≤ δ / 4 := hz ξ hξ
      have hβ : ‖β‖ ≤ δ / 4 := by
        have ht_ne : (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
        rw [show β = ((∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-(1 + u)))) -
              (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ)) /
              (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) by dsimp [β]; field_simp [ht_ne],
            norm_div, Complex.norm_real, Real.norm_of_nonneg htot_pos.le,
            div_le_iff₀ htot_pos]
        simpa [Complex.ofReal_div] using hf ξ hξ
      refine ⟨α + β + α * β, ?_, ?_⟩
      · calc ‖α + β + α * β‖ ≤ ‖α + β‖ + ‖α * β‖ := norm_add_le _ _
          _ ≤ (‖α‖ + ‖β‖) + ‖α‖ * ‖β‖ := by rw [norm_mul]; exact add_le_add_left (norm_add_le _ _) _
          _ ≤ δ := by
              have hab : ‖α‖ * ‖β‖ ≤ (δ / 4) * (δ / 4) :=
                mul_le_mul hα hβ (norm_nonneg _) (by positivity)
              nlinarith
      · have ha_ne : (a : ℂ) + Complex.I * ξ ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have hl_ne : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast hlog_pos.ne'
        have hu_ne : u ≠ 0 := div_ne_zero ha_ne hl_ne
        have ht_ne : (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
        unfold modZeta
        rw [show riemannZeta (1 + u) = (1 + α) / u by dsimp [α]; field_simp [hu_ne]; ring,
            show ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-(1 + u))) =
              (1 + β) * (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) by
              dsimp [β]; field_simp [ht_ne]; ring]
        dsimp [u]; push_cast; field_simp [ha_ne, hl_ne]; ring
    choose e₁ he₁ he₁_eq using fun j : Fin k =>
      hmod_asymp one_pos (by linarith [(hv j).1, Real.sqrt_nonneg (Real.log x)]) hz1 (hf1 M hM_ge1 hM_log)
    choose e₂ he₂ he₂_eq using fun j : Fin k =>
      hmod_asymp one_pos (by linarith [(hv j).2, Real.sqrt_nonneg (Real.log x)]) hz1 (hf1 M hM_ge1 hM_log)
    choose e₃ he₃ he₃_eq using fun j : Fin k =>
      hmod_asymp (a := 2) (by norm_num)
        ((abs_add_le (v.1 j) (v.2 j)).trans (by linarith [(hv j).1, (hv j).2]))
        hz2 (hf2 M hM_ge1 hM_log)
    have hK_eq : eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) =
        ker v * (R * ∏ j : Fin k, (1 + e₃ j) / ((1 + e₁ j) * (1 + e₂ j))) := by
      have htot_c_ne : (((M.totient : ℝ) / (M : ℝ) * Real.log x : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by rw [htot_M]; positivity : (M.totient : ℝ) / (M : ℝ) * Real.log x ≠ 0)
      rw [hR_eq, div_eq_mul_inv,
          show (scale : ℂ)⁻¹ = (((M.totient : ℝ) / (M : ℝ) * Real.log x : ℝ) : ℂ) ^ k by
            rw [← Complex.ofReal_inv, hscale_inv, Complex.ofReal_pow]]
      rw [show R * (∏ j : Fin k, modZeta M (1 + sFun v.1 j + sFun v.2 j) /
            (modZeta M (1 + sFun v.1 j) * modZeta M (1 + sFun v.2 j))) *
            (((M.totient : ℝ) / (M : ℝ) * Real.log x : ℝ) : ℂ) ^ k =
          R * ∏ j : Fin k, ((((M.totient : ℝ) / (M : ℝ) * Real.log x : ℝ) : ℂ) *
            modZeta M (1 + sFun v.1 j + sFun v.2 j) /
            (modZeta M (1 + sFun v.1 j) * modZeta M (1 + sFun v.2 j))) by
        rw [mul_assoc, show (((M.totient : ℝ) / (M : ℝ) * Real.log x : ℝ) : ℂ) ^ k =
            ∏ _j : Fin k, (((M.totient : ℝ) / (M : ℝ) * Real.log x : ℝ) : ℂ) by simp,
          ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun j _ => by ring]
      rw [show ker v * (R * ∏ j : Fin k, (1 + e₃ j) / ((1 + e₁ j) * (1 + e₂ j))) =
          R * (ker v * ∏ j : Fin k, (1 + e₃ j) / ((1 + e₁ j) * (1 + e₂ j))) by ring]
      congr 1
      simp only [ker, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hs3 : (1 : ℂ) + sFun v.1 j + sFun v.2 j =
          1 + ((2 : ℝ) + Complex.I * (v.1 j + v.2 j : ℝ)) / (Real.log x : ℂ) := by
        simp only [sFun]; push_cast; ring
      have hs1 : (1 : ℂ) + sFun v.1 j =
          1 + (((1 : ℝ) : ℂ) + Complex.I * (v.1 j : ℂ)) / (Real.log x : ℂ) := by
        simp only [sFun, Complex.ofReal_one]
      have hs2 : (1 : ℂ) + sFun v.2 j =
          1 + (((1 : ℝ) : ℂ) + Complex.I * (v.2 j : ℂ)) / (Real.log x : ℂ) := by
        simp only [sFun, Complex.ofReal_one]
      rw [hs3, hs1, hs2, he₃_eq j, he₁_eq j, he₂_eq j]
      have hd1 : (1 : ℂ) + Complex.I * v.1 j ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this
      have hd2 : (1 : ℂ) + Complex.I * v.2 j ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this
      have hd3 : (2 : ℂ) + Complex.I * v.1 j + Complex.I * v.2 j ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this
      have h1e₁ : (1 : ℂ) + e₁ j ≠ 0 := fun h => by
        have := norm_sub_norm_le (1 : ℂ) (-e₁ j)
        rw [sub_neg_eq_add, h, norm_zero, norm_one, norm_neg] at this; linarith [he₁ j]
      have h1e₂ : (1 : ℂ) + e₂ j ≠ 0 := fun h => by
        have := norm_sub_norm_le (1 : ℂ) (-e₂ j)
        rw [sub_neg_eq_add, h, norm_zero, norm_one, norm_neg] at this; linarith [he₂ j]
      push_cast
      rw [show (2 : ℂ) + Complex.I * ((v.1 j : ℂ) + (v.2 j : ℂ)) =
          (2 : ℂ) + Complex.I * (v.1 j : ℂ) + Complex.I * (v.2 j : ℂ) by ring]
      field_simp [htot_c_ne, hd1, hd2, hd3, h1e₁, h1e₂]
      have hne : (M.totient : ℂ) * (M : ℂ) * (Real.log x : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero
          (by exact_mod_cast (Nat.totient_pos.mpr hM_ge1).ne')
          (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hM_ge1)))
          (by exact_mod_cast hlog_pos.ne')
      exact mul_div_cancel_left₀ _ hne
    have hη := hδ_prop R e₁ e₂ e₃ (hR_bd.trans hRsmall.le) he₁ he₂ he₃
    rw [hK_eq, show (ker v * (R * ∏ j : Fin k, (1 + e₃ j) / ((1 + e₁ j) * (1 + e₂ j))) - ker v) * W_wt v =
        (R * (∏ j : Fin k, (1 + e₃ j) / ((1 + e₁ j) * (1 + e₂ j))) - 1) * (ker v * W_wt v) by ring,
        norm_mul]
    exact mul_le_mul hη (hker_W_norm_le v) (norm_nonneg _) hε_main.le
  have hpt_Qc : ∀ v ∈ Qᶜ,
      ‖(eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) - ker v) * W_wt v‖ ≤
        (Real.log x)⁻¹ * (Real.exp CR * (2 : ℝ) ^ (3 * k) + 1) * domTail v := by
    intro v hv
    have hlog_ge : (Real.log x) ^ (4 * k) ≤ (Real.log x)⁻¹ * tailSum v := by
      simp only [Set.mem_compl_iff, Q, Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at hv
      obtain ⟨j, hj⟩ := hv
      have hsq_eq : (Real.sqrt (Real.log x)) ^ p_exp = (Real.log x) ^ (4 * k + 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.log x) ^ (1 / 2 : ℝ)) p_exp,
            ← Real.rpow_mul hlog_pos.le,
            show (1 / 2 : ℝ) * (p_exp : ℝ) = ((4 * k + 1 : ℕ) : ℝ) by
              dsimp [p_exp]; push_cast; ring, Real.rpow_natCast]
      have hpow : (Real.log x) ^ (4 * k + 1) ≤ (1 + |v.1 j|) ^ p_exp + (1 + |v.2 j|) ^ p_exp := by
        rw [← hsq_eq]
        rcases hj with hj1 | hj2
        · linarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt (Real.log x) ≤ 1 + |v.1 j|) p_exp,
            pow_nonneg (by linarith [abs_nonneg (v.2 j)] : 0 ≤ 1 + |v.2 j|) p_exp]
        · linarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt (Real.log x) ≤ 1 + |v.2 j|) p_exp,
            pow_nonneg (by linarith [abs_nonneg (v.1 j)] : 0 ≤ 1 + |v.1 j|) p_exp]
      have hle_sum := Finset.single_le_sum (f := fun i : Fin k => (1 + |v.1 i|) ^ p_exp + (1 + |v.2 i|) ^ p_exp)
        (fun i _ => by positivity) (Finset.mem_univ j)
      calc (Real.log x) ^ (4 * k) = (Real.log x)⁻¹ * (Real.log x) ^ (4 * k + 1) := by
            rw [pow_succ]; field_simp [hlog_pos.ne']
        _ ≤ (Real.log x)⁻¹ * tailSum v :=
            mul_le_mul_of_nonneg_left (hpow.trans hle_sum) (by positivity)
    have h1_le : 1 ≤ (Real.log x)⁻¹ * tailSum v := (one_le_pow₀ hlogx).trans hlog_ge
    have hK_bd : ‖eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ)‖ ≤
        Real.exp CR * (2 : ℝ) ^ (3 * k) * (Real.log x) ^ (4 * k) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le, div_eq_mul_inv]
      exact (mul_le_mul (hK_crude v) hscale_inv_le (by positivity) (by positivity)).trans_eq
        (by rw [mul_pow, show 4 * k = 3 * k + k by ring, pow_add]; ring)
    calc ‖(eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) - ker v) * W_wt v‖
        ≤ ‖eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ)‖ * ‖W_wt v‖ +
            ‖ker v * W_wt v‖ := by
          rw [sub_mul]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ Real.exp CR * (2 : ℝ) ^ (3 * k) * (Real.log x) ^ (4 * k) * domMain v + domMain v :=
          add_le_add (mul_le_mul hK_bd (hW_le_dom v) (norm_nonneg _) (by positivity))
            (hker_W_norm_le v)
      _ ≤ Real.exp CR * (2 : ℝ) ^ (3 * k) * ((Real.log x)⁻¹ * tailSum v) * domMain v +
            ((Real.log x)⁻¹ * tailSum v) * domMain v := by
          gcongr; exact (one_mul (domMain v)).symm.trans_le
            (mul_le_mul_of_nonneg_right h1_le (hdomMain_nn v))
      _ = (Real.log x)⁻¹ * (Real.exp CR * (2 : ℝ) ^ (3 * k) + 1) * domTail v := by
          simp only [domTail]; ring
  let errDom : (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun v =>
    ε_main * domMain v + (Real.log x)⁻¹ * (Real.exp CR * (2 : ℝ) ^ (3 * k) + 1) * domTail v
  have herrDom_int : Integrable errDom :=
    (hdomMain_int.const_mul ε_main).add
      (hdomTail_int.const_mul ((Real.log x)⁻¹ * (Real.exp CR * (2 : ℝ) ^ (3 * k) + 1)))
  calc ‖∫ v : (Fin k → ℝ) × (Fin k → ℝ),
          (eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) - ker v) * W_wt v‖
      ≤ ∫ v, ‖(eulerGlobal useTotient M (sFun v.1) (sFun v.2) / (scale : ℂ) - ker v) * W_wt v‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v, errDom v := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          herrDom_int (Filter.Eventually.of_forall fun v => ?_)
        have htail_nn : 0 ≤ domTail v :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (hdomMain_nn v)
        have hmain_nn : 0 ≤ ε_main * domMain v := mul_nonneg hε_main.le (hdomMain_nn v)
        have hcoef : 0 ≤ (Real.log x)⁻¹ * (Real.exp CR * (2 : ℝ) ^ (3 * k) + 1) := by positivity
        by_cases hv : v ∈ Q
        · exact (hpt_Q v hv).trans (le_add_of_nonneg_right (mul_nonneg hcoef htail_nn))
        · exact (hpt_Qc v hv).trans (le_add_of_nonneg_left hmain_nn)
    _ = ε_main * I_main + (Real.log x)⁻¹ * (Real.exp CR * (2 : ℝ) ^ (3 * k) + 1) * I_tail := by
        dsimp [errDom, I_main, I_tail]
        rw [integral_add (hdomMain_int.const_mul _) (hdomTail_int.const_mul _),
            integral_const_mul, integral_const_mul]
    _ ≤ ε / 2 + ε / 2 := add_le_add (by
        dsimp [ε_main]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith) htailsmall.le
    _ = ε := add_halves ε

/-- **Polymath8b Lemma 4.1 (eq. (36))** as a `Filter.Tendsto` statement. -/
theorem lemma_4_1 (useTotient : Bool) {k : ℕ}
    (F G : Fin k → ℝ → ℝ)
    (hFG : ∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧
                ContDiff ℝ ∞ (G j) ∧ HasCompactSupport (G j))
    (N : ℝ → ℕ)
    (hN : ∀ᶠ x in Filter.atTop, 1 ≤ N x ∧ (N x).Coprime (sieveParamW x))
    (hNlog : ∃ C K : ℝ, ∀ᶠ x in Filter.atTop, Real.log (N x : ℝ) ≤ C * (Real.log x) ^ K) :
    Tendsto (fun x =>
      lemma41Sum useTotient F G (N x) x /
        ((sieveParamB x) ^ (-(k : ℤ)) * ((N x : ℝ) / ((N x).totient : ℝ)) ^ k))
      Filter.atTop
      (𝓝 (∏ j : Fin k, ∫ t in Set.Ioi (0 : ℝ), deriv (F j) t * deriv (G j) t)) := by
  obtain ⟨C, K, hCK⟩ := hNlog
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hunif := lemma_4_1_uniform useTotient F G hFG C K (ε / 2) (by linarith)
  have hev : ∀ᶠ x in Filter.atTop,
      dist (lemma41Sum useTotient F G (N x) x /
        ((sieveParamB x) ^ (-(k : ℤ)) * ((N x : ℝ) / ((N x).totient : ℝ)) ^ k))
        (∏ j : Fin k, ∫ t in Set.Ioi (0 : ℝ), deriv (F j) t * deriv (G j) t) < ε := by
    filter_upwards [hunif, hN, hCK, eventually_gt_atTop (1 : ℝ)] with x hx ⟨hN1, hNcop⟩ hlog hx1
    set scale : ℝ := (sieveParamB x) ^ (-(k : ℤ)) * ((N x : ℝ) / ((N x).totient : ℝ)) ^ k
    have hscale_pos : 0 < scale := by
      have hB : 0 < sieveParamB x := sieveParamB_pos_of_one_lt hx1
      have hNpos : (0 : ℝ) < (N x : ℝ) := by exact_mod_cast hN1
      have hφpos : (0 : ℝ) < ((N x).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN1
      positivity
    have hbd := hx (N x) hN1 hNcop hlog
    rw [Real.dist_eq, show lemma41Sum useTotient F G (N x) x / scale -
          ∏ j : Fin k, ∫ t in Set.Ioi (0 : ℝ), deriv (F j) t * deriv (G j) t =
        (lemma41Sum useTotient F G (N x) x -
          (∏ j : Fin k, ∫ t in Set.Ioi (0 : ℝ), deriv (F j) t * deriv (G j) t) * scale) / scale from (by
      field_simp [hscale_pos.ne']), abs_div, abs_of_pos hscale_pos, div_lt_iff₀ hscale_pos]
    have hbd' : |lemma41Sum useTotient F G (N x) x -
        (∏ j : Fin k, ∫ t in Set.Ioi (0 : ℝ), deriv (F j) t * deriv (G j) t) * scale| ≤
        (ε / 2) * scale := by simpa [scale, mul_assoc] using hbd
    nlinarith
  exact Filter.eventually_atTop.mp hev

/-- Specialization of **Polymath8b Lemma 4.1** to `N = 1`. -/
theorem lemma_4_1_N_one (useTotient : Bool) {k : ℕ}
    (F G : Fin k → ℝ → ℝ)
    (hFG : ∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧
                ContDiff ℝ ∞ (G j) ∧ HasCompactSupport (G j)) :
    Tendsto (fun x => lemma41Sum useTotient F G 1 x / (sieveParamB x) ^ (-(k : ℤ)))
      Filter.atTop
      (𝓝 (∏ j : Fin k, ∫ t in Set.Ioi (0 : ℝ), deriv (F j) t * deriv (G j) t)) := by
  simpa using lemma_4_1 useTotient F G hFG (fun _ => 1)
    (Filter.Eventually.of_forall fun _ => ⟨le_rfl, Nat.coprime_one_left _⟩)
    ⟨0, 0, Filter.Eventually.of_forall fun _ => by simp⟩

end GEHPrimeGaps.Sieve

/-- **Polymath8b Lemma 4.1** in the form used by the rest of the project: the sieve sum with
`φ([d, d'])`, `k = 2`, `N = 1`. -/
theorem GEHPrimeGaps.sieveSumAsymptotic : GEHPrimeGaps.SieveSumAsymptotic :=
  fun F G hFG => GEHPrimeGaps.Sieve.lemma_4_1_N_one true F G hFG
