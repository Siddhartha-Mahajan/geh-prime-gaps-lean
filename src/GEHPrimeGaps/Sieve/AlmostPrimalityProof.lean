/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Lemma41
public import GEHPrimeGaps.Sieve.LevelSieve
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Almost primality (Polymath8b Proposition 4.2, eq. (49))

Proves `GEHPrimeGaps.AlmostPrimality`. The route is that of the paper, with three shortcuts.

* Each factor `|λ_F λ_G|` is bounded by `4 ^ ω(m) ∫ ∏_{p ∣ m} min((1 + |ξ|) log_x p, 1) φ(ξ) dξ`
  by putting the trivial bound on `λ_G`. So no AM-GM or Hölder step is needed.
* The part `d` of `n + h₀` made of its smallest primes already contains the prime `≤ x ^ ε`, so
  eq. (49) follows from the same Euler product as eq. (47), and eq. (48) is not needed.
* Only the Chebyshev-type bound `∑_{p ≤ N} log p / p ≤ 5 log N` is used in place of Mertens.
-/

@[expose] public section

open Filter Finset Topology MeasureTheory
open scoped ContDiff

namespace GEHPrimeGaps

open Sieve

namespace AlmostPrimalityProof

/-! ### 1. The weight `∏_{p ∣ m} min(σ log_x p, 1)` -/

/-- `∏_{p ∣ m} min(σ log_x p, 1)`. -/
noncomputable def gW (σ x : ℝ) (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, min (σ * logBase x p) 1

lemma min_logBase_nonneg {σ x : ℝ} (hσ : 0 ≤ σ) (hx : 1 < x) {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ min (σ * logBase x p) 1 :=
  le_min (mul_nonneg hσ (logBase_nonneg hx hp)) zero_le_one

lemma gW_nonneg {σ x : ℝ} (hσ : 0 ≤ σ) (hx : 1 < x) (m : ℕ) : 0 ≤ gW σ x m :=
  prod_nonneg fun _ hp => min_logBase_nonneg hσ hx (Nat.prime_of_mem_primeFactors hp).one_le

lemma gW_le_one {σ x : ℝ} (hσ : 0 ≤ σ) (hx : 1 < x) (m : ℕ) : gW σ x m ≤ 1 :=
  prod_le_one₀ (fun _ hp => min_logBase_nonneg hσ hx (Nat.prime_of_mem_primeFactors hp).one_le)
    fun _ _ => min_le_right _ _

lemma gW_le_of_dvd {σ x : ℝ} (hσ : 0 ≤ σ) (hx : 1 < x) {d m : ℕ} (h : d ∣ m) (hm : m ≠ 0) :
    gW σ x m ≤ gW σ x d := by
  unfold gW
  rw [← prod_sdiff (Nat.primeFactors_mono h hm)]
  refine mul_le_of_le_one_left (gW_nonneg hσ hx d) ?_
  exact prod_le_one₀
    (fun p hp => min_logBase_nonneg hσ hx
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).one_le)
    fun _ _ => min_le_right _ _

lemma continuous_gW_comp (x : ℝ) (m : ℕ) : Continuous (fun ξ : ℝ => gW (1 + |ξ|) x m) := by
  unfold gW
  exact continuous_finsetProd _ fun p _ =>
    ((continuous_const.add continuous_abs).mul continuous_const).min continuous_const

/-! ### 2. Bounding the sieve weights by an integral -/

lemma smoothWeight_eq_powerset (F : ℝ → ℝ) (x : ℝ) {m : ℕ} (hm : m ≠ 0) :
    smoothWeight F x m =
      ∑ T ∈ m.primeFactors.powerset, (-1 : ℝ) ^ T.card * F (∑ p ∈ T, logBase x p) := by
  rw [← smoothWeight_prod_primes F x (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  unfold smoothWeight
  symm
  refine sum_subset (Nat.divisors_subset_of_dvd hm (Nat.prod_primeFactors_dvd m))
    fun d hd hd' => ?_
  have hsq : ¬ Squarefree d := by
    intro hsq
    apply hd'
    rw [Nat.mem_divisors]
    refine ⟨?_, prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact prod_dvd_prod_of_subset _ _ _
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hm)
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  simp

lemma norm_one_sub_cexp_le {t ξ : ℝ} (ht : 0 ≤ t) :
    ‖1 - Complex.exp (-(t : ℂ) * (1 + Complex.I * ξ))‖ ≤ 2 * min ((1 + |ξ|) * t) 1 := by
  set u : ℂ := Complex.exp (Complex.I * ((-(t * ξ) : ℝ) : ℂ)) with hu
  have h1 : Complex.exp (-(t : ℂ) * (1 + Complex.I * ξ)) = (Real.exp (-t) : ℂ) * u := by
    rw [hu, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hu1 : ‖u‖ = 1 := by
    rw [hu, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hu2 : ‖u - 1‖ ≤ t * |ξ| := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t * ξ))).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg ht]
  have hne : ‖(Real.exp (-t) : ℂ)‖ = Real.exp (-t) := by
    rw [Complex.norm_real, Real.norm_of_nonneg he0]
  rw [h1]
  have hb2 : ‖1 - (Real.exp (-t) : ℂ) * u‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, hne, hu1]
    linarith
  have hbt : ‖1 - (Real.exp (-t) : ℂ) * u‖ ≤ (1 + |ξ|) * t := by
    have hsplit : 1 - (Real.exp (-t) : ℂ) * u =
        ((1 - Real.exp (-t) : ℝ) : ℂ) - (Real.exp (-t) : ℂ) * (u - 1) := by
      push_cast
      ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hne, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h3 : 1 - Real.exp (-t) ≤ t := by
      have := Real.add_one_le_exp (-t)
      linarith
    have h4 : Real.exp (-t) * ‖u - 1‖ ≤ 1 * (t * |ξ|) :=
      mul_le_mul he hu2 (norm_nonneg _) zero_le_one
    linarith
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_one]
  refine le_min (hbt.trans ?_) hb2
  have : 0 ≤ (1 + |ξ|) * t := mul_nonneg (by positivity) ht
  linarith

lemma integrable_cexp_mul_fourierRep {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ξ : ℝ => Complex.exp (-(t : ℂ) * (1 + Complex.I * ξ)) * fourierRep F ξ) := by
  refine (fourierRep_integrable hF hcs).norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ (fourierRep_continuous hF hcs))
    fun_prop
  · rw [norm_mul, Complex.norm_exp]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    simp [ht]

lemma smoothWeight_eq_integral {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F)
    {x : ℝ} (hx : 1 < x) {m : ℕ} (hm : m ≠ 0) :
    (smoothWeight F x m : ℂ) = ∫ ξ : ℝ, (∏ p ∈ m.primeFactors,
      (1 - Complex.exp (-(logBase x p : ℂ) * (1 + Complex.I * ξ)))) * fourierRep F ξ := by
  have hpos : ∀ T ∈ m.primeFactors.powerset, 0 ≤ ∑ p ∈ T, logBase x p := fun T hT =>
    sum_nonneg fun p hp =>
      logBase_nonneg hx (Nat.prime_of_mem_primeFactors (mem_powerset.mp hT hp)).one_le
  have hexpand : ∀ ξ : ℝ, (∏ p ∈ m.primeFactors,
        (1 - Complex.exp (-(logBase x p : ℂ) * (1 + Complex.I * ξ)))) * fourierRep F ξ =
      ∑ T ∈ m.primeFactors.powerset, (-1 : ℂ) ^ T.card *
        (Complex.exp (-((∑ p ∈ T, logBase x p : ℝ) : ℂ) * (1 + Complex.I * ξ)) *
          fourierRep F ξ) := by
    intro ξ
    simp only [sub_eq_add_neg]
    rw [prod_one_add, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_neg, ← Complex.exp_sum, mul_assoc]
    congr 3
    push_cast
    rw [← sum_neg_distrib, sum_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hexpand),
    integral_finsetSum _ fun T hT =>
      (integrable_cexp_mul_fourierRep hF hcs (hpos T hT)).const_mul _,
    smoothWeight_eq_powerset F x hm]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [integral_const_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, fourierRep_eq hF hcs (∑ p ∈ T, logBase x p)]

lemma integrable_gW_mul {φ : ℝ → ℝ} (hφ : Integrable φ) (hφ0 : ∀ ξ, 0 ≤ φ ξ) {x : ℝ}
    (hx : 1 < x) (m : ℕ) : Integrable (fun ξ : ℝ => gW (1 + |ξ|) x m * φ ξ) := by
  refine hφ.mono' ((continuous_gW_comp x m).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  have h1 : (0 : ℝ) ≤ 1 + |ξ| := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (gW_nonneg h1 hx m) (hφ0 ξ))]
  exact mul_le_of_le_one_left (hφ0 ξ) (gW_le_one h1 hx m)

lemma abs_smoothWeight_le_integral {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F)
    {x : ℝ} (hx : 1 < x) {m : ℕ} (hm : m ≠ 0) :
    |smoothWeight F x m| ≤
      2 ^ m.primeFactors.card * ∫ ξ : ℝ, gW (1 + |ξ|) x m * ‖fourierRep F ξ‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, smoothWeight_eq_integral hF hcs hx hm,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_gW_mul (fourierRep_integrable hF hcs).norm (fun _ => norm_nonneg _) hx m).const_mul
      _) (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_prod, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold gW
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  exact norm_one_sub_cexp_le (logBase_nonneg hx (Nat.prime_of_mem_primeFactors hp).one_le)

/-- A product `λ_F λ_G` is bounded by an average of the weights `gW`, with a density `φ` which has
all polynomial moments. -/
lemma exists_density {F G : ℝ → ℝ} (hF : IsTestFn F) (hG : IsTestFn G) :
    ∃ φ : ℝ → ℝ, (∀ ξ, 0 ≤ φ ξ) ∧ (∀ A : ℕ, Integrable (fun ξ => (1 + |ξ|) ^ A * φ ξ)) ∧
      Integrable φ ∧ ∀ x : ℝ, 1 < x → ∀ m : ℕ, m ≠ 0 →
        |pairWeight F G x m| ≤
          4 ^ m.primeFactors.card * ∫ ξ : ℝ, gW (1 + |ξ|) x m * φ ξ := by
  set M : ℝ := ∫ ξ : ℝ, ‖fourierRep G ξ‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨fun ξ => M * ‖fourierRep F ξ‖, fun ξ => mul_nonneg hM0 (norm_nonneg _), fun A => ?_,
    (fourierRep_integrable hF.1 hF.2.1).norm.const_mul M, fun x hx m hm => ?_⟩
  · have := (fourierRep_pow_norm_integrable hF.1 hF.2.1 A).const_mul M
    refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    ring
  · have h1 := abs_smoothWeight_le_integral hF.1 hF.2.1 hx hm
    have h2 := abs_smoothWeight_le_integral hG.1 hG.2.1 hx hm
    have h3 : ∫ ξ : ℝ, gW (1 + |ξ|) x m * ‖fourierRep G ξ‖ ≤ M := by
      refine integral_mono (integrable_gW_mul (fourierRep_integrable hG.1 hG.2.1).norm
        (fun _ => norm_nonneg _) hx m) (fourierRep_integrable hG.1 hG.2.1).norm fun ξ => ?_
      exact mul_le_of_le_one_left (norm_nonneg _) (gW_le_one (by positivity) hx m)
    have h4 : |smoothWeight G x m| ≤ 2 ^ m.primeFactors.card * M :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have h5 : (∫ ξ : ℝ, gW (1 + |ξ|) x m * (M * ‖fourierRep F ξ‖)) =
        M * ∫ ξ : ℝ, gW (1 + |ξ|) x m * ‖fourierRep F ξ‖ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      ring
    unfold pairWeight
    rw [abs_mul, h5]
    refine (mul_le_mul h1 h4 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans (le_of_eq ?_)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    ring

/-! ### 3. Splitting off the small primes -/

/-- Write `m = d m'` where `d` is the product of the smallest prime factors of `m`, as many as
possible with `d ≤ y`. -/
lemma exists_split {m : ℕ} (hm : m ≠ 0) {y : ℝ} (hy : 1 ≤ y) :
    ∃ d m' : ℕ, m = d * m' ∧ (d : ℝ) ≤ y ∧
      (∀ p : ℕ, p.Prime → p ∣ m' → y < (p : ℝ) ^ (ArithmeticFunction.cardFactors d + 1)) ∧
      (∀ p : ℕ, p.Prime → p ∣ m' → ∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) := by
  classical
  set l := m.primeFactorsList with hl
  set P : ℕ → Prop := fun i => (((l.take i).prod : ℕ) : ℝ) ≤ y with hP
  set i := Nat.findGreatest P l.length with hi
  have hP0 : P 0 := by simpa [hP] using hy
  have hPi : P i := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hil : i ≤ l.length := Nat.findGreatest_le _
  have hlp : ∀ p ∈ l, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hprod : (l.take i).prod * (l.drop i).prod = m := by
    rw [List.prod_take_mul_prod_drop, hl, Nat.prod_primeFactorsList hm]
  have hOm : ArithmeticFunction.cardFactors (l.take i).prod = i := by
    rw [ArithmeticFunction.cardFactors_apply]
    have := Nat.primeFactorsList_unique (n := (l.take i).prod) rfl
      (fun p hp => hlp p (List.mem_of_mem_take hp))
    rw [← this.length_eq, List.length_take, min_eq_left hil]
  have hmem : ∀ L : List ℕ, (∀ a ∈ L, a.Prime) → ∀ p : ℕ, p.Prime → p ∣ L.prod → p ∈ L := by
    intro L hL p hp hdvd
    obtain ⟨a, ha, hpa⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hL a ha)).mp hpa]
  have hsorted : l.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted m).pairwise
  rw [← List.take_append_drop i l, List.pairwise_append] at hsorted
  obtain ⟨_, hdropsorted, hcross⟩ := hsorted
  have hdropmem : ∀ p : ℕ, p.Prime → p ∣ (l.drop i).prod → p ∈ l.drop i := fun p hp h =>
    hmem _ (fun a ha => hlp a (List.mem_of_mem_drop ha)) p hp h
  have htakemem : ∀ q : ℕ, q.Prime → q ∣ (l.take i).prod → q ∈ l.take i := fun q hq h =>
    hmem _ (fun a ha => hlp a (List.mem_of_mem_take ha)) q hq h
  refine ⟨(l.take i).prod, (l.drop i).prod, hprod.symm, hPi, fun p hp hpm => ?_,
    fun p hp hpm q hq hqd => hcross q (htakemem q hq hqd) p (hdropmem p hp hpm)⟩
  have hpdrop := hdropmem p hp hpm
  have hlt : i < l.length := by
    by_contra h
    rw [List.drop_eq_nil_of_le (not_lt.mp h)] at hpdrop
    exact List.not_mem_nil hpdrop
  have hnot : ¬ P (i + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self i) hlt
  have hhead : l[i] ≤ p := by
    rw [List.drop_eq_getElem_cons hlt] at hpdrop hdropsorted
    rcases List.mem_cons.mp hpdrop with rfl | htail
    · exact le_rfl
    · exact (List.pairwise_cons.mp hdropsorted).1 p htail
  have hd : (l.take i).prod ≤ p ^ i := by
    have := List.prod_le_pow_card (l.take i) p (fun a ha => hcross a ha p hpdrop)
    rwa [List.length_take, min_eq_left hil] at this
  have hnat : (l.take (i + 1)).prod ≤ p ^ (i + 1) := by
    rw [List.prod_take_succ l i hlt, pow_succ]
    exact Nat.mul_le_mul hd hhead
  rw [hOm]
  calc y < (((l.take (i + 1)).prod : ℕ) : ℝ) := not_le.mp hnot
    _ ≤ (p : ℝ) ^ (i + 1) := by exact_mod_cast hnat

/-! ### 4. Sums over primes -/

lemma sum_log_div_prime_le_nat (N : ℕ) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p ≤ 3 * (Nat.log 2 N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N < 2
    · have : (range (N + 1)).filter Nat.Prime = ∅ := by
        refine filter_eq_empty_iff.mpr fun p hp hpr => ?_
        have := hpr.two_le
        have := mem_range.mp hp
        omega
      simp [this]
    have hN2 : 2 ≤ N := not_lt.mp hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hsplit := sum_filter_add_sum_filter_not ((range (N + 1)).filter Nat.Prime)
      (fun p => p ≤ N / 2) (fun p : ℕ => Real.log p / p)
    have h1 : ((range (N + 1)).filter Nat.Prime).filter (fun p => p ≤ N / 2) =
        (range (N / 2 + 1)).filter Nat.Prime := by
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, h⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨h, hp⟩
        exact ⟨⟨by omega, hp⟩, by omega⟩
    have h2 : ∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N / 2),
        Real.log p / p ≤ 3 := by
      have hterm : ∀ p ∈ ((range (N + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N / 2),
          Real.log p / p ≤ Real.log p * (2 / N) := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
        have hpr := (mem_filter.mp hp1).2
        have hpR : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have h2p : N ≤ 2 * p := by omega
        have h2pR : (N : ℝ) ≤ 2 * p := by exact_mod_cast h2p
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg p)
        rw [div_le_div_iff₀ hpR hNR]
        linarith
      have hθ : ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * N := by
        have h := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)
        rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast] at h
        refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h
        ext p
        simp
      have hlog4 : Real.log 4 ≤ 1.4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9
        push_cast
        linarith
      calc ∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N / 2), Real.log p / p
          ≤ ∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N / 2),
              Real.log p * (2 / N) := sum_le_sum hterm
        _ ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p * (2 / N) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
              mul_nonneg (Real.log_natCast_nonneg p) (by positivity)
        _ = (∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p) * (2 / N) := (sum_mul _ _ _).symm
        _ ≤ (Real.log 4 * N) * (2 / N) := mul_le_mul_of_nonneg_right hθ (by positivity)
        _ = 2 * Real.log 4 := by field_simp
        _ ≤ 3 := by linarith
    rw [← hsplit, h1, Nat.log_of_one_lt_of_le one_lt_two hN2]
    have := ih (N / 2) (by omega)
    push_cast
    linarith

lemma sum_log_div_prime_le (N : ℕ) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p ≤ 5 * Real.log N := by
  refine (sum_log_div_prime_le_nat N).trans ?_
  have h1 : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by exact_mod_cast Real.natLog_le_logb N 2
  have h2 : Real.logb 2 N = Real.log N / Real.log 2 := rfl
  have h3 := Real.log_two_gt_d9
  have h4 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h5 : Real.log N / Real.log 2 ≤ Real.log N * (5 / 3) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma sum_log_div_prime_le_of_le {N : ℕ} {z : ℝ} (hz : 1 ≤ z) (hN : (N : ℝ) ≤ z) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p ≤ 5 * Real.log z := by
  refine (sum_log_div_prime_le N).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rcases Nat.eq_zero_or_pos N with h | h
  · simpa [h] using Real.log_nonneg hz
  · exact Real.log_le_log (by exact_mod_cast h) hN

lemma sum_inv_prime_le {y : ℝ} (hy : 2 ≤ y) (J : ℕ) :
    ∑ p ∈ ((range (⌊y ^ (2 ^ J)⌋₊ + 1)).filter Nat.Prime).filter (fun p : ℕ => y < (p : ℝ)),
      (1 : ℝ) / p ≤ 10 * J := by
  induction J with
  | zero =>
    have : ((range (⌊y ^ (2 ^ 0)⌋₊ + 1)).filter Nat.Prime).filter (fun p : ℕ => y < (p : ℝ))
        = ∅ := by
      refine filter_eq_empty_iff.mpr fun p hp hlt => ?_
      have h1 := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
      rw [pow_zero, pow_one] at h1
      have h2 : (p : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp h1
      linarith
    rw [this]
    simp
  | succ J ih =>
    set z : ℝ := y ^ (2 ^ J) with hz
    have hzz : y ^ (2 ^ (J + 1)) = z ^ 2 := by
      rw [hz, ← pow_mul, pow_succ]
    have hyz : y ≤ z := le_self_pow₀ (by linarith) (by positivity)
    have hz2 : 2 ≤ z := hy.trans hyz
    have hz0 : 0 ≤ z := by linarith
    have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
    rw [hzz]
    set S := ((range (⌊z ^ 2⌋₊ + 1)).filter Nat.Prime).filter (fun p : ℕ => y < (p : ℝ)) with hS
    have hsplit := sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ z)
      (fun p : ℕ => (1 : ℝ) / p)
    have h1 : ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ z), (1 : ℝ) / p ≤ 10 * J := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun _ _ _ => by positivity) ih
      obtain ⟨hpS, hpz⟩ := mem_filter.mp hp
      obtain ⟨hp1, hpy⟩ := mem_filter.mp hpS
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, (mem_filter.mp hp1).2⟩, hpy⟩
      exact Nat.lt_succ_of_le (Nat.le_floor hpz)
    have h2 : ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z), (1 : ℝ) / p ≤ 10 := by
      have hterm : ∀ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z),
          (1 : ℝ) / p ≤ Real.log p / p / Real.log z := by
        intro p hp
        obtain ⟨_, hpz⟩ := mem_filter.mp hp
        have hzp : z < p := not_le.mp hpz
        rw [le_div_iff₀ hlogz, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hzp.le)
          (Nat.cast_nonneg p)
      have hsum : ∑ p ∈ (range (⌊z ^ 2⌋₊ + 1)).filter Nat.Prime, Real.log p / p ≤
          5 * Real.log (z ^ 2) :=
        sum_log_div_prime_le_of_le (one_le_pow₀ (by linarith)) (Nat.floor_le (by positivity))
      rw [Real.log_pow] at hsum
      calc ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z), (1 : ℝ) / p
          ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z), Real.log p / p / Real.log z :=
            sum_le_sum hterm
        _ ≤ ∑ p ∈ (range (⌊z ^ 2⌋₊ + 1)).filter Nat.Prime, Real.log p / p / Real.log z :=
            sum_le_sum_of_subset_of_nonneg
              (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) fun p _ _ =>
              div_nonneg (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) hlogz.le
        _ = (∑ p ∈ (range (⌊z ^ 2⌋₊ + 1)).filter Nat.Prime, Real.log p / p) / Real.log z :=
            (sum_div _ _ _).symm
        _ ≤ 10 := by
            rw [div_le_iff₀ hlogz]
            push_cast at hsum
            linarith
    rw [← hsplit]
    push_cast
    linarith

/-- `∑_{p ≤ x} min(σ log_x p, 1) / p ≪ 1 + log σ`. -/
lemma sum_min_div_le {x σ : ℝ} (hx : 1 < x) (hσ : 1 ≤ σ) {X : ℕ} (hX : (X : ℝ) ≤ x) :
    ∑ p ∈ (range (X + 1)).filter Nat.Prime, min (σ * logBase x p) 1 / p ≤
      20 * (1 + Real.log σ) := by
  have hx0 : 0 < x := by linarith
  have hσ0 : 0 < σ := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hlσ : 0 ≤ Real.log σ := Real.log_nonneg hσ
  set y : ℝ := max (x ^ (1 / σ)) 2 with hy
  have hy2 : 2 ≤ y := le_max_right _ _
  set J : ℕ := ⌊Real.logb 2 σ⌋₊ + 1 with hJ
  have hlogb : 0 ≤ Real.logb 2 σ := Real.logb_nonneg one_lt_two hσ
  have hJσ : σ ≤ ((2 ^ J : ℕ) : ℝ) := by
    have h1 : Real.logb 2 σ ≤ (J : ℝ) := by
      rw [hJ]
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have h2 := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2) h1
    rw [Real.rpow_logb two_pos (by norm_num) hσ0, Real.rpow_natCast] at h2
    exact_mod_cast h2
  have hxy : x ≤ y ^ (2 ^ J) := by
    have h1 : (x ^ (1 / σ)) ^ (2 ^ J) ≤ y ^ (2 ^ J) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) (le_max_left _ _) _
    refine le_trans ?_ h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    conv_lhs => rw [← Real.rpow_one x]
    refine Real.rpow_le_rpow_of_exponent_le hx.le ?_
    rw [one_div_mul_eq_div, le_div_iff₀ hσ0, one_mul]
    exact hJσ
  set S := (range (X + 1)).filter Nat.Prime with hS
  have hsplit := sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ y)
    (fun p : ℕ => min (σ * logBase x p) 1 / p)
  have h1 : ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ y), min (σ * logBase x p) 1 / p ≤ 5 := by
    by_cases hbig : 2 ≤ x ^ (1 / σ)
    · have hyx : y = x ^ (1 / σ) := max_eq_left hbig
      have hlogy : Real.log y = Real.log x / σ := by
        rw [hyx, Real.log_rpow hx0]
        ring
      have hsub : S.filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆
          (range (⌊y⌋₊ + 1)).filter Nat.Prime := by
        intro p hp
        obtain ⟨hpS, hpy⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpy)),
          (mem_filter.mp hpS).2⟩
      have hterm : ∀ p : ℕ, min (σ * logBase x p) 1 / p ≤ σ / Real.log x * (Real.log p / p) := by
        intro p
        refine (div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg p)).trans
          (le_of_eq ?_)
        unfold logBase
        ring
      have hsum : ∑ p ∈ (range (⌊y⌋₊ + 1)).filter Nat.Prime, Real.log p / p ≤ 5 * Real.log y :=
        sum_log_div_prime_le_of_le (by linarith) (Nat.floor_le (by linarith))
      calc ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ y), min (σ * logBase x p) 1 / p
          ≤ ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ y), σ / Real.log x * (Real.log p / p) :=
            sum_le_sum fun p _ => hterm p
        _ ≤ ∑ p ∈ (range (⌊y⌋₊ + 1)).filter Nat.Prime, σ / Real.log x * (Real.log p / p) :=
            sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
              mul_nonneg (div_nonneg hσ0.le hL.le)
                (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
        _ = σ / Real.log x * ∑ p ∈ (range (⌊y⌋₊ + 1)).filter Nat.Prime, Real.log p / p :=
            (mul_sum _ _ _).symm
        _ ≤ σ / Real.log x * (5 * Real.log y) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg hσ0.le hL.le)
        _ = 5 := by
            rw [hlogy]
            field_simp
    · have hy2' : y = 2 := max_eq_right (le_of_lt (not_le.mp hbig))
      have hsub : S.filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆ {2} := by
        intro p hp
        obtain ⟨hpS, hpy⟩ := mem_filter.mp hp
        have hpr := (mem_filter.mp hpS).2
        have h2 : p ≤ 2 := by
          rw [hy2'] at hpy
          exact_mod_cast hpy
        exact mem_singleton.mpr (le_antisymm h2 hpr.two_le)
      refine (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_).trans ?_
      · rw [mem_singleton.mp hp]
        exact div_nonneg (min_logBase_nonneg hσ0.le hx (by norm_num)) (by norm_num)
      · rw [sum_singleton]
        have := min_le_right (σ * logBase x 2) 1
        push_cast
        linarith
  have h2 : ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), min (σ * logBase x p) 1 / p ≤
      10 * J := by
    refine le_trans ?_ (sum_inv_prime_le hy2 J)
    refine (sum_le_sum fun p _ =>
      div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg p)).trans
      (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity)
    obtain ⟨hpS, hpy⟩ := mem_filter.mp hp
    obtain ⟨hpX, hpr⟩ := mem_filter.mp hpS
    have hpX' : (p : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hpX)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hpr⟩, not_le.mp hpy⟩
    exact Nat.lt_succ_of_le (Nat.le_floor ((hpX'.trans hX).trans hxy))
  have hJle : (J : ℝ) ≤ Real.logb 2 σ + 1 := by
    rw [hJ]
    push_cast
    linarith [Nat.floor_le hlogb]
  have hlogb' : Real.logb 2 σ ≤ Real.log σ * (3 / 2) := by
    rw [show Real.logb 2 σ = Real.log σ / Real.log 2 from rfl,
      div_le_iff₀ (Real.log_pos one_lt_two)]
    have := Real.log_two_gt_d9
    nlinarith
  rw [← hsplit]
  linarith

/-! ### 5. The Euler product bound -/

/-- `C ^ Ω(d) · ∏_{p ∣ d} min(σ log_x p, 1) / d`, restricted to `d` coprime to `W`. -/
noncomputable def rk (C σ x : ℝ) (W d : ℕ) : ℝ :=
  if d.Coprime W then C ^ ArithmeticFunction.cardFactors d * gW σ x d / d else 0

lemma rk_nonneg {C σ x : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hx : 1 < x) (W d : ℕ) :
    0 ≤ rk C σ x W d := by
  unfold rk
  split_ifs
  · exact div_nonneg (mul_nonneg (pow_nonneg hC _) (gW_nonneg hσ hx d)) (Nat.cast_nonneg d)
  · exact le_rfl

lemma rk_one (C σ x : ℝ) (W : ℕ) : rk C σ x W 1 = 1 := by
  simp [rk, gW]

lemma rk_mul (C σ x : ℝ) (W : ℕ) {m n : ℕ} (h : m.Coprime n) :
    rk C σ x W (m * n) = rk C σ x W m * rk C σ x W n := by
  by_cases hm : m = 0
  · subst hm
    rw [Nat.coprime_zero_left] at h
    subst h
    rw [rk_one, zero_mul, mul_one]
  by_cases hn : n = 0
  · subst hn
    rw [Nat.coprime_zero_right] at h
    subst h
    rw [rk_one, one_mul, one_mul]
  unfold rk
  by_cases h1 : m.Coprime W
  swap
  · rw [if_neg (fun h3 => h1 (Nat.Coprime.of_dvd_left (dvd_mul_right m n) h3)), if_neg h1,
      zero_mul]
  by_cases h2 : n.Coprime W
  swap
  · rw [if_neg (fun h3 => h2 (Nat.Coprime.of_dvd_left (dvd_mul_left n m) h3)), if_neg h2,
      mul_zero]
  rw [if_pos (Nat.Coprime.mul_left h1 h2), if_pos h1, if_pos h2,
    ArithmeticFunction.cardFactors_mul hm hn, pow_add]
  unfold gW
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors, Nat.cast_mul]
  ring

lemma rk_prime_pow (C σ x : ℝ) (W : ℕ) {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    rk C σ x W (p ^ a) =
      if p.Coprime W then C ^ a * min (σ * logBase x p) 1 / (p : ℝ) ^ a else 0 := by
  unfold rk gW
  rw [ArithmeticFunction.cardFactors_apply_prime_pow hp, Nat.primeFactors_prime_pow ha hp,
    prod_singleton, Nat.cast_pow]
  exact if_congr (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero ha) _ _) rfl rfl

lemma rk_prime_pow_le {C σ x : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hx : 1 < x) {W : ℕ}
    (hW : ∀ p : ℕ, p.Prime → p.Coprime W → 2 * C ≤ (p : ℝ)) {p a : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) :
    rk C σ x W (p ^ a) ≤ min (σ * logBase x p) 1 * (C / p) ^ a ∧
      (p.Coprime W → C / p ≤ 1 / 2) ∧ (¬ p.Coprime W → rk C σ x W (p ^ a) = 0) := by
  have hmin := min_logBase_nonneg hσ hx hp.one_le
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [rk_prime_pow C σ x W hp ha]
    split_ifs
    · rw [div_pow]
      exact le_of_eq (by ring)
    · exact mul_nonneg hmin (pow_nonneg (div_nonneg hC hpR.le) _)
  · rw [div_le_iff₀ hpR]
    have := hW p hp h
    linarith
  · rw [rk_prime_pow C σ x W hp ha, if_neg h]

lemma rk_prime_pow_le_half {C σ x : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hx : 1 < x) {W : ℕ}
    (hW : ∀ p : ℕ, p.Prime → p.Coprime W → 2 * C ≤ (p : ℝ)) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    rk C σ x W (p ^ a) ≤ (1 / 2 : ℝ) ^ a := by
  rcases eq_or_ne a 0 with ha | ha
  · simp [ha, rk_one]
  obtain ⟨h1, h2, h3⟩ := rk_prime_pow_le hC hσ hx hW hp ha
  by_cases hc : p.Coprime W
  · refine h1.trans ?_
    have hr : (C / p) ^ a ≤ (1 / 2 : ℝ) ^ a :=
      pow_le_pow_left₀ (div_nonneg hC (Nat.cast_nonneg p)) (h2 hc) a
    exact (mul_le_of_le_one_left (pow_nonneg (div_nonneg hC (Nat.cast_nonneg p)) _)
      (min_le_right _ _)).trans hr
  · rw [h3 hc]
    positivity

lemma summable_rk_prime_pow {C σ x : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hx : 1 < x) {W : ℕ}
    (hW : ∀ p : ℕ, p.Prime → p.Coprime W → 2 * C ≤ (p : ℝ)) {p : ℕ} (hp : p.Prime) :
    Summable (fun a : ℕ => rk C σ x W (p ^ a)) :=
  Summable.of_nonneg_of_le (fun _ => rk_nonneg hC hσ hx _ _)
    (fun a => rk_prime_pow_le_half hC hσ hx hW hp a) summable_geometric_two

lemma tsum_rk_prime_pow_succ_le {C σ x : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hx : 1 < x) {W : ℕ}
    (hW : ∀ p : ℕ, p.Prime → p.Coprime W → 2 * C ≤ (p : ℝ)) {p : ℕ} (hp : p.Prime) :
    ∑' a : ℕ, rk C σ x W (p ^ (a + 1)) ≤ 2 * C * min (σ * logBase x p) 1 / p := by
  have hmin := min_logBase_nonneg hσ hx hp.one_le
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hCp : 0 ≤ C / p := div_nonneg hC hpR.le
  have hbound : ∀ a : ℕ, rk C σ x W (p ^ (a + 1)) ≤
      (min (σ * logBase x p) 1 * (C / p)) * (1 / 2 : ℝ) ^ a := by
    intro a
    obtain ⟨h1, h2, h3⟩ := rk_prime_pow_le hC hσ hx hW hp (Nat.succ_ne_zero a)
    by_cases hc : p.Coprime W
    · refine h1.trans ?_
      rw [Nat.succ_eq_add_one, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCp (h2 hc) a) (mul_nonneg hmin hCp)
    · rw [h3 hc]
      exact mul_nonneg (mul_nonneg hmin hCp) (by positivity)
  have hs := (summable_rk_prime_pow hC hσ hx hW hp).comp_injective (add_left_injective 1)
  refine (hs.tsum_le_tsum hbound (summable_geometric_two.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_geometric_two]
  ring

/-- The Rankin-type bound `∑_{d ≤ x, (d, W) = 1} C^{Ω d} g(d)/d ≪ σ^{O(1)}`. -/
lemma sum_rk_le {C σ x : ℝ} (hC : 0 ≤ C) (hσ : 1 ≤ σ) (hx : 1 < x) {W : ℕ}
    (hW : ∀ p : ℕ, p.Prime → p.Coprime W → 2 * C ≤ (p : ℝ)) {X : ℕ} (hX : (X : ℝ) ≤ x) :
    ∑ d ∈ Icc 1 X, rk C σ x W d ≤ Real.exp (40 * C) * σ ^ ⌈40 * C⌉₊ := by
  classical
  have hσ0 : 0 ≤ σ := by linarith
  have hnorm : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖rk C σ x W (p ^ n)‖) := by
    intro p hp
    refine (summable_rk_prime_pow hC hσ0 hx hW hp).congr fun n => ?_
    rw [Real.norm_of_nonneg (rk_nonneg hC hσ0 hx _ _)]
  have heuler := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := rk C σ x W) (rk_one C σ x W) (fun h => rk_mul C σ x W h) hnorm (X + 1)).2
  have hmem : ∀ d ∈ Icc 1 X, d ∈ Nat.smoothNumbers (X + 1) := by
    intro d hd
    obtain ⟨h1, h2⟩ := mem_Icc.mp hd
    exact Nat.mem_smoothNumbers_of_lt h1 (Nat.lt_succ_of_le h2)
  have h1 : ∑ d ∈ Icc 1 X, rk C σ x W d ≤
      ∏ p ∈ (X + 1).primesBelow, ∑' n : ℕ, rk C σ x W (p ^ n) := by
    rw [← sum_subtype_of_mem (p := fun d => d ∈ Nat.smoothNumbers (X + 1)) (rk C σ x W) hmem]
    exact sum_le_hasSum _ (fun _ _ => rk_nonneg hC hσ0 hx _ _) heuler
  have h2 : ∏ p ∈ (X + 1).primesBelow, ∑' n : ℕ, rk C σ x W (p ^ n) ≤
      ∏ p ∈ (X + 1).primesBelow, Real.exp (2 * C * (min (σ * logBase x p) 1 / p)) := by
    refine prod_le_prod₀ (fun p _ => tsum_nonneg fun _ => rk_nonneg hC hσ0 hx _ _) fun p hp => ?_
    have hpr := Nat.prime_of_mem_primesBelow hp
    rw [(summable_rk_prime_pow hC hσ0 hx hW hpr).tsum_eq_zero_add, pow_zero, rk_one]
    have h3 := tsum_rk_prime_pow_succ_le hC hσ0 hx hW hpr
    have h4 := Real.add_one_le_exp (2 * C * (min (σ * logBase x p) 1 / p))
    rw [← mul_div_assoc] at h4 ⊢
    linarith
  have h3 : ∑ p ∈ (X + 1).primesBelow, 2 * C * (min (σ * logBase x p) 1 / p) ≤
      40 * C + Real.log σ * (40 * C) := by
    rw [← mul_sum]
    have h4 := sum_min_div_le (x := x) (σ := σ) hx hσ hX
    have h5 : (range (X + 1)).filter Nat.Prime = (X + 1).primesBelow := rfl
    rw [h5] at h4
    refine (mul_le_mul_of_nonneg_left h4 (by linarith)).trans (le_of_eq ?_)
    ring
  refine h1.trans (h2.trans ?_)
  rw [← Real.exp_sum]
  refine (Real.exp_le_exp.mpr h3).trans ?_
  rw [Real.exp_add, ← Real.rpow_def_of_pos (by linarith : 0 < σ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hσ (Nat.le_ceil _)

lemma sum_rk_dvd_le {C σ x : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hx : 1 < x) {W : ℕ}
    (hW : ∀ p : ℕ, p.Prime → p.Coprime W → 2 * C ≤ (p : ℝ)) (X : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ (Icc 1 X).filter (fun d => p ∣ d), rk C σ x W d ≤
      2 * C * min (σ * logBase x p) 1 / p * ∑ e ∈ Icc 1 X, rk C σ x W e := by
  classical
  set f : ℕ → ℕ × ℕ := fun d => (d.factorization p, d / p ^ d.factorization p) with hf
  set S := (Icc 1 X).filter (fun d => p ∣ d) with hS
  have hdec : ∀ d : ℕ, p ^ (f d).1 * (f d).2 = d := fun d => Nat.ordProj_mul_ordCompl_eq_self d p
  have hinj : Set.InjOn f S := by
    intro a _ b _ h
    rw [← hdec a, ← hdec b, h]
  have hmaps : ∀ d ∈ S, f d ∈ Icc 1 X ×ˢ Icc 1 X := by
    intro d hd
    obtain ⟨hd1, hpd⟩ := mem_filter.mp hd
    obtain ⟨h1, h2⟩ := mem_Icc.mp hd1
    have hd0 : d ≠ 0 := by omega
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact hp.factorization_pos_of_dvd hd0 hpd
    · exact ((Nat.factorization_lt p hd0).le).trans h2
    · exact Nat.ordCompl_pos p hd0
    · exact (Nat.ordCompl_le d p).trans h2
  have hval : ∀ d ∈ S, rk C σ x W d = rk C σ x W (p ^ (f d).1) * rk C σ x W (f d).2 := by
    intro d hd
    have hd0 : d ≠ 0 := by
      have := (mem_Icc.mp (mem_filter.mp hd).1).1
      omega
    conv_lhs => rw [← hdec d]
    exact rk_mul C σ x W (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hd0))
  have h1 : ∑ d ∈ S, rk C σ x W d ≤
      (∑ a ∈ Icc 1 X, rk C σ x W (p ^ a)) * ∑ e ∈ Icc 1 X, rk C σ x W e := by
    rw [sum_congr rfl hval, sum_mul_sum, ← sum_product']
    rw [← sum_image (f := fun q : ℕ × ℕ => rk C σ x W (p ^ q.1) * rk C σ x W q.2) hinj]
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun q _ _ => ?_
    exact mul_nonneg (rk_nonneg hC hσ hx _ _) (rk_nonneg hC hσ hx _ _)
  have h2 : ∑ a ∈ Icc 1 X, rk C σ x W (p ^ a) ≤ 2 * C * min (σ * logBase x p) 1 / p := by
    refine le_trans ?_ (tsum_rk_prime_pow_succ_le hC hσ hx hW hp)
    have hs := (summable_rk_prime_pow hC hσ hx hW hp).comp_injective (add_left_injective 1)
    have himg : Icc 1 X = (range X).image (fun a => a + 1) := by
      ext a
      simp only [mem_Icc, mem_image, mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨a - 1, by omega, by omega⟩
      · rintro ⟨b, hb, rfl⟩
        omega
    rw [himg, sum_image (fun a _ b _ h => add_left_injective 1 h)]
    exact hs.sum_le_tsum _ (fun _ _ => rk_nonneg hC hσ hx _ _)
  exact h1.trans (mul_le_mul_of_nonneg_right h2
    (sum_nonneg fun _ _ => rk_nonneg hC hσ hx _ _))

open Classical in
/-- The same sum restricted to `d` having a prime factor up to `x ^ ε` is smaller by a factor
`O(σ ε)`. -/
lemma sum_rk_small_le {C σ x ε : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hx : 1 < x) (hε : 0 ≤ ε)
    {W : ℕ} (hW : ∀ p : ℕ, p.Prime → p.Coprime W → 2 * C ≤ (p : ℝ)) (X : ℕ) :
    ∑ d ∈ (Icc 1 X).filter (fun d => ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ (q : ℝ) ≤ x ^ ε), rk C σ x W d ≤
      10 * C * σ * ε * ∑ e ∈ Icc 1 X, rk C σ x W e := by
  classical
  have hL : 0 < Real.log x := Real.log_pos hx
  set z : ℝ := x ^ ε with hz
  have hz1 : 1 ≤ z := Real.one_le_rpow hx.le hε
  set P := (range (⌊z⌋₊ + 1)).filter Nat.Prime with hP
  set T := ∑ e ∈ Icc 1 X, rk C σ x W e with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => rk_nonneg hC hσ hx _ _
  have h1 : ∑ d ∈ (Icc 1 X).filter (fun d => ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ (q : ℝ) ≤ z),
        rk C σ x W d ≤
      ∑ q ∈ P, ∑ d ∈ (Icc 1 X).filter (fun d => q ∣ d), rk C σ x W d := by
    simp only [sum_filter (fun d => _ ∣ d)]
    rw [sum_comm, sum_filter]
    refine sum_le_sum fun d _ => ?_
    have hnn : ∀ q ∈ P, 0 ≤ if q ∣ d then rk C σ x W d else 0 := by
      intro q _
      split_ifs
      exacts [rk_nonneg hC hσ hx _ _, le_rfl]
    split_ifs with h
    · obtain ⟨q, hq, hqd, hqz⟩ := h
      have hqP : q ∈ P :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqz)), hq⟩
      refine le_trans ?_ (single_le_sum hnn hqP)
      rw [if_pos hqd]
    · exact sum_nonneg hnn
  have h2 : ∀ q ∈ P, ∑ d ∈ (Icc 1 X).filter (fun d => q ∣ d), rk C σ x W d ≤
      (2 * C * σ / Real.log x * T) * (Real.log q / q) := by
    intro q hq
    have hqr := (mem_filter.mp hq).2
    refine (sum_rk_dvd_le hC hσ hx hW X hqr).trans ?_
    have h3 : 2 * C * min (σ * logBase x q) 1 / q ≤ 2 * C * (σ * logBase x q) / q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
        (Nat.cast_nonneg q)
    refine (mul_le_mul_of_nonneg_right h3 hT0).trans (le_of_eq ?_)
    unfold logBase
    ring
  have h3 : ∑ q ∈ P, Real.log q / q ≤ 5 * (ε * Real.log x) := by
    refine (sum_log_div_prime_le_of_le hz1 (Nat.floor_le (by linarith))).trans (le_of_eq ?_)
    rw [hz, Real.log_rpow (by linarith)]
  have h4 : 0 ≤ 2 * C * σ / Real.log x * T :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) hσ) hL.le) hT0
  calc _ ≤ ∑ q ∈ P, ∑ d ∈ (Icc 1 X).filter (fun d => q ∣ d), rk C σ x W d := h1
    _ ≤ ∑ q ∈ P, (2 * C * σ / Real.log x * T) * (Real.log q / q) := sum_le_sum h2
    _ = (2 * C * σ / Real.log x * T) * ∑ q ∈ P, Real.log q / q := (mul_sum _ _ _).symm
    _ ≤ (2 * C * σ / Real.log x * T) * (5 * (ε * Real.log x)) := mul_le_mul_of_nonneg_left h3 h4
    _ = 10 * C * σ * ε * T := by
        field_simp
        ring

/-! ### 6. Counting in the progression -/

/-- The integers `x ≤ n ≤ 2x` with `n ≡ b(x) (mod W(x))`. -/
noncomputable def prog (b : ℝ → ℕ) (x : ℝ) : Finset ℕ :=
  (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n => n % sieveParamW x = b x % sieveParamW x)

lemma abs_card_modEq_sub_le {x : ℝ} (hx : 1 ≤ x) {q : ℕ} (hq : 0 < q) (a : ℕ) :
    |((((Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter (fun n => n ≡ a [MOD q])).card : ℕ) : ℝ) - x / q| ≤ 2 := by
  set A := ⌈x⌉₊ with hA
  set B := ⌊2 * x⌋₊ with hB
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by
    have : 0 < A := Nat.ceil_pos.mpr (by linarith)
    omega)
  have hIcc : Icc A B = Ioc (A - 1) B := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  have h := Nat.Ioc_filter_modEq_card (A - 1) B hq a
  rw [← hIcc] at h
  set c := ((Icc A B).filter (fun n => n ≡ a [MOD q])).card with hc
  set u : ℤ := ⌊(((B : ℕ) : ℚ) - a) / q⌋ with hu
  set v : ℤ := ⌊((((A - 1 : ℕ)) : ℚ) - a) / q⌋ with hv
  have hcR : (c : ℝ) = max ((u : ℝ) - v) 0 := by
    have : (c : ℤ) = max (u - v) 0 := h
    exact_mod_cast this
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hkey : ∀ (w : ℤ) (N : ℕ), w = ⌊((N : ℚ) - a) / q⌋ →
      (w : ℝ) ≤ ((N : ℝ) - a) / q ∧ ((N : ℝ) - a) / q < w + 1 := by
    intro w N hw
    have h1 : (w : ℚ) ≤ ((N : ℚ) - a) / q := hw ▸ Int.floor_le _
    have h2 : ((N : ℚ) - a) / q < w + 1 := hw ▸ Int.lt_floor_add_one _
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨u1, u2⟩ := hkey u B hu
  obtain ⟨v1, v2⟩ := hkey v (A - 1) hv
  have hAR : (((A - 1 : ℕ)) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub hA1, Nat.cast_one]
  rw [hAR] at v1 v2
  have hB1 : (B : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hB2 : 2 * x < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hA2 : x ≤ (A : ℝ) := Nat.le_ceil _
  have hA3 : (A : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmid : |(((B : ℝ) - a) / q - (((A : ℝ) - 1) - a) / q) - x / q| ≤ 1 := by
    rw [show (((B : ℝ) - a) / q - (((A : ℝ) - 1) - a) / q) - x / q =
      ((B : ℝ) - A + 1 - x) / q by ring, abs_div, abs_of_pos hqR, div_le_one hqR]
    refine le_trans ?_ hq1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have huv : |((u : ℝ) - v) - x / q| ≤ 2 := by
    rw [abs_le] at hmid ⊢
    obtain ⟨m1, m2⟩ := hmid
    exact ⟨by linarith, by linarith⟩
  have hxq : 0 ≤ x / q := div_nonneg (by linarith) hqR.le
  rw [hcR]
  rcases le_total ((u : ℝ) - v) 0 with h0 | h0
  · rw [max_eq_right h0]
    rw [abs_le] at huv ⊢
    exact ⟨by linarith [huv.1], by linarith⟩
  · rwa [max_eq_left h0]

/-- The conditions `n ≡ c (W)`, `M j ∣ n + h j` form a single residue class. -/
lemma exists_modEq {W c : ℕ} (M h : Fin 3 → ℕ) (hM : ∀ j, 0 < M j) (hMW : ∀ j, (M j).Coprime W)
    (hMM : Pairwise (fun i j => (M i).Coprime (M j))) :
    ∃ a : ℕ, ∀ n : ℕ, (n % W = c % W ∧ ∀ j, M j ∣ n + h j) ↔
      n ≡ a [MOD W * M 0 * M 1 * M 2] := by
  have hr : ∀ j, M j ∣ h j * (M j - 1) + h j := by
    intro j
    have e : h j * (M j - 1) + h j = h j * M j := by
      rw [← Nat.mul_succ]
      congr 1
      have := hM j
      omega
    rw [e]
    exact dvd_mul_left _ _
  have hiff : ∀ (j : Fin 3) (n : ℕ), M j ∣ n + h j ↔ n ≡ h j * (M j - 1) [MOD M j] := by
    intro j n
    constructor
    · intro hn
      exact Nat.ModEq.add_right_cancel' (h j)
        ((Nat.modEq_zero_iff_dvd.mpr hn).trans (Nat.modEq_zero_iff_dvd.mpr (hr j)).symm)
    · intro hn
      exact ((Nat.ModEq.add_right (h j) hn).dvd_iff dvd_rfl).mpr (hr j)
  have co0 : W.Coprime (M 0) := (hMW 0).symm
  have co1 : (W * M 0).Coprime (M 1) := Nat.Coprime.mul_left (hMW 1).symm (hMM (by decide))
  have co2 : (W * M 0 * M 1).Coprime (M 2) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (hMW 2).symm (hMM (by decide))) (hMM (by decide))
  let k := Nat.chineseRemainder co0 c (h 0 * (M 0 - 1))
  let l := Nat.chineseRemainder co1 k.val (h 1 * (M 1 - 1))
  let m := Nat.chineseRemainder co2 l.val (h 2 * (M 2 - 1))
  refine ⟨m.val, fun n => ?_⟩
  have hml : m.val ≡ l.val [MOD W * M 0 * M 1] := m.property.1
  have hmk : m.val ≡ k.val [MOD W * M 0] :=
    (Nat.ModEq.of_dvd (dvd_mul_right _ _) hml).trans l.property.1
  have hmW : m.val ≡ c [MOD W] :=
    (Nat.ModEq.of_dvd (dvd_mul_right _ _) hmk).trans k.property.1
  have hm0 : m.val ≡ h 0 * (M 0 - 1) [MOD M 0] :=
    (Nat.ModEq.of_dvd (dvd_mul_left _ _) hmk).trans k.property.2
  have hm1 : m.val ≡ h 1 * (M 1 - 1) [MOD M 1] :=
    (Nat.ModEq.of_dvd (dvd_mul_left _ _) hml).trans l.property.2
  have hm2 : m.val ≡ h 2 * (M 2 - 1) [MOD M 2] := m.property.2
  rw [← Nat.modEq_and_modEq_iff_modEq_mul co2, ← Nat.modEq_and_modEq_iff_modEq_mul co1,
    ← Nat.modEq_and_modEq_iff_modEq_mul co0]
  constructor
  · rintro ⟨hnW, hn⟩
    exact ⟨⟨⟨Nat.ModEq.trans hnW hmW.symm, ((hiff 0 n).mp (hn 0)).trans hm0.symm⟩,
      ((hiff 1 n).mp (hn 1)).trans hm1.symm⟩, ((hiff 2 n).mp (hn 2)).trans hm2.symm⟩
  · rintro ⟨⟨⟨hnW, hn0⟩, hn1⟩, hn2⟩
    refine ⟨Nat.ModEq.trans hnW hmW, fun j => (hiff j n).mpr ?_⟩
    fin_cases j
    · exact hn0.trans hm0
    · exact hn1.trans hm1
    · exact hn2.trans hm2

lemma abs_card_prog_sub_le (b : ℝ → ℕ) {x : ℝ} (hx : 1 ≤ x) (M h : Fin 3 → ℕ)
    (hM : ∀ j, 0 < M j) (hMW : ∀ j, (M j).Coprime (sieveParamW x))
    (hMM : Pairwise (fun i j => (M i).Coprime (M j))) :
    |((((prog b x).filter (fun n => ∀ j, M j ∣ n + h j)).card : ℕ) : ℝ) -
      x / ((sieveParamW x : ℝ) * ∏ j, (M j : ℝ))| ≤ 2 := by
  obtain ⟨a, ha⟩ := exists_modEq (c := b x) M h hM hMW hMM
  have hfil : (prog b x).filter (fun n => ∀ j, M j ∣ n + h j) =
      (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter
        (fun n => n ≡ a [MOD sieveParamW x * M 0 * M 1 * M 2]) := by
    unfold prog
    rw [filter_filter]
    exact filter_congr fun n _ => ha n
  have hq : 0 < sieveParamW x * M 0 * M 1 * M 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (sieveParamW_pos x) (hM 0)) (hM 1)) (hM 2)
  have := abs_card_modEq_sub_le hx hq a
  rw [hfil]
  rw [show (sieveParamW x : ℝ) * ∏ j, (M j : ℝ) =
      ((sieveParamW x * M 0 * M 1 * M 2 : ℕ) : ℝ) by
    rw [Fin.prod_univ_three]
    push_cast
    ring]
  exact this

/-! ### 7. The Selberg upper bound sieve -/

lemma exists_cutoff : ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ G 0 = 1 ∧
    (∀ t, 1 ≤ t → G t = 0) ∧ ∀ t, |G t| ≤ 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, fun t ht => ?_, fun t => ?_⟩
  · exact f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  · refine f.zero_of_le_dist ?_
    change (1 : ℝ) ≤ dist t 0
    rw [Real.dist_eq, sub_zero]
    exact ht.trans (le_abs_self t)
  · rw [abs_of_nonneg f.nonneg]
    exact f.le_one

/-- The sieve moduli: `e ≤ R` coprime to `Q`. -/
noncomputable def moduli (R : ℝ) (Q : ℕ) : Finset ℕ :=
  (Icc 1 ⌊R⌋₊).filter (fun e => e.Coprime Q)

/-- The tuples `(e_j, e'_j)_{j < 3}` of sieve moduli. -/
noncomputable def tuples (R : ℝ) (Q : ℕ) : Finset (Fin 3 → ℕ × ℕ) :=
  Fintype.piFinset (fun _ : Fin 3 => moduli R Q ×ˢ moduli R Q)

/-- The coefficient `μ(e) G(log_R e)`. -/
noncomputable def sc (G : ℝ → ℝ) (R : ℝ) (e : ℕ) : ℝ :=
  (ArithmeticFunction.moebius e : ℝ) * G (logBase R e)

lemma abs_sc_le {G : ℝ → ℝ} (hG : ∀ t, |G t| ≤ 1) (R : ℝ) (e : ℕ) : |sc G R e| ≤ 1 := by
  unfold sc
  rw [abs_mul]
  have hμ : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
  exact mul_le_one₀ hμ (abs_nonneg _) (hG _)

lemma coprime_lcm_of_mem_tuples {R : ℝ} {Q : ℕ} {p : Fin 3 → ℕ × ℕ} (hp : p ∈ tuples R Q)
    (j : Fin 3) : (Nat.lcm (p j).1 (p j).2).Coprime Q ∧ 0 < Nat.lcm (p j).1 (p j).2 := by
  have h := mem_product.mp (Fintype.mem_piFinset.mp hp j)
  obtain ⟨h1, c1⟩ := mem_filter.mp h.1
  obtain ⟨h2, c2⟩ := mem_filter.mp h.2
  have e1 := (mem_Icc.mp h1).1
  have e2 := (mem_Icc.mp h2).1
  exact ⟨Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_left c1 c2),
    Nat.lcm_pos e1 e2⟩

open Classical in
lemma lemma41Sum_eq_sum_tuples (G : ℝ → ℝ) (hG : ∀ t, 1 ≤ t → G t = 0) {R : ℝ} (hR : 1 < R)
    (N Q : ℕ) (hQ : sieveParamW R * N = Q) :
    lemma41Sum false (fun _ : Fin 3 => G) (fun _ => G) N R =
      ∑ p ∈ (tuples R Q).filter
          (fun p => Pairwise (fun i j => (Nat.lcm (p i).1 (p i).2).Coprime
            (Nat.lcm (p j).1 (p j).2))),
        ∏ j, sc G R (p j).1 * sc G R (p j).2 / (Nat.lcm (p j).1 (p j).2 : ℝ) := by
  classical
  set emb : (Fin 3 → ℕ × ℕ) → (Fin 3 → ℕ) × (Fin 3 → ℕ) :=
    fun p => (fun j => (p j).1, fun j => (p j).2) with hemb
  have hinj : Function.Injective emb := by
    intro p q h
    funext j
    exact Prod.ext (congrFun (congrArg Prod.fst h) j) (congrFun (congrArg Prod.snd h) j)
  unfold lemma41Sum
  rw [tsum_eq_sum (s := (tuples R Q).image emb), sum_image hinj.injOn, sum_filter]
  · refine sum_congr rfl fun p hp => ?_
    have hmem := fun j => mem_product.mp (Fintype.mem_piFinset.mp hp j)
    refine if_congr ?_ ?_ rfl
    · rw [hQ]
      constructor
      · rintro ⟨_, _, h⟩
        exact h
      · intro h
        refine ⟨fun j => ?_, fun j => (coprime_lcm_of_mem_tuples hp j).1, h⟩
        exact ⟨(mem_Icc.mp (mem_filter.mp (hmem j).1).1).1,
          (mem_Icc.mp (mem_filter.mp (hmem j).2).1).1⟩
    · refine prod_congr rfl fun j _ => ?_
      simp only [hemb, sc, Bool.false_eq_true, if_false]
      ring
  · intro q hq
    split_ifs with hc
    all_goals
      first
      | (by_contra hne
         apply hq
         have hne' := prod_ne_zero_iff.mp hne
         have key : ∀ j, q.1 j ∈ moduli R Q ∧ q.2 j ∈ moduli R Q := by
           intro j
           have h0 := hne' j (mem_univ _)
           have h1 := (div_ne_zero_iff.mp h0).1
           have hG2 : G (logBase R (q.2 j)) ≠ 0 := right_ne_zero_of_mul h1
           have hG1 : G (logBase R (q.1 j)) ≠ 0 :=
             right_ne_zero_of_mul (left_ne_zero_of_mul h1)
           have hcop := hQ ▸ hc.2.1 j
           have hmem : ∀ e : ℕ, 1 ≤ e → G (logBase R e) ≠ 0 → e ∣ Nat.lcm (q.1 j) (q.2 j) →
               e ∈ moduli R Q := by
             intro e he hGe hdvd
             have hlt : logBase R e < 1 := by
               by_contra h
               exact hGe (hG _ (not_lt.mp h))
             have hle := (logBase_le_iff_le_rpow hR he).mp hlt.le
             rw [Real.rpow_one] at hle
             exact mem_filter.mpr ⟨mem_Icc.mpr ⟨he, Nat.le_floor hle⟩,
               Nat.Coprime.of_dvd_left hdvd hcop⟩
           exact ⟨hmem _ (hc.1 j).1 hG1 (Nat.dvd_lcm_left _ _),
             hmem _ (hc.1 j).2 hG2 (Nat.dvd_lcm_right _ _)⟩
         refine mem_image.mpr ⟨fun j => (q.1 j, q.2 j), ?_, rfl⟩
         exact Fintype.mem_piFinset.mpr fun j => mem_product.mpr (key j))
      | rfl

/-- The integers of the progression with `D j ∣ n + h j` such that `(n + h j) / D j` has no
prime factor below `R`. -/
noncomputable def sifted (b : ℝ → ℕ) (h D : Fin 3 → ℕ) (x R : ℝ) : Finset ℕ :=
  open Classical in
  (prog b x).filter (fun n => ∀ j, D j ∣ n + h j ∧
    ∀ p : ℕ, p.Prime → p ∣ (n + h j) / D j → R ≤ (p : ℝ))

lemma card_sifted_le (b : ℝ → ℕ) (h D : Fin 3 → ℕ) {x R : ℝ} {H : ℕ} (hx : 1 ≤ x) (hR : 1 < R)
    (G : ℝ → ℝ) (hG0 : G 0 = 1) (hG1 : ∀ t, 1 ≤ t → G t = 0) (hGb : ∀ t, |G t| ≤ 1)
    (N : ℕ) (hN : sieveParamW R * N = sieveParamW x * ∏ j, D j)
    (hH : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ sieveParamW x)
    (hh : Pairwise (fun i j => h i ≠ h j)) (hhH : ∀ i j, h i + h j ≤ H)
    (hD : ∀ j, 0 < D j) (hDW : ∀ j, (D j).Coprime (sieveParamW x))
    (hDD : Pairwise (fun i j => (D i).Coprime (D j))) :
    ((sifted b h D x R).card : ℝ) ≤
      x / ((sieveParamW x : ℝ) * ∏ j, (D j : ℝ)) *
        lemma41Sum false (fun _ : Fin 3 => G) (fun _ => G) N R + 2 * R ^ 6 := by
  classical
  set W := sieveParamW x with hWdef
  set δ := ∏ j, D j with hδ
  set Q := W * δ with hQ
  set Bs := (prog b x).filter (fun n => ∀ j, D j ∣ n + h j) with hBs
  set s : ℕ → Fin 3 → ℝ := fun n j => ∑ e ∈ moduli R Q, if e ∣ n + h j then sc G R e else 0
    with hs
  have hR0 : 0 ≤ R := by linarith
  have h1mem : (1 : ℕ) ∈ moduli R Q := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩, Nat.coprime_one_left _⟩
    exact_mod_cast hR.le
  have hDQ : ∀ j, D j ∣ Q := fun j =>
    Dvd.dvd.mul_left (dvd_prod_of_mem D (mem_univ j)) _
  -- on the sifted set the Selberg sums are equal to one
  have hsone : ∀ n ∈ sifted b h D x R, ∀ j, s n j = 1 := by
    intro n hn j
    obtain ⟨_, hcond⟩ := mem_filter.mp hn
    obtain ⟨hdvd, hrough⟩ := hcond j
    have : s n j = if 1 ∣ n + h j then sc G R 1 else 0 := by
      refine sum_eq_single_of_mem 1 h1mem fun e he hne => ?_
      split_ifs with hediv
      · obtain ⟨heI, hecop⟩ := mem_filter.mp he
        have he1 := (mem_Icc.mp heI).1
        have heD : e.Coprime (D j) := Nat.Coprime.of_dvd_right (hDQ j) hecop
        have hequot : e ∣ (n + h j) / D j := by
          refine heD.dvd_of_dvd_mul_left ?_
          rwa [Nat.mul_div_cancel' hdvd]
        obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd hne
        have hRp : R ≤ (p : ℝ) := hrough p hp (hpe.trans hequot)
        have hpele : (p : ℝ) ≤ e := by exact_mod_cast Nat.le_of_dvd (by omega) hpe
        have : 1 ≤ logBase R e := logBase_ge_one_of_le hR (hRp.trans hpele)
        unfold sc
        rw [hG1 _ this, mul_zero]
      · rfl
    rw [this, if_pos (one_dvd _)]
    simp [sc, hG0]
  have h1 : ((sifted b h D x R).card : ℝ) ≤ ∑ n ∈ Bs, ∏ j, (s n j) ^ 2 := by
    have hsub : sifted b h D x R ⊆ Bs := by
      intro n hn
      obtain ⟨hp, hcond⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hp, fun j => (hcond j).1⟩
    calc ((sifted b h D x R).card : ℝ)
        = ∑ n ∈ sifted b h D x R, ∏ j, (s n j) ^ 2 := by
          rw [card_eq_sum_ones]
          push_cast
          refine sum_congr rfl fun n hn => ?_
          simp [hsone n hn]
      _ ≤ ∑ n ∈ Bs, ∏ j, (s n j) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => prod_nonneg fun _ _ => sq_nonneg _
  set L : (Fin 3 → ℕ × ℕ) → Fin 3 → ℕ := fun p j => Nat.lcm (p j).1 (p j).2 with hL
  set A : (Fin 3 → ℕ × ℕ) → ℝ := fun p => ∏ j, sc G R (p j).1 * sc G R (p j).2 with hA
  have hexpand : ∀ n : ℕ, ∏ j, (s n j) ^ 2 =
      ∑ p ∈ tuples R Q, A p * (if ∀ j, L p j ∣ n + h j then 1 else 0) := by
    intro n
    have hsq : ∀ j, (s n j) ^ 2 = ∑ q ∈ moduli R Q ×ˢ moduli R Q,
        if Nat.lcm q.1 q.2 ∣ n + h j then sc G R q.1 * sc G R q.2 else 0 := by
      intro j
      rw [sq, hs]
      simp only
      rw [sum_mul_sum, sum_product]
      refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
      by_cases ha : a ∣ n + h j <;> by_cases hc : c ∣ n + h j <;> simp [ha, hc, Nat.lcm_dvd_iff]
    rw [prod_congr rfl fun j _ => hsq j, prod_univ_sum]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with hall
    · rw [mul_one]
      exact prod_congr rfl fun j _ => if_pos (hall j)
    · rw [mul_zero]
      obtain ⟨j, hj⟩ := not_forall.mp hall
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  have h2 : ∑ n ∈ Bs, ∏ j, (s n j) ^ 2 =
      ∑ p ∈ tuples R Q, A p * ((Bs.filter (fun n => ∀ j, L p j ∣ n + h j)).card : ℝ) := by
    rw [sum_congr rfl fun n _ => hexpand n, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum, sum_boole]
  set X : ℝ := x / ((W : ℝ) * ∏ j, (D j : ℝ)) with hX
  set PW : (Fin 3 → ℕ × ℕ) → Prop := fun p => Pairwise (fun i j => (L p i).Coprime (L p j))
    with hPW
  have h3 : ∀ p ∈ tuples R Q,
      A p * ((Bs.filter (fun n => ∀ j, L p j ∣ n + h j)).card : ℝ) ≤
        (if PW p then X * (A p / ∏ j, (L p j : ℝ)) else 0) + 2 * |A p| := by
    intro p hp
    have hLQ : ∀ j, (L p j).Coprime Q := fun j => (coprime_lcm_of_mem_tuples hp j).1
    have hLpos : ∀ j, 0 < L p j := fun j => (coprime_lcm_of_mem_tuples hp j).2
    have hLW : ∀ j, (L p j).Coprime W := fun j =>
      Nat.Coprime.of_dvd_right (dvd_mul_right _ _) (hLQ j)
    have hLD : ∀ j, (D j).Coprime (L p j) := fun j =>
      (Nat.Coprime.of_dvd_right (hDQ j) (hLQ j)).symm
    have hfil : Bs.filter (fun n => ∀ j, L p j ∣ n + h j) =
        (prog b x).filter (fun n => ∀ j, D j * L p j ∣ n + h j) := by
      rw [hBs, filter_filter]
      refine filter_congr fun n _ => ?_
      constructor
      · rintro ⟨h1, h2⟩ j
        exact (hLD j).mul_dvd_of_dvd_of_dvd (h1 j) (h2 j)
      · intro h1
        exact ⟨fun j => (dvd_mul_right _ _).trans (h1 j),
          fun j => (dvd_mul_left _ _).trans (h1 j)⟩
    rw [hfil]
    by_cases hpw : PW p
    · rw [if_pos hpw]
      have hcount := abs_card_prog_sub_le b hx (fun j => D j * L p j) h
        (fun j => Nat.mul_pos (hD j) (hLpos j))
        (fun j => Nat.Coprime.mul_left (hDW j) (hLW j))
        (fun i j hij => by
          have c1 : (D i).Coprime (D j) := hDD hij
          have c2 : (D i).Coprime (L p j) :=
            Nat.Coprime.of_dvd_left (hDQ i) (hLQ j).symm
          have c3 : (L p i).Coprime (D j) := Nat.Coprime.of_dvd_right (hDQ j) (hLQ i)
          have c4 : (L p i).Coprime (L p j) := hpw hij
          exact Nat.Coprime.mul_left (Nat.Coprime.mul_right c1 c2)
            (Nat.Coprime.mul_right c3 c4))
      set c : ℝ := (((prog b x).filter (fun n => ∀ j, D j * L p j ∣ n + h j)).card : ℝ) with hc
      have hmain : x / ((W : ℝ) * ∏ j, ((D j * L p j : ℕ) : ℝ)) = X / ∏ j, (L p j : ℝ) := by
        rw [hX, div_div]
        congr 1
        rw [show (∏ j, ((D j * L p j : ℕ) : ℝ)) = (∏ j, (D j : ℝ)) * ∏ j, (L p j : ℝ) by
          rw [← prod_mul_distrib]
          exact prod_congr rfl fun j _ => by push_cast; rfl]
        ring
      rw [hmain] at hcount
      have hsplit : A p * c = X * (A p / ∏ j, (L p j : ℝ)) +
          A p * (c - X / ∏ j, (L p j : ℝ)) := by ring
      rw [hsplit]
      refine add_le_add le_rfl ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hcount (abs_nonneg _)
    · rw [if_neg hpw, zero_add]
      have hempty : (prog b x).filter (fun n => ∀ j, D j * L p j ∣ n + h j) = ∅ := by
        refine filter_eq_empty_iff.mpr fun n _ hn => hpw fun i j hij => ?_
        refine Nat.coprime_of_dvd fun r hr hri hrj => ?_
        have d1 : r ∣ n + h i := hri.trans ((dvd_mul_left _ _).trans (hn i))
        have d2 : r ∣ n + h j := hrj.trans ((dvd_mul_left _ _).trans (hn j))
        have hrH : r ≤ H := (LevelSieve.le_add_of_dvd_add d1 d2 (hh hij)).trans (hhH i j)
        exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, hri, hH r hr hrH⟩ (hLW i)
      rw [hempty]
      simp
  have h4 : ∑ p ∈ tuples R Q, |A p| ≤ R ^ 6 := by
    have hA1 : ∀ p ∈ tuples R Q, |A p| ≤ 1 := by
      intro p _
      rw [hA]
      simp only
      rw [abs_prod]
      refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
      rw [abs_mul]
      exact mul_le_one₀ (abs_sc_le hGb R _) (abs_nonneg _) (abs_sc_le hGb R _)
    have hcard : (tuples R Q).card ≤ ⌊R⌋₊ ^ 6 := by
      have hm : (moduli R Q).card ≤ ⌊R⌋₊ := by
        refine (card_filter_le _ _).trans ?_
        simp
      unfold tuples
      rw [Fintype.card_piFinset]
      simp only [card_product, prod_const, card_univ, Fintype.card_fin]
      calc ((moduli R Q).card * (moduli R Q).card) ^ 3
          ≤ (⌊R⌋₊ * ⌊R⌋₊) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul hm hm) 3
        _ = ⌊R⌋₊ ^ 6 := by ring
    calc ∑ p ∈ tuples R Q, |A p| ≤ ∑ _p ∈ tuples R Q, (1 : ℝ) := sum_le_sum hA1
      _ = ((tuples R Q).card : ℝ) := by simp
      _ ≤ ((⌊R⌋₊ ^ 6 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ R ^ 6 := by
          push_cast
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hR0) 6
  have h5 : (∑ p ∈ tuples R Q, if PW p then X * (A p / ∏ j, (L p j : ℝ)) else 0) =
      X * lemma41Sum false (fun _ : Fin 3 => G) (fun _ => G) N R := by
    rw [lemma41Sum_eq_sum_tuples G hG1 hR N Q hN, mul_sum, sum_filter]
    refine sum_congr rfl fun p _ => if_congr Iff.rfl ?_ rfl
    rw [hA]
    simp only [hL]
    rw [prod_div_distrib]
  calc ((sifted b h D x R).card : ℝ) ≤ ∑ n ∈ Bs, ∏ j, (s n j) ^ 2 := h1
    _ = ∑ p ∈ tuples R Q, A p * ((Bs.filter (fun n => ∀ j, L p j ∣ n + h j)).card : ℝ) := h2
    _ ≤ ∑ p ∈ tuples R Q,
          ((if PW p then X * (A p / ∏ j, (L p j : ℝ)) else 0) + 2 * |A p|) := sum_le_sum h3
    _ = X * lemma41Sum false (fun _ : Fin 3 => G) (fun _ => G) N R +
          2 * ∑ p ∈ tuples R Q, |A p| := by rw [sum_add_distrib, h5, mul_sum]
    _ ≤ _ := by linarith

/-- The upper bound for the sieve sum which follows from Lemma 4.1. -/
lemma exists_lemma41_bound (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R in atTop, ∀ N : ℕ, 1 ≤ N → N.Coprime (sieveParamW R) →
      Real.log (N : ℝ) ≤ (Real.log R) ^ 2 →
      lemma41Sum false (fun _ : Fin 3 => G) (fun _ => G) N R ≤
        K * (sieveParamB R)⁻¹ ^ 3 * ((N : ℝ) / (N.totient : ℝ)) ^ 3 := by
  have h := lemma_4_1_uniform false (k := 3) (fun _ => G) (fun _ => G)
    (fun _ => ⟨hG, hGc, hG, hGc⟩) 1 2
  set c : ℝ := ∏ _j : Fin 3, ∫ t in Set.Ioi (0 : ℝ), deriv G t * deriv G t with hc
  refine ⟨|c| + 1, by positivity, ?_⟩
  filter_upwards [h 1 one_pos, eventually_gt_atTop (1 : ℝ)] with R hR hR1 N hN1 hNW hlog
  have h1 := hR N hN1 hNW (by rwa [one_mul, Real.rpow_two])
  have hz : (sieveParamB R) ^ (-((3 : ℕ) : ℤ)) = (sieveParamB R)⁻¹ ^ 3 := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hz, one_mul] at h1
  have hB : 0 ≤ (sieveParamB R)⁻¹ ^ 3 :=
    pow_nonneg (inv_nonneg.mpr (sieveParamB_pos_of_one_lt hR1).le) _
  have hY : 0 ≤ (sieveParamB R)⁻¹ ^ 3 * ((N : ℝ) / (N.totient : ℝ)) ^ 3 :=
    mul_nonneg hB (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
  have h2 := (abs_le.mp h1).2
  have h3 : c * ((sieveParamB R)⁻¹ ^ 3 * ((N : ℝ) / (N.totient : ℝ)) ^ 3) ≤
      |c| * ((sieveParamB R)⁻¹ ^ 3 * ((N : ℝ) / (N.totient : ℝ)) ^ 3) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hY
  nlinarith

lemma div_totient_le_two_pow {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (n.totient : ℝ) ≤ 2 ^ ArithmeticFunction.cardFactors n := by
  have hφ : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcard : n.primeFactors.card ≤ ArithmeticFunction.cardFactors n := by
    rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors]
    exact List.toFinset_card_le _
  have h1 : ∏ p ∈ n.primeFactors, p ≤ 2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_le_prod' fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h2 : n ≤ n.totient * 2 ^ n.primeFactors.card := by
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
      refine prod_pos fun p hp => ?_
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc n * ∏ p ∈ n.primeFactors, (p - 1)
        = n.totient * ∏ p ∈ n.primeFactors, p := (Nat.totient_mul_prod_primeFactors n).symm
      _ ≤ n.totient * (2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = n.totient * 2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  have h3 : n ≤ n.totient * 2 ^ ArithmeticFunction.cardFactors n :=
    h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hcard))
  rw [div_le_iff₀ hφ, mul_comm]
  exact_mod_cast h3

/-- The elementary growth conditions on `x` used in the sieve bound. -/
lemma eventually_growth (M : ℝ) : ∀ᶠ x in atTop,
    M * (30 * (1 + 5 * Real.log (Real.log x))) ^ 2 ≤ Real.log x ∧
      2 * (Real.log x) ^ 3 ≤ x ^ (3 / 5 : ℝ) ∧ 1 ≤ Real.log (Real.log x) := by
  set M' : ℝ := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos).def
    (show (0 : ℝ) < 1 / (32400 * M') by positivity)
  have h2 := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < 3 / 5 by norm_num)).def
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h3 : ∀ᶠ L in atTop, M * (30 * (1 + 5 * Real.log L)) ^ 2 ≤ L ∧ 1 ≤ Real.log L := by
    filter_upwards [h1, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with L h hL1 hlL
    have hL0 : 0 < L := by linarith
    rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hL0.le] at h
    refine ⟨?_, hlL⟩
    have h4 : (30 * (1 + 5 * Real.log L)) ^ 2 ≤ 32400 * (Real.log L) ^ 2 := by
      have h5 : 30 * (1 + 5 * Real.log L) ≤ 180 * Real.log L := by linarith
      have h6 := pow_le_pow_left₀ (by linarith) h5 2
      calc (30 * (1 + 5 * Real.log L)) ^ 2 ≤ (180 * Real.log L) ^ 2 := h6
        _ = 32400 * (Real.log L) ^ 2 := by ring
    calc M * (30 * (1 + 5 * Real.log L)) ^ 2
        ≤ M' * (30 * (1 + 5 * Real.log L)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ M' * (32400 * (Real.log L) ^ 2) := mul_le_mul_of_nonneg_left h4 hM'0.le
      _ ≤ M' * (32400 * (1 / (32400 * M') * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) hM'0.le
      _ = L := by field_simp
  filter_upwards [Real.tendsto_log_atTop.eventually h3, h2, eventually_gt_atTop (1 : ℝ)]
    with x hx h hx1
  refine ⟨hx.1, ?_, hx.2⟩
  have hL : 0 ≤ Real.log x := (Real.log_pos hx1).le
  rw [show (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ 3 by
      rw [← Real.rpow_natCast]; norm_num,
    Real.norm_of_nonneg (pow_nonneg hL 3),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
  linarith

/-- The integers counted after splitting off the small primes of each `n + h j`. -/
noncomputable def rough (b : ℝ → ℕ) (h D : Fin 3 → ℕ) (x : ℝ) : Finset ℕ :=
  open Classical in
  (prog b x).filter (fun n => ∀ j, D j ∣ n + h j ∧ ∀ p : ℕ, p.Prime → p ∣ (n + h j) / D j →
    x ^ (1 / 30 : ℝ) < (p : ℝ) ^ (ArithmeticFunction.cardFactors (D j) + 1))

lemma exists_card_rough_le (h : Fin 3 → ℕ) (hh : Pairwise (fun i j => h i ≠ h j))
    (b : ℝ → ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ x in atTop, ∀ D : Fin 3 → ℕ, (∀ j, 0 < D j) →
      (∀ j, (D j : ℝ) ≤ x ^ (1 / 30 : ℝ)) → (∀ j, (D j).Coprime (sieveParamW x)) →
      Pairwise (fun i j => (D i).Coprime (D j)) →
      ((rough b h D x).card : ℝ) ≤
        C₁ * 64 ^ ArithmeticFunction.cardFactors (∏ j, D j) *
          ((sieveParamB x)⁻¹ ^ 3 * x / ((sieveParamW x : ℝ) * ∏ j, (D j : ℝ))) := by
  classical
  obtain ⟨G, hG, hGc, hG0, hG1, hGb⟩ := exists_cutoff
  obtain ⟨K, hK, hKev⟩ := exists_lemma41_bound G hG hGc
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hKev
  set R₁ : ℝ := max R₀ 3 with hR₁
  set H : ℕ := 2 * (h 0 + h 1 + h 2) with hHdef
  have hhH : ∀ i j, h i + h j ≤ H := by
    intro i j
    have : ∀ i, h i ≤ h 0 + h 1 + h 2 := by
      intro i
      fin_cases i <;> simp <;> omega
    have hi := this i
    have hj := this j
    omega
  refine ⟨max 3 (27000 * K + 1), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  filter_upwards [eventually_growth (max 1 (Real.log R₁)),
    LevelSieve.eventually_param_bounds (show (0 : ℝ) < 1 / 10 by norm_num),
    LevelSieve.eventually_small_primes_dvd H, eventually_ge_atTop (3 : ℝ)]
    with x ⟨hgr1, hgr2, hgr3⟩ ⟨hWx, hWL, hBL⟩ hsmall hx3 D hDpos hDle hDW hDD
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := LevelSieve.one_le_log_of_three_le hx3
  have hL0 : 0 < Real.log x := by linarith
  set L := Real.log x with hLdef
  set W := sieveParamW x with hW
  set δ := ∏ j, D j with hδ
  set k := ArithmeticFunction.cardFactors δ with hk
  have hWpos : 0 < W := sieveParamW_pos x
  have hδpos : 0 < δ := prod_pos fun j _ => hDpos j
  have hδR : (∏ j, (D j : ℝ)) = (δ : ℝ) := by
    rw [hδ]
    push_cast
    rfl
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδpos
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hWpos
  have hδle : (δ : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
    rw [← hδR]
    refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => hDle j).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hWδ : (W : ℝ) * δ ≤ x ^ (1 / 5 : ℝ) := by
    refine (mul_le_mul hWx hδle (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)).trans
      (le_of_eq ?_)
    rw [← Real.rpow_add hx0]
    norm_num
  have hWδx : (W : ℝ) * δ ≤ x := by
    refine hWδ.trans ?_
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hBpos : 0 < sieveParamB x := sieveParamB_pos_of_one_lt hx1
  set Z : ℝ := (sieveParamB x)⁻¹ ^ 3 * x / ((W : ℝ) * δ) with hZ
  have hZ0 : 0 ≤ Z := div_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hBpos.le) _) hx0.le)
    (mul_nonneg hW0.le hδ0.le)
  have hBinv : L⁻¹ ^ 3 ≤ (sieveParamB x)⁻¹ ^ 3 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hL0.le) (inv_anti₀ hBpos hBL) 3
  have hXZ : x / ((W : ℝ) * δ) ≤ L ^ 3 * Z := by
    have h1 : 1 ≤ L ^ 3 * (sieveParamB x)⁻¹ ^ 3 := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hBinv (pow_nonneg hL0.le 3))
      rw [← mul_pow, mul_inv_cancel₀ hL0.ne', one_pow]
    have h2 : 0 ≤ x / ((W : ℝ) * δ) := div_nonneg hx0.le (mul_nonneg hW0.le hδ0.le)
    refine (le_mul_of_one_le_left h2 h1).trans (le_of_eq ?_)
    rw [hZ]
    ring
  have h64 : (1 : ℝ) ≤ 64 ^ k := one_le_pow₀ (by norm_num)
  have h64Z : 0 ≤ (64 : ℝ) ^ k * Z := mul_nonneg (by positivity) hZ0
  rw [hδR, mul_assoc]
  by_cases hbig : L ^ 3 ≤ 2 ^ k
  · -- many prime factors: the trivial bound suffices
    have hsub : rough b h D x ⊆ (prog b x).filter (fun n => ∀ j, D j ∣ n + h j) := by
      intro n hn
      obtain ⟨hp, hcond⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hp, fun j => (hcond j).1⟩
    have hcount := abs_card_prog_sub_le b hx1.le D h hDpos hDW hDD
    rw [hδR, ← hW] at hcount
    have h1 : ((rough b h D x).card : ℝ) ≤ x / ((W : ℝ) * δ) + 2 := by
      have h2 := (abs_le.mp hcount).2
      have h3 : ((rough b h D x).card : ℝ) ≤
          (((prog b x).filter (fun n => ∀ j, D j ∣ n + h j)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      linarith
    have h4 : 1 ≤ x / ((W : ℝ) * δ) := by
      rw [one_le_div (mul_pos hW0 hδ0)]
      exact hWδx
    have h5 : x / ((W : ℝ) * δ) ≤ 64 ^ k * Z := by
      refine hXZ.trans (mul_le_mul_of_nonneg_right (hbig.trans ?_) hZ0)
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    calc ((rough b h D x).card : ℝ) ≤ 3 * (64 ^ k * Z) := by linarith
      _ ≤ max 3 (27000 * K + 1) * (64 ^ k * Z) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h64Z
  · -- few prime factors: apply the sieve at level `R`
    have hk5 : (k : ℝ) ≤ 5 * Real.log L := by
      have h1 : Real.log (2 ^ k) < Real.log (L ^ 3) :=
        Real.log_lt_log (by positivity) (not_le.mp hbig)
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      have h2 := Real.log_two_gt_d9
      have h3 : (k : ℝ) * 0.69 ≤ k * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
      linarith
    set u : ℝ := 30 * ((k : ℝ) + 1) with hu
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hu30 : 30 ≤ u := by rw [hu]; linarith
    have hu0 : 0 < u := by linarith
    have huU : u ≤ 30 * (1 + 5 * Real.log L) := by rw [hu]; linarith
    have hu2 : max 1 (Real.log R₁) * u ^ 2 ≤ L :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le huU 2)
        (le_trans zero_le_one (le_max_left _ _))).trans hgr1
    have huL : u ^ 2 ≤ L :=
      (le_mul_of_one_le_left (sq_nonneg u) (le_max_left _ _)).trans hu2
    set R : ℝ := x ^ (1 / u) with hR
    have hR0 : 0 < R := Real.rpow_pos_of_pos hx0 _
    have hlogR : Real.log R = L / u := by
      rw [hR, Real.log_rpow hx0, ← hLdef]
      ring
    have hR1 : 1 < R := Real.one_lt_rpow hx1 (by positivity)
    have hR₁0 : 0 < R₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hRR : R₁ ≤ R := by
      rw [← Real.log_le_log_iff hR₁0 hR0, hlogR, le_div_iff₀ hu0]
      have h1 : Real.log R₁ * u ≤ max 1 (Real.log R₁) * u ^ 2 :=
        mul_le_mul (le_max_right _ _) (le_self_pow₀ (by linarith) two_ne_zero) hu0.le
          (le_trans zero_le_one (le_max_left _ _))
      exact h1.trans hu2
    have huR : u ≤ Real.log R := by
      rw [hlogR, le_div_iff₀ hu0, ← sq]
      exact huL
    have hRx : R ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
      rw [div_le_one hu0]
      linarith
    -- the modulus `N` with `W(R) N = W(x) δ`
    set WR := sieveParamW R with hWR
    have hWRpos : 0 < WR := sieveParamW_pos R
    have hWRdvd : WR ∣ W := by
      have h3R : (3 : ℝ) ≤ R := (le_max_right _ _).trans hRR
      have hlR : 1 ≤ Real.log R := LevelSieve.one_le_log_of_three_le h3R
      have hlRL : Real.log R ≤ L := Real.log_le_log hR0 hRx
      have h2 : Real.log (Real.log (Real.log R)) ≤ Real.log (Real.log (Real.log x)) := by
        have h3 : Real.log (Real.log R) ≤ Real.log (Real.log x) :=
          Real.log_le_log (by linarith) hlRL
        have h4 : 1 ≤ Real.log R / 1 := by simpa using hlR
        have h5 : 0 < Real.log (Real.log R) := by
          have h6 : u ≤ Real.log R := huR
          exact Real.log_pos (by linarith)
        exact Real.log_le_log h5 h3
      have hfl : ⌊Real.log (Real.log (Real.log R))⌋₊ ≤ ⌊Real.log (Real.log (Real.log x))⌋₊ :=
        Nat.floor_le_floor h2
      rw [hWR, hW]
      unfold sieveParamW
      refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
      obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_Icc.mp hpI
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, hp2.trans hfl⟩, hpr⟩
    set N : ℕ := δ * (W / WR) with hN
    have hWRN : WR * N = W * δ := by
      rw [hN, mul_left_comm, Nat.mul_div_cancel' hWRdvd, mul_comm]
    have hWq : 0 < W / WR := Nat.div_pos (Nat.le_of_dvd hWpos hWRdvd) hWRpos
    have hNpos : 0 < N := Nat.mul_pos hδpos hWq
    have hδW : δ.Coprime W := Nat.Coprime.prod_left fun j _ => hDW j
    have hWsq : Squarefree W := sieveParamW_squarefree x
    have hNWR : N.Coprime WR := by
      refine Nat.Coprime.mul_left (Nat.Coprime.of_dvd_right hWRdvd hδW) ?_
      have h1 : Squarefree (WR * (W / WR)) := by rwa [Nat.mul_div_cancel' hWRdvd]
      exact (Nat.coprime_of_squarefree_mul h1).symm
    have hNle : (N : ℝ) ≤ x := by
      have h1 : N ≤ W * δ := by
        rw [← hWRN]
        exact Nat.le_mul_of_pos_left N hWRpos
      have h2 : (N : ℝ) ≤ (W : ℝ) * δ := by exact_mod_cast h1
      exact h2.trans hWδx
    have hlogN : Real.log (N : ℝ) ≤ (Real.log R) ^ 2 := by
      have h1 : Real.log (N : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hNpos) hNle
      have h2 : L = u * Real.log R := by
        rw [hlogR]
        field_simp
      have h3 : u * Real.log R ≤ Real.log R * Real.log R :=
        mul_le_mul_of_nonneg_right huR (Real.log_pos hR1).le
      rw [sq]
      linarith
    have hsieve := hR₀ R ((le_max_left _ _).trans hRR) N hNpos hNWR hlogN
    -- compare the normalizations at `R` and at `x`
    have hnorm : (sieveParamB R)⁻¹ * ((N : ℝ) / (N.totient : ℝ)) =
        (sieveParamB x)⁻¹ * ((δ : ℝ) / (δ.totient : ℝ)) * u := by
      have hφ : WR.totient * N.totient = W.totient * δ.totient := by
        rw [← Nat.totient_mul hNWR.symm, hWRN, Nat.totient_mul hδW.symm]
      have hφR : (WR.totient : ℝ) * N.totient = W.totient * δ.totient := by exact_mod_cast hφ
      have hPR : (WR : ℝ) * N = W * δ := by exact_mod_cast hWRN
      have p1 : (0 : ℝ) < WR := by exact_mod_cast hWRpos
      have p2 : (0 : ℝ) < WR.totient := by exact_mod_cast Nat.totient_pos.mpr hWRpos
      have p3 : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hNpos
      have p4 : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hWpos
      have p5 : (0 : ℝ) < δ.totient := by exact_mod_cast Nat.totient_pos.mpr hδpos
      unfold sieveParamB
      rw [← hWR, ← hW, hlogR, ← hLdef]
      calc ((WR.totient : ℝ) / WR * (L / u))⁻¹ * ((N : ℝ) / N.totient)
          = ((WR : ℝ) * N) * u / (((WR.totient : ℝ) * N.totient) * L) := by
            field_simp
        _ = ((W : ℝ) * δ) * u / (((W.totient : ℝ) * δ.totient) * L) := by rw [hPR, hφR]
        _ = ((W.totient : ℝ) / W * L)⁻¹ * ((δ : ℝ) / δ.totient) * u := by
            field_simp
    have hbound : lemma41Sum false (fun _ : Fin 3 => G) (fun _ => G) N R ≤
        27000 * K * (64 ^ k * (sieveParamB x)⁻¹ ^ 3) := by
      refine hsieve.trans ?_
      rw [mul_assoc, ← mul_pow, hnorm, mul_pow, mul_pow]
      have h1 : ((δ : ℝ) / δ.totient) ^ 3 ≤ 8 ^ k := by
        refine (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_totient_le_two_pow hδpos.ne') 3).trans (le_of_eq ?_)
        rw [← hk, ← pow_mul, mul_comm, pow_mul]
        norm_num
      have h2 : u ^ 3 ≤ 27000 * 8 ^ k := by
        have h3 : (k : ℝ) + 1 ≤ 2 ^ k := by
          exact_mod_cast Nat.lt_two_pow_self (n := k)
        have h4 := pow_le_pow_left₀ (by linarith) h3 3
        have h5 : ((2 : ℝ) ^ k) ^ 3 = 8 ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [hu, mul_pow, ← h5]
        refine le_trans (le_of_eq (by norm_num)) (mul_le_mul_of_nonneg_left h4 (by norm_num))
      have hb0 : 0 ≤ (sieveParamB x)⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hBpos.le) _
      have h6 : ((δ : ℝ) / δ.totient) ^ 3 * u ^ 3 ≤ 8 ^ k * (27000 * 8 ^ k) :=
        mul_le_mul h1 h2 (pow_nonneg hu0.le _) (by positivity)
      have h7 : (8 : ℝ) ^ k * (27000 * 8 ^ k) = 27000 * 64 ^ k := by
        rw [show (64 : ℝ) = 8 * 8 by norm_num, mul_pow]
        ring
      rw [h7] at h6
      calc K * ((sieveParamB x)⁻¹ ^ 3 * ((δ : ℝ) / δ.totient) ^ 3 * u ^ 3)
          = (K * (sieveParamB x)⁻¹ ^ 3) * (((δ : ℝ) / δ.totient) ^ 3 * u ^ 3) := by ring
        _ ≤ (K * (sieveParamB x)⁻¹ ^ 3) * (27000 * 64 ^ k) :=
            mul_le_mul_of_nonneg_left h6 (mul_nonneg hK.le hb0)
        _ = 27000 * K * (64 ^ k * (sieveParamB x)⁻¹ ^ 3) := by ring
    -- the sifted set contains the rough one
    have hsub : rough b h D x ⊆ sifted b h D x R := by
      intro n hn
      obtain ⟨hp, hcond⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hp, fun j => ⟨(hcond j).1, fun p hpr hpd => ?_⟩⟩
      have h1 := (hcond j).2 p hpr hpd
      set kj := ArithmeticFunction.cardFactors (D j) with hkj
      have hkjk : kj ≤ k := by
        have hdvd : D j ∣ δ := dvd_prod_of_mem D (mem_univ j)
        obtain ⟨c, hc⟩ := hdvd
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hc
          exact hδpos.ne' hc
        rw [hk, hc, ArithmeticFunction.cardFactors_mul (hDpos j).ne' hc0]
        exact Nat.le_add_right _ _
      have h2 : R ^ (kj + 1) ≤ x ^ (1 / 30 : ℝ) := by
        refine (pow_le_pow_right₀ hR1.le (Nat.succ_le_succ hkjk)).trans (le_of_eq ?_)
        rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        congr 1
        rw [hu]
        push_cast
        field_simp
      have h3 := h2.trans_lt h1
      exact (lt_of_pow_lt_pow_left₀ _ (Nat.cast_nonneg p) h3).le
    have hcard := card_sifted_le b h D (R := R) hx1.le hR1 G hG0 hG1 hGb N hWRN hsmall hh hhH
      hDpos hDW hDD
    rw [hδR, ← hW] at hcard
    have herr : 2 * R ^ 6 ≤ Z := by
      have h1 : R ^ 6 ≤ x ^ (1 / 5 : ℝ) := by
        rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
        rw [one_div_mul_eq_div, div_le_iff₀ hu0]
        push_cast
        linarith
      have h2 : L⁻¹ ^ 3 * x / x ^ (1 / 5 : ℝ) ≤ Z :=
        div_le_div₀ (mul_nonneg (pow_nonneg (inv_nonneg.mpr hBpos.le) _) hx0.le)
          (mul_le_mul_of_nonneg_right hBinv hx0.le) (mul_pos hW0 hδ0) hWδ
      have h3 : 2 * x ^ (1 / 5 : ℝ) ≤ L⁻¹ ^ 3 * x / x ^ (1 / 5 : ℝ) := by
        have h4 : x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ) * x ^ (3 / 5 : ℝ) = x := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          norm_num
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hx0 _), inv_pow, inv_mul_eq_div,
          le_div_iff₀ (pow_pos hL0 3)]
        calc 2 * x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ) * L ^ 3
            = x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ) * (2 * L ^ 3) := by ring
          _ ≤ x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ) * x ^ (3 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_left hgr2
                (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _))
          _ = x := h4
      linarith
    have hX0 : 0 ≤ x / ((W : ℝ) * δ) := div_nonneg hx0.le (mul_nonneg hW0.le hδ0.le)
    have hmain : x / ((W : ℝ) * δ) * lemma41Sum false (fun _ : Fin 3 => G) (fun _ => G) N R ≤
        27000 * K * (64 ^ k * Z) := by
      refine (mul_le_mul_of_nonneg_left hbound hX0).trans (le_of_eq ?_)
      rw [hZ]
      ring
    have hZ64 : Z ≤ 64 ^ k * Z := le_mul_of_one_le_left hZ0 h64
    calc ((rough b h D x).card : ℝ) ≤ ((sifted b h D x R).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ (27000 * K + 1) * (64 ^ k * Z) := by linarith
      _ ≤ max 3 (27000 * K + 1) * (64 ^ k * Z) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h64Z

/-! ### 8. The main estimate -/

/-- The weight of one shift is controlled by the weight of its small part. -/
lemma weight_le {σ x : ℝ} (hσ : 0 ≤ σ) (hx : 1 < x) {d m' : ℕ} (hm0 : d * m' ≠ 0)
    (hm : ((d * m' : ℕ) : ℝ) ≤ x ^ 2)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ m' →
      x ^ (1 / 30 : ℝ) < (p : ℝ) ^ (ArithmeticFunction.cardFactors d + 1)) :
    4 ^ (d * m').primeFactors.card * gW σ x (d * m') ≤
      4 ^ 60 * (4 ^ 61) ^ ArithmeticFunction.cardFactors d * gW σ x d := by
  have hx0 : 0 < x := by linarith
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hm0
  have hm'0 : m' ≠ 0 := right_ne_zero_of_mul hm0
  set k := ArithmeticFunction.cardFactors d with hk
  have h1 : (d * m').primeFactors.card ≤ d.primeFactors.card + m'.primeFactors.card := by
    rw [Nat.primeFactors_mul hd0 hm'0]
    exact card_union_le _ _
  have h2 : d.primeFactors.card ≤ k := by
    rw [hk, ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors]
    exact List.toFinset_card_le _
  have h3 : m'.primeFactors.card ≤ 60 * (k + 1) := by
    set w := m'.primeFactors.card with hw
    have hprod : (∏ p ∈ m'.primeFactors, (p : ℝ)) ≤ x ^ 2 := by
      have h4 : ∏ p ∈ m'.primeFactors, p ≤ d * m' :=
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) (Nat.prod_primeFactors_dvd m')).trans
          (Nat.le_mul_of_pos_left m' (Nat.pos_of_ne_zero hd0))
      have h5 : (∏ p ∈ m'.primeFactors, (p : ℝ)) ≤ ((d * m' : ℕ) : ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr h4
      exact h5.trans hm
    have h6 : (x ^ (1 / 30 : ℝ)) ^ w ≤ (∏ p ∈ m'.primeFactors, (p : ℝ)) ^ (k + 1) := by
      rw [← prod_pow, hw, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hx0.le _) fun p hp => ?_
      exact (hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le
    have h7 : (x ^ (1 / 30 : ℝ)) ^ w ≤ (x ^ 2) ^ (k + 1) :=
      h6.trans (pow_le_pow_left₀ (prod_nonneg fun _ _ => Nat.cast_nonneg _) hprod _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← pow_mul, ← Real.rpow_natCast x,
      Real.rpow_le_rpow_left_iff hx] at h7
    have h8 : (w : ℝ) ≤ 60 * ((k : ℝ) + 1) := by
      push_cast at h7
      linarith
    exact_mod_cast h8
  have h4 : (d * m').primeFactors.card ≤ k + 60 * (k + 1) := h1.trans (Nat.add_le_add h2 h3)
  have h5 : (4 : ℝ) ^ (d * m').primeFactors.card ≤ 4 ^ 60 * (4 ^ 61) ^ k := by
    refine (pow_le_pow_right₀ (by norm_num) h4).trans (le_of_eq ?_)
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  exact mul_le_mul h5 (gW_le_of_dvd hσ hx (dvd_mul_right d m') hm0)
    (gW_nonneg hσ hx _) (mul_nonneg (by positivity) (pow_nonneg (by positivity) _))

lemma exists_main_bound (h : Fin 3 → ℕ) (hh : Pairwise (fun i j => h i ≠ h j))
    (b : ℝ → ℕ) (hb : ∀ x j, (b x + h j).Coprime (sieveParamW x)) :
    ∃ K : ℝ, 0 < K ∧ ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 30 → ∀ᶠ x in atTop,
      ∀ σ : Fin 3 → ℝ, (∀ j, 1 ≤ σ j) →
        ∑ n ∈ (prog b x).filter (fun n => (Nat.minFac (n + h 0) : ℝ) ≤ x ^ ε),
            ∏ j, (4 ^ (n + h j).primeFactors.card * gW (σ j) x (n + h j)) ≤
          K * ε * (∏ j, σ j ^ A) *
            ((sieveParamB x)⁻¹ ^ 3 * x / (sieveParamW x : ℝ)) := by
  classical
  obtain ⟨C₁, hC₁, hcard⟩ := exists_card_rough_le h hh b
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 ^ 61 * 64 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  set E : ℝ := Real.exp (40 * C) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set a : ℕ := ⌈40 * C⌉₊ with ha
  set c4 : ℝ := 4 ^ 60 with hc4
  have hc40 : 0 < c4 := by rw [hc4]; positivity
  set H : ℕ := ⌈2 * C⌉₊ + (h 0 + h 1 + h 2) with hH
  refine ⟨C₁ * c4 ^ 3 * (10 * C) * E ^ 3,
    mul_pos (mul_pos (mul_pos hC₁ (pow_pos hc40 _)) (mul_pos (by norm_num) hC0))
      (pow_pos hE0 _), a + 1, fun ε hε hε30 => ?_⟩
  have htend : Tendsto (fun x : ℝ => x ^ ε) atTop atTop := tendsto_rpow_atTop hε
  filter_upwards [hcard, LevelSieve.eventually_small_primes_dvd H,
    eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (((h 0 + h 1 + h 2 : ℕ)) : ℝ),
    htend.eventually_ge_atTop (2 : ℝ)] with x hcardx hsmall hx3 hxh _ σ hσ
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  set W := sieveParamW x with hW
  set y : ℝ := x ^ (1 / 30 : ℝ) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hx1.le (by norm_num)
  have hy0 : 0 ≤ y := by linarith
  set Y : ℕ := ⌊y⌋₊ with hY
  have hYx : (Y : ℝ) ≤ x := by
    refine (Nat.floor_le hy0).trans ?_
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hW2C : ∀ p : ℕ, p.Prime → p.Coprime W → 2 * C ≤ (p : ℝ) := by
    intro p hp hcop
    have h1 : ¬ p ≤ H := fun hle => (hp.coprime_iff_not_dvd.mp hcop) (hsmall p hp hle)
    have h2 : ⌈2 * C⌉₊ ≤ p := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have hhle : ∀ j, h j ≤ h 0 + h 1 + h 2 := by
    intro j
    fin_cases j <;> simp <;> omega
  set S := (prog b x).filter (fun n => (Nat.minFac (n + h 0) : ℝ) ≤ x ^ ε) with hS
  set 𝒟 := (Fintype.piFinset (fun _ : Fin 3 => Icc 1 Y)).filter (fun D =>
    (∀ j, (D j).Coprime W) ∧ Pairwise (fun i j => (D i).Coprime (D j)) ∧
      ∃ q : ℕ, q.Prime ∧ q ∣ D 0 ∧ (q : ℝ) ≤ x ^ ε) with h𝒟
  set w : (Fin 3 → ℕ) → ℝ := fun D =>
    ∏ j, (c4 * (4 ^ 61) ^ ArithmeticFunction.cardFactors (D j) * gW (σ j) x (D j)) with hw
  have hσ0 : ∀ j, 0 ≤ σ j := fun j => le_trans zero_le_one (hσ j)
  have hw0 : ∀ D, 0 ≤ w D := fun D => prod_nonneg fun j _ =>
    mul_nonneg (mul_nonneg hc40.le (pow_nonneg (by positivity) _)) (gW_nonneg (hσ0 j) hx1 _)
  -- every `n` is counted by some `D`
  have hcover : ∀ n ∈ S, ∏ j, (4 ^ (n + h j).primeFactors.card * gW (σ j) x (n + h j)) ≤
      ∑ D ∈ 𝒟, if n ∈ rough b h D x then w D else 0 := by
    intro n hn
    obtain ⟨hnprog, hmin⟩ := mem_filter.mp hn
    have hnI := mem_Icc.mp (mem_filter.mp hnprog).1
    have hnmod := (mem_filter.mp hnprog).2
    have hnx : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hnI.1)
    have hn2x : (n : ℝ) ≤ 2 * x :=
      (show (n : ℝ) ≤ ((⌊2 * x⌋₊ : ℕ) : ℝ) by exact_mod_cast hnI.2).trans
        (Nat.floor_le (by linarith))
    have hn1 : 1 < n := by
      have : (1 : ℝ) < n := lt_of_lt_of_le hx1 hnx
      exact_mod_cast this
    have hm0 : ∀ j, n + h j ≠ 0 := fun j => by omega
    have hmle : ∀ j, ((n + h j : ℕ) : ℝ) ≤ x ^ 2 := by
      intro j
      have h1 : (h j : ℝ) ≤ x := le_trans (by exact_mod_cast hhle j) hxh
      have h2 : 3 * x ≤ x ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hx3 hx0.le
      push_cast
      linarith
    have hmW : ∀ j, (n + h j).Coprime W := by
      intro j
      have hmod : n ≡ b x [MOD W] := hnmod
      have := (Nat.ModEq.add_right (h j) hmod).gcd_eq
      have hc := hb x j
      rw [Nat.coprime_iff_gcd_eq_one, ← hW] at hc
      rw [Nat.coprime_iff_gcd_eq_one, this, hc]
    choose D m' hsplit hDle hlarge hsmallq using fun j => exists_split (hm0 j) hy1
    have hDdvd : ∀ j, D j ∣ n + h j := fun j => ⟨m' j, hsplit j⟩
    have hm'dvd : ∀ j, m' j ∣ n + h j := fun j => ⟨D j, by rw [mul_comm]; exact hsplit j⟩
    have hDpos : ∀ j, 0 < D j := fun j =>
      Nat.pos_of_dvd_of_pos (hDdvd j) (Nat.pos_of_ne_zero (hm0 j))
    have hquot : ∀ j, (n + h j) / D j = m' j := by
      intro j
      conv_lhs => rw [hsplit j]
      exact Nat.mul_div_cancel_left _ (hDpos j)
    have hDW : ∀ j, (D j).Coprime W := fun j => Nat.Coprime.of_dvd_left (hDdvd j) (hmW j)
    have hDD : Pairwise (fun i j => (D i).Coprime (D j)) := by
      intro i j hij
      refine Nat.coprime_of_dvd fun p hp hpi hpj => ?_
      have d1 := hpi.trans (hDdvd i)
      have d2 := hpj.trans (hDdvd j)
      have hpH : p ≤ H := by
        have h1 := LevelSieve.le_add_of_dvd_add d1 d2 (hh hij)
        have h2 : h i + h j ≤ h 0 + h 1 + h 2 := by
          have : ∀ i j : Fin 3, i ≠ j → h i + h j ≤ h 0 + h 1 + h 2 := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
          exact this i j hij
        omega
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpi, hsmall p hp hpH⟩ (hDW i)
    have hq : ∃ q : ℕ, q.Prime ∧ q ∣ D 0 ∧ (q : ℝ) ≤ x ^ ε := by
      have hm1 : n + h 0 ≠ 1 := by omega
      set p₀ := Nat.minFac (n + h 0) with hp₀
      have hp₀pr : p₀.Prime := Nat.minFac_prime hm1
      have hp₀dvd : p₀ ∣ D 0 * m' 0 := by
        rw [← hsplit 0]
        exact Nat.minFac_dvd _
      rcases (Nat.Prime.dvd_mul hp₀pr).mp hp₀dvd with h1 | h1
      · exact ⟨p₀, hp₀pr, h1, hmin⟩
      · by_cases hD1 : D 0 = 1
        · exfalso
          have h2 := hlarge 0 p₀ hp₀pr h1
          rw [hD1, ArithmeticFunction.cardFactors_one, zero_add, pow_one] at h2
          have h3 : x ^ ε ≤ y := Real.rpow_le_rpow_of_exponent_le hx1.le hε30.le
          linarith
        · obtain ⟨q, hqpr, hqd⟩ := Nat.exists_prime_and_dvd hD1
          refine ⟨q, hqpr, hqd, le_trans ?_ hmin⟩
          exact_mod_cast hsmallq 0 p₀ hp₀pr h1 q hqpr hqd
    have hD𝒟 : D ∈ 𝒟 := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, hDW, hDD, hq⟩
      exact mem_Icc.mpr ⟨hDpos j, Nat.le_floor (hDle j)⟩
    have hnrough : n ∈ rough b h D x := by
      refine mem_filter.mpr ⟨hnprog, fun j => ⟨hDdvd j, fun p hp hpd => ?_⟩⟩
      rw [hquot j] at hpd
      exact hlarge j p hp hpd
    have hle : ∏ j, (4 ^ (n + h j).primeFactors.card * gW (σ j) x (n + h j)) ≤ w D := by
      refine prod_le_prod₀
        (fun j _ => mul_nonneg (by positivity) (gW_nonneg (hσ0 j) hx1 _)) fun j _ => ?_
      have hm0' : D j * m' j ≠ 0 := by
        rw [← hsplit j]
        exact hm0 j
      have hmle' : ((D j * m' j : ℕ) : ℝ) ≤ x ^ 2 := by
        rw [← hsplit j]
        exact hmle j
      have := weight_le (hσ0 j) hx1 hm0' hmle' (hlarge j)
      rwa [← hsplit j] at this
    refine hle.trans (le_trans (le_of_eq (if_pos hnrough).symm)
      (single_le_sum (f := fun D => if n ∈ rough b h D x then w D else 0)
        (fun D' _ => ?_) hD𝒟))
    split_ifs
    exacts [hw0 _, le_rfl]
  set Z : ℝ := (sieveParamB x)⁻¹ ^ 3 * x / (W : ℝ) with hZ
  have hBpos : 0 < sieveParamB x := sieveParamB_pos_of_one_lt hx1
  have hZ0 : 0 ≤ Z :=
    div_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hBpos.le) _) hx0.le) (Nat.cast_nonneg _)
  -- the contribution of a single `D`
  have hsingle : ∀ D ∈ 𝒟, ∑ n ∈ S, (if n ∈ rough b h D x then w D else 0) ≤
      (C₁ * c4 ^ 3 * Z) * ∏ j, rk C (σ j) x W (D j) := by
    intro D hD
    obtain ⟨hDI, hDW, hDD, _⟩ := mem_filter.mp hD
    have hDI' := fun j => mem_Icc.mp (Fintype.mem_piFinset.mp hDI j)
    have hDpos : ∀ j, 0 < D j := fun j => (hDI' j).1
    have hDle : ∀ j, (D j : ℝ) ≤ y := fun j =>
      (show (D j : ℝ) ≤ (Y : ℝ) by exact_mod_cast (hDI' j).2).trans (Nat.floor_le hy0)
    have h1 : ∑ n ∈ S, (if n ∈ rough b h D x then w D else 0) ≤
        ((rough b h D x).card : ℝ) * w D := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hw0 D)
      exact_mod_cast card_le_card (fun n hn => (mem_filter.mp hn).2)
    have h2 := hcardx D hDpos hDle hDW hDD
    refine h1.trans ((mul_le_mul_of_nonneg_right h2 (hw0 D)).trans (le_of_eq ?_))
    have hΩ : ArithmeticFunction.cardFactors (∏ j, D j) =
        ∑ j, ArithmeticFunction.cardFactors (D j) := by
      rw [Fin.prod_univ_three, Fin.sum_univ_three,
        ArithmeticFunction.cardFactors_mul (mul_ne_zero (hDpos 0).ne' (hDpos 1).ne')
          (hDpos 2).ne',
        ArithmeticFunction.cardFactors_mul (hDpos 0).ne' (hDpos 1).ne']
    have hrk : ∀ j, rk C (σ j) x W (D j) =
        C ^ ArithmeticFunction.cardFactors (D j) * gW (σ j) x (D j) / (D j : ℝ) := fun j =>
      if_pos (hDW j)
    rw [hΩ, ← prod_pow_eq_pow_sum, prod_congr rfl fun j _ => hrk j, hw, hZ]
    simp only [Fin.prod_univ_three]
    rw [hC]
    simp only [mul_pow]
    ring
  set T : Fin 3 → Finset ℕ := fun j =>
    if j = 0 then (Icc 1 Y).filter (fun d => ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ (q : ℝ) ≤ x ^ ε)
    else Icc 1 Y with hT
  have hrk0 : ∀ j d, 0 ≤ rk C (σ j) x W d := fun j d => rk_nonneg hC0.le (hσ0 j) hx1 _ _
  have hsum𝒟 : ∑ D ∈ 𝒟, ∏ j, rk C (σ j) x W (D j) ≤ ∏ j, ∑ d ∈ T j, rk C (σ j) x W d := by
    rw [prod_univ_sum]
    refine sum_le_sum_of_subset_of_nonneg (fun D hD => ?_)
      fun D _ _ => prod_nonneg fun j _ => hrk0 j _
    obtain ⟨hDI, _, _, hq⟩ := mem_filter.mp hD
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have hj := Fintype.mem_piFinset.mp hDI j
    simp only [hT]
    split_ifs with h0
    · subst h0
      exact mem_filter.mpr ⟨hj, hq⟩
    · exact hj
  have hfull : ∀ j, ∑ d ∈ Icc 1 Y, rk C (σ j) x W d ≤ E * σ j ^ a := fun j =>
    sum_rk_le hC0.le (hσ j) hx1 hW2C hYx
  have hfull0 : ∀ j, 0 ≤ ∑ d ∈ Icc 1 Y, rk C (σ j) x W d := fun j =>
    sum_nonneg fun d _ => hrk0 j d
  have hprodle : ∏ j, ∑ d ∈ T j, rk C (σ j) x W d ≤
      (10 * C) * E ^ 3 * ε * ∏ j, σ j ^ (a + 1) := by
    have h0 : ∑ d ∈ T 0, rk C (σ 0) x W d ≤ 10 * C * σ 0 * ε * (E * σ 0 ^ a) := by
      have h1 := sum_rk_small_le (C := C) (σ := σ 0) (x := x) (ε := ε) hC0.le (hσ0 0) hx1 hε.le
        hW2C Y
      have h2 : T 0 = (Icc 1 Y).filter
          (fun d => ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ (q : ℝ) ≤ x ^ ε) := if_pos rfl
      rw [h2]
      exact h1.trans (mul_le_mul_of_nonneg_left (hfull 0)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0.le) (hσ0 0)) hε.le))
    have h1 : T 1 = Icc 1 Y := if_neg (by decide)
    have h2 : T 2 = Icc 1 Y := if_neg (by decide)
    have hbig0 : 0 ≤ 10 * C * σ 0 * ε * (E * σ 0 ^ a) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0.le) (hσ0 0)) hε.le)
        (mul_nonneg hE0.le (pow_nonneg (hσ0 0) _))
    have hEσ : ∀ j, 0 ≤ E * σ j ^ a := fun j => mul_nonneg hE0.le (pow_nonneg (hσ0 j) _)
    rw [Fin.prod_univ_three, h1, h2]
    have h3 : (∑ d ∈ T 0, rk C (σ 0) x W d) * (∑ d ∈ Icc 1 Y, rk C (σ 1) x W d) *
        (∑ d ∈ Icc 1 Y, rk C (σ 2) x W d) ≤
        (10 * C * σ 0 * ε * (E * σ 0 ^ a)) * (E * σ 1 ^ a) * (E * σ 2 ^ a) :=
      mul_le_mul (mul_le_mul h0 (hfull 1) (hfull0 1) hbig0) (hfull 2) (hfull0 2)
        (mul_nonneg hbig0 (hEσ 1))
    refine h3.trans ?_
    have h4 : ∀ j, σ j ^ a ≤ σ j ^ (a + 1) := fun j => pow_le_pow_right₀ (hσ j) (Nat.le_succ a)
    have h5 : (10 * C * σ 0 * ε * (E * σ 0 ^ a)) * (E * σ 1 ^ a) * (E * σ 2 ^ a) =
        (10 * C) * E ^ 3 * ε * (σ 0 ^ (a + 1) * σ 1 ^ a * σ 2 ^ a) := by
      rw [pow_succ (σ 0)]
      ring
    rw [h5, Fin.prod_univ_three]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0.le) (pow_nonneg hE0.le _)) hε.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h4 1) (pow_nonneg (hσ0 0) _)) (h4 2)
      (pow_nonneg (hσ0 2) _)
      (mul_nonneg (pow_nonneg (hσ0 0) _) (pow_nonneg (hσ0 1) _))
  have hK0 : 0 ≤ C₁ * c4 ^ 3 * Z := mul_nonneg (mul_nonneg hC₁.le (pow_nonneg hc40.le _)) hZ0
  calc ∑ n ∈ S, ∏ j, (4 ^ (n + h j).primeFactors.card * gW (σ j) x (n + h j))
      ≤ ∑ n ∈ S, ∑ D ∈ 𝒟, (if n ∈ rough b h D x then w D else 0) := sum_le_sum hcover
    _ = ∑ D ∈ 𝒟, ∑ n ∈ S, (if n ∈ rough b h D x then w D else 0) := sum_comm
    _ ≤ ∑ D ∈ 𝒟, (C₁ * c4 ^ 3 * Z) * ∏ j, rk C (σ j) x W (D j) := sum_le_sum hsingle
    _ = (C₁ * c4 ^ 3 * Z) * ∑ D ∈ 𝒟, ∏ j, rk C (σ j) x W (D j) := (mul_sum _ _ _).symm
    _ ≤ (C₁ * c4 ^ 3 * Z) * ((10 * C) * E ^ 3 * ε * ∏ j, σ j ^ (a + 1)) :=
        mul_le_mul_of_nonneg_left (hsum𝒟.trans hprodle) hK0
    _ = C₁ * c4 ^ 3 * (10 * C) * E ^ 3 * ε * (∏ j, σ j ^ (a + 1)) * Z := by ring

end AlmostPrimalityProof

open AlmostPrimalityProof

/-! ### 9. Proposition 4.2 -/

/-- **Polymath8b Proposition 4.2, (49)**: almost primality. -/
theorem almostPrimality : AlmostPrimality := by
  classical
  intro h₀ h₁ h₂ h01 h02 h12 _ b hb F₀ G₀ F₁ G₁ F₂ G₂ hF₀ hG₀ hF₁ hG₁ hF₂ hG₂
  set h : Fin 3 → ℕ := ![h₀, h₁, h₂] with hh
  set F : Fin 3 → ℝ → ℝ := ![F₀, F₁, F₂] with hF
  set G : Fin 3 → ℝ → ℝ := ![G₀, G₁, G₂] with hG
  have hhne : Pairwise (fun i j => h i ≠ h j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hh] at hij ⊢ <;> omega
  have hbh : ∀ x j, (b x + h j).Coprime (sieveParamW x) := by
    intro x j
    obtain ⟨c0, c1, c2⟩ := hb x
    fin_cases j
    exacts [c0, c1, c2]
  have hdens : ∀ j : Fin 3, ∃ φ : ℝ → ℝ, (∀ ξ, 0 ≤ φ ξ) ∧
      (∀ A : ℕ, Integrable (fun ξ => (1 + |ξ|) ^ A * φ ξ)) ∧ Integrable φ ∧
      ∀ x : ℝ, 1 < x → ∀ m : ℕ, m ≠ 0 → |pairWeight (F j) (G j) x m| ≤
        4 ^ m.primeFactors.card * ∫ ξ : ℝ, gW (1 + |ξ|) x m * φ ξ := by
    intro j
    fin_cases j
    exacts [exists_density hF₀ hG₀, exists_density hF₁ hG₁, exists_density hF₂ hG₂]
  choose φ hφ0 hφmom hφint hφbound using hdens
  obtain ⟨K, hK, A, hmain⟩ := exists_main_bound h hhne b hbh
  set I : ℝ := ∏ j, ∫ ξ : ℝ, (1 + |ξ|) ^ A * φ j ξ with hI
  refine ⟨K * I, 1 / 30, by norm_num, fun ε hε hε30 => ?_⟩
  filter_upwards [hmain ε hε hε30, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  set Z : ℝ := (sieveParamB x)⁻¹ ^ 3 * x / (sieveParamW x : ℝ) with hZ
  have hZ' : (sieveParamB x) ^ (-(3 : ℤ)) * x / (sieveParamW x : ℝ) = Z := by
    rw [hZ, show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  rw [hZ']
  set S := (prog b x).filter (fun n => (Nat.minFac (n + h 0) : ℝ) ≤ x ^ ε) with hS
  have hsum : progSum b x (fun n =>
        if (Nat.minFac (n + h₀) : ℝ) ≤ x ^ ε then
          |pairWeight F₀ G₀ x (n + h₀) *
            (pairWeight F₁ G₁ x (n + h₁) * pairWeight F₂ G₂ x (n + h₂))|
        else 0) = ∑ n ∈ S, ∏ j, |pairWeight (F j) (G j) x (n + h j)| := by
    rw [hS, sum_filter]
    unfold progSum prog
    refine sum_congr rfl fun n _ => ?_
    have h0 : h 0 = h₀ := rfl
    rw [h0]
    refine if_congr Iff.rfl ?_ rfl
    rw [Fin.prod_univ_three, abs_mul, abs_mul, ← mul_assoc]
    rfl
  rw [hsum]
  set u : ℕ → (j : Fin 3) → ℝ → ℝ := fun n j ξ =>
    4 ^ (n + h j).primeFactors.card * (gW (1 + |ξ|) x (n + h j) * φ j ξ) with hu
  have huint : ∀ n j, Integrable (u n j) := fun n j =>
    (integrable_gW_mul (hφint j) (hφ0 j) hx1 _).const_mul _
  have hprodint : ∀ n, Integrable (fun v : Fin 3 → ℝ => ∏ j, u n j (v j)) := fun n =>
    Integrable.fintype_prod fun j => huint n j
  have h1 : ∀ n ∈ S, ∏ j, |pairWeight (F j) (G j) x (n + h j)| ≤
      ∫ v : Fin 3 → ℝ, ∏ j, u n j (v j) := by
    intro n hn
    have hn0 : n ≠ 0 := by
      have hnI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
      have : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (by linarith)
      omega
    rw [integral_fintype_prod_volume_eq_prod (fun j => u n j)]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    have := hφbound j x hx1 (n + h j) (by omega)
    refine this.trans (le_of_eq ?_)
    rw [hu]
    exact (integral_const_mul _ _).symm
  set v0 : (j : Fin 3) → ℝ → ℝ := fun j ξ => (1 + |ξ|) ^ A * φ j ξ with hv0
  have h2 : ∀ v : Fin 3 → ℝ, ∑ n ∈ S, ∏ j, u n j (v j) ≤ (K * ε * Z) * ∏ j, v0 j (v j) := by
    intro v
    have h3 := hx (fun j => 1 + |v j|) (fun j => by
      have := abs_nonneg (v j)
      linarith)
    have h4 : ∀ n, ∏ j, u n j (v j) =
        (∏ j, (4 ^ (n + h j).primeFactors.card * gW (1 + |v j|) x (n + h j))) *
          ∏ j, φ j (v j) := by
      intro n
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by rw [hu]; ring
    rw [sum_congr rfl fun n _ => h4 n, ← sum_mul]
    have h5 : 0 ≤ ∏ j, φ j (v j) := prod_nonneg fun j _ => hφ0 j _
    refine (mul_le_mul_of_nonneg_right h3 h5).trans (le_of_eq ?_)
    rw [hv0]
    simp only
    rw [prod_mul_distrib]
    ring
  have hv0int : Integrable (fun v : Fin 3 → ℝ => ∏ j, v0 j (v j)) :=
    Integrable.fintype_prod fun j => hφmom j A
  calc ∑ n ∈ S, ∏ j, |pairWeight (F j) (G j) x (n + h j)|
      ≤ ∑ n ∈ S, ∫ v : Fin 3 → ℝ, ∏ j, u n j (v j) := sum_le_sum h1
    _ = ∫ v : Fin 3 → ℝ, ∑ n ∈ S, ∏ j, u n j (v j) :=
        (integral_finsetSum S fun n _ => hprodint n).symm
    _ ≤ ∫ v : Fin 3 → ℝ, (K * ε * Z) * ∏ j, v0 j (v j) :=
        integral_mono (integrable_finsetSum S fun n _ => hprodint n) (hv0int.const_mul _) h2
    _ = (K * ε * Z) * I := by
        rw [integral_const_mul, integral_fintype_prod_volume_eq_prod v0]
    _ = K * I * ε * Z := by ring

end GEHPrimeGaps
