/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Reduction.TensorSystem
public import GEHPrimeGaps.Sieve.Asymptotics

/-!
# From the two sieve asymptotics to `DHL[3, 2]` (Polymath8b Theorem 3.14, §5.4)

Given a smooth tensor system at level `ϑ` and the two asymptotics `NonPrimeAsymptotic ϑ`
(Theorem 3.6 (ii)) and `PrimeAsymptotic ϑ` (Theorem 3.5), every admissible triple has infinitely
many translates containing two primes.

The sieve is `ν(n) = (∑ j, c j * ∏ i, λ_{f j i}(n + h i))²`.

* Upper bound. `∑ ν(n)` is a finite combination of non-prime sums. For each pair `(j, j')` the
  support condition (93) leaves a coordinate `i₀` whose complement has total support `< ϑ`, so
  Theorem 3.6 (ii) applies and the sum is `(α + o(1)) B⁻³ x / W`.
* Lower bound. When `n + h i` is prime, `λ_{f j i}(n + h i) = f j i 0`, so `ν(n) = X²` with `X` a
  two-variable sieve sum, and `X² ≥ 2 X X₁ - X₁²` for the auxiliary sum `X₁` built from `g`.
  By (94) and the support bound on `g`, Theorem 3.5 applies to every term that occurs, and
  `∑ ν(n) θ(n + h i) ≥ (βᵢ - o(1)) B⁻² x / φ(W)`.

Polymath8b Lemma 3.4 (`lemma_3_4`) then gives the primes, since `α < β₀ + β₁ + β₂`.

## Main results

* `GEHPrimeGaps.Reduction.DHL_three_two_of_system`: `DHL[3, 2]` from a `SmoothTensorSystem ϑ`,
  `NonPrimeAsymptotic ϑ` and `PrimeAsymptotic ϑ`.
-/

@[expose] public section

open Filter Finset Topology MeasureTheory
open scoped ContDiff

namespace GEHPrimeGaps.Reduction

open Sieve

/-! ### Coordinates of `Fin 3` -/

lemma coordPair_ne (i : Fin 3) :
    i ≠ (coordPair i).1 ∧ i ≠ (coordPair i).2 ∧ (coordPair i).1 ≠ (coordPair i).2 := by
  revert i; decide

lemma prod_fin3_coordPair (t : Fin 3 → ℝ) (i : Fin 3) :
    ∏ i', t i' = t i * (t (coordPair i).1 * t (coordPair i).2) := by
  fin_cases i <;> simp [coordPair, Fin.prod_univ_three] <;> ring

lemma sum_coordPair (s : Fin 3 → ℝ) (i : Fin 3) :
    s (coordPair i).1 + s (coordPair i).2 = s 0 + s 1 + s 2 - s i := by
  fin_cases i <;> simp [coordPair] <;> ring

lemma sum_erase_fin3 (s : Fin 3 → ℝ) (i : Fin 3) :
    ∑ i' ∈ univ.erase i, s i' = s 0 + s 1 + s 2 - s i := by
  rw [Finset.sum_erase_eq_sub (mem_univ i), Fin.sum_univ_three]

/-! ### Linearity of `progSum` -/

lemma progSum_sum {ι : Type*} (b : ℝ → ℕ) (x : ℝ) (s : Finset ι) (g : ι → ℕ → ℝ) :
    progSum b x (fun n => ∑ j ∈ s, g j n) = ∑ j ∈ s, progSum b x (g j) := by
  unfold progSum
  rw [sum_comm]

lemma progSum_const_mul (b : ℝ → ℕ) (x : ℝ) (c : ℝ) (g : ℕ → ℝ) :
    progSum b x (fun n => c * g n) = c * progSum b x g := by
  unfold progSum
  rw [mul_sum]

lemma progSum_sub (b : ℝ → ℕ) (x : ℝ) (g g' : ℕ → ℝ) :
    progSum b x (fun n => g n - g' n) = progSum b x g - progSum b x g' := by
  unfold progSum
  rw [sum_sub_distrib]

lemma progSum_le (b : ℝ → ℕ) (x : ℝ) (g g' : ℕ → ℝ)
    (hle : ∀ n : ℕ, x ≤ (n : ℝ) → g n ≤ g' n) : progSum b x g ≤ progSum b x g' := by
  unfold progSum
  refine sum_le_sum fun n hn => hle n ?_
  have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
  exact (Nat.le_ceil x).trans (by exact_mod_cast hn')

/-! ### Double sums -/

lemma mul_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (θ : ℝ) (k P : ι → κ → ℝ) :
    θ * ∑ j, ∑ a, k j a * P j a = ∑ j, ∑ a, k j a * (θ * P j a) := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

lemma sum_sum_div {ι κ : Type*} [Fintype ι] [Fintype κ] (k A : ι → κ → ℝ) (s : ℝ) :
    (∑ j, ∑ a, k j a * A j a) / s = ∑ j, ∑ a, k j a * (A j a / s) := by
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_div_assoc]

/-! ### The two normalizations -/

/-- The normalization `B⁻³ x / W` of the non-prime sums. -/
noncomputable def scale₁ (x : ℝ) : ℝ :=
  (sieveParamB x) ^ (-(3 : ℤ)) * x / (sieveParamW x : ℝ)

/-- The normalization `B⁻² x / φ(W)` of the prime sums. -/
noncomputable def scale₂ (x : ℝ) : ℝ :=
  (sieveParamB x) ^ (-(2 : ℤ)) * x / ((sieveParamW x).totient : ℝ)

lemma scale₁_pos_eventually : ∀ᶠ x in atTop, 0 < scale₁ x := by
  filter_upwards [sieveParamB_pos_eventually, eventually_gt_atTop (0 : ℝ)] with x hB hx
  have hW : (0 : ℝ) < (sieveParamW x : ℝ) := by exact_mod_cast sieveParamW_pos x
  exact div_pos (mul_pos (zpow_pos hB _) hx) hW

lemma scale₂_pos_eventually : ∀ᶠ x in atTop, 0 < scale₂ x := by
  filter_upwards [sieveParamB_pos_eventually, eventually_gt_atTop (0 : ℝ)] with x hB hx
  have hW : (0 : ℝ) < ((sieveParamW x).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (sieveParamW_pos x)
  exact div_pos (mul_pos (zpow_pos hB _) hx) hW

/-! ### Test functions of a tensor system -/

section System

variable {ϑ : ℝ} (sys : SmoothTensorSystem ϑ)

lemma SmoothTensorSystem.S_lt_one (hϑ1 : ϑ < 1) (j : Fin sys.J) (i : Fin 3) : sys.S j i < 1 := by
  have h93 := sys.eq93 j
  have h0 := sys.S_nonneg j 0
  have h1 := sys.S_nonneg j 1
  have h2 := sys.S_nonneg j 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma SmoothTensorSystem.Sg_lt_one (hϑ1 : ϑ < 1) (a : Fin sys.K) (l : Fin 2) :
    sys.Sg a l < 1 := by
  have hs := sys.g_support_sum a
  have h0 := sys.Sg_nonneg a 0
  have h1 := sys.Sg_nonneg a 1
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

lemma SmoothTensorSystem.isTestFn_f (hϑ1 : ϑ < 1) (j : Fin sys.J) (i : Fin 3) :
    IsTestFn (sys.f j i) :=
  ⟨sys.f_smooth j i, sys.f_compact j i, fun t ht =>
    sys.f_support_le j i t (lt_of_lt_of_le (sys.S_lt_one hϑ1 j i) ht)⟩

lemma SmoothTensorSystem.isTestFn_g (hϑ1 : ϑ < 1) (a : Fin sys.K) (l : Fin 2) :
    IsTestFn (sys.g a l) :=
  ⟨sys.g_smooth a l, sys.g_compact a l, fun t ht =>
    sys.g_support_le a l t (lt_of_lt_of_le (sys.Sg_lt_one hϑ1 a l) ht)⟩

/-! ### The data of an admissible triple -/

/-- An injective enumeration `h` of an admissible triple, with a compatible residue `b`. -/
structure TripleData where
  /-- The three shifts. -/
  h : Fin 3 → ℕ
  /-- The residue class modulo `W(x)`. -/
  b : ℝ → ℕ
  inj : Function.Injective h
  adm : IsAdmissibleTuple (univ.image h)
  compat : ∀ x i, Nat.Coprime (b x + h i) (sieveParamW x)

variable (T : TripleData)

lemma TripleData.ne (i : Fin 3) :
    T.h i ≠ T.h (coordPair i).1 ∧ T.h i ≠ T.h (coordPair i).2 ∧
      T.h (coordPair i).1 ≠ T.h (coordPair i).2 := by
  obtain ⟨h1, h2, h3⟩ := coordPair_ne i
  exact ⟨fun h => h1 (T.inj h), fun h => h2 (T.inj h), fun h => h3 (T.inj h)⟩

lemma TripleData.adm_coordPair (i : Fin 3) :
    IsAdmissibleTuple {T.h i, T.h (coordPair i).1, T.h (coordPair i).2} := by
  refine IsAdmissibleTuple.subset ?_ T.adm
  intro n hn
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)

lemma TripleData.compat_coordPair (i : Fin 3) :
    CompatibleResidue T.b (T.h i) (T.h (coordPair i).1) (T.h (coordPair i).2) :=
  fun x => ⟨T.compat x _, T.compat x _, T.compat x _⟩

/-! ### The upper bound: `∑ ν(n) = (α + o(1)) B⁻³ x / W` -/

/-- Theorem 3.6 (ii) applied to the pair `(j, j')` of a tensor system. -/
lemma tendsto_pair_nonprime (hϑ1 : ϑ < 1) (hNP : NonPrimeAsymptotic ϑ) (j j' : Fin sys.J) :
    Tendsto (fun x : ℝ =>
      progSum T.b x (fun n => ∏ i : Fin 3,
        smoothWeight (sys.f j i) x (n + T.h i) * smoothWeight (sys.f j' i) x (n + T.h i)) /
        scale₁ x) atTop
      (𝓝 (∏ i : Fin 3, ∫ t in (0 : ℝ)..1, deriv (sys.f j i) t * deriv (sys.f j' i) t)) := by
  set s : Fin 3 → ℝ := fun i => sys.S j i + sys.S j' i with hs
  have hT : s 0 + s 1 + s 2 < 3 * ϑ / 2 := by
    have h1 := sys.eq93 j
    have h2 := sys.eq93 j'
    simp only [hs]
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, s 0 + s 1 + s 2 - s i₀ < ϑ := by
    by_cases h0 : s 1 ≤ s 0 ∧ s 2 ≤ s 0
    · exact ⟨0, by linarith [h0.1, h0.2]⟩
    · by_cases h1 : s 0 ≤ s 1 ∧ s 2 ≤ s 1
      · exact ⟨1, by linarith [h1.1, h1.2]⟩
      · refine ⟨2, ?_⟩
        rw [not_and_or, not_le, not_le] at h0 h1
        rcases le_total (s 1) (s 0) with h10 | h01
        · rcases h0 with h0 | h0
          · linarith
          · linarith
        · rcases h1 with h1 | h1
          · linarith
          · linarith
  obtain ⟨hne1, hne2, hne3⟩ := T.ne i₀
  have hsum : sys.S j (coordPair i₀).1 + sys.S j' (coordPair i₀).1 +
      sys.S j (coordPair i₀).2 + sys.S j' (coordPair i₀).2 < ϑ := by
    have := sum_coordPair s i₀
    simp only [hs] at this hi₀
    linarith
  have key := hNP (T.h i₀) (T.h (coordPair i₀).1) (T.h (coordPair i₀).2) hne1 hne2 hne3
    (T.adm_coordPair i₀) T.b (T.compat_coordPair i₀)
    (sys.f j i₀) (sys.f j' i₀) (sys.f j (coordPair i₀).1) (sys.f j' (coordPair i₀).1)
    (sys.f j (coordPair i₀).2) (sys.f j' (coordPair i₀).2)
    (sys.S j (coordPair i₀).1) (sys.S j' (coordPair i₀).1)
    (sys.S j (coordPair i₀).2) (sys.S j' (coordPair i₀).2)
    (sys.isTestFn_f hϑ1 _ _) (sys.isTestFn_f hϑ1 _ _) (sys.isTestFn_f hϑ1 _ _)
    (sys.isTestFn_f hϑ1 _ _) (sys.isTestFn_f hϑ1 _ _) (sys.isTestFn_f hϑ1 _ _)
    (sys.S_nonneg _ _) (sys.S_nonneg _ _) (sys.S_nonneg _ _) (sys.S_nonneg _ _)
    (sys.f_support_le _ _) (sys.f_support_le _ _) (sys.f_support_le _ _) (sys.f_support_le _ _)
    hsum
  have hlim : (∏ i : Fin 3, ∫ t in (0 : ℝ)..1, deriv (sys.f j i) t * deriv (sys.f j' i) t) =
      pairConst (sys.f j i₀) (sys.f j' i₀) *
        (pairConst (sys.f j (coordPair i₀).1) (sys.f j' (coordPair i₀).1) *
          pairConst (sys.f j (coordPair i₀).2) (sys.f j' (coordPair i₀).2)) :=
    prod_fin3_coordPair
      (fun i => ∫ t in (0 : ℝ)..1, deriv (sys.f j i) t * deriv (sys.f j' i) t) i₀
  rw [hlim]
  refine key.congr fun x => ?_
  congr 1
  unfold progSum
  refine sum_congr rfl fun n _ => ?_
  exact (prod_fin3_coordPair (fun i =>
    smoothWeight (sys.f j i) x (n + T.h i) * smoothWeight (sys.f j' i) x (n + T.h i)) i₀).symm

/-- The sieve sum `∑ ν(n)` is `(α + o(1)) B⁻³ x / W`. -/
theorem tendsto_progSum_sieveNu (hϑ1 : ϑ < 1) (hNP : NonPrimeAsymptotic ϑ) :
    Tendsto (fun x : ℝ => progSum T.b x (fun n => sieveNu sys.c sys.f T.h x n) / scale₁ x)
      atTop (𝓝 (alphaVal sys.c sys.f)) := by
  have hexp : ∀ x : ℝ, progSum T.b x (fun n => sieveNu sys.c sys.f T.h x n) / scale₁ x =
      ∑ j : Fin sys.J, ∑ j' : Fin sys.J, sys.c j * sys.c j' *
        (progSum T.b x (fun n => ∏ i : Fin 3,
          smoothWeight (sys.f j i) x (n + T.h i) * smoothWeight (sys.f j' i) x (n + T.h i)) /
          scale₁ x) := by
    intro x
    have h1 : (fun n => sieveNu sys.c sys.f T.h x n) = fun n =>
        ∑ j : Fin sys.J, ∑ j' : Fin sys.J, sys.c j * sys.c j' * ∏ i : Fin 3,
          smoothWeight (sys.f j i) x (n + T.h i) * smoothWeight (sys.f j' i) x (n + T.h i) :=
      funext fun n => sieveNu_expand sys.c sys.f T.h x n
    rw [h1, progSum_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [progSum_sum, sum_div]
    refine sum_congr rfl fun j' _ => ?_
    rw [progSum_const_mul, mul_div_assoc]
  refine Tendsto.congr (fun x => (hexp x).symm) ?_
  unfold alphaVal
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun j' _ =>
    (tendsto_pair_nonprime sys T hϑ1 hNP j j').const_mul _

/-! ### The lower bound: `∑ ν(n) θ(n + h i) ≥ (βᵢ - o(1)) B⁻² x / φ(W)` -/

/-- The two-variable sieve sum `X(n)` seen by `ν` when `n + h i` is prime. -/
noncomputable def primeX (i : Fin 3) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin sys.J, sys.c j * sys.f j i 0 *
    (smoothWeight (sys.f j (coordPair i).1) x (n + T.h (coordPair i).1) *
      smoothWeight (sys.f j (coordPair i).2) x (n + T.h (coordPair i).2))

/-- The auxiliary two-variable sieve sum `X₁(n)` built from `g`. -/
noncomputable def auxX (i : Fin 3) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ a : Fin sys.K, sys.d a *
    (smoothWeight (sys.g a 0) x (n + T.h (coordPair i).1) *
      smoothWeight (sys.g a 1) x (n + T.h (coordPair i).2))

/-- Pointwise: `ν(n) θ(n + h i) ≥ θ(n + h i) (2 X X₁ - X₁²)` for `n ≥ x > 1`. -/
lemma theta_mul_lower_le (hϑ1 : ϑ < 1) (i : Fin 3) {x : ℝ} (hx : 1 < x) (n : ℕ)
    (hn : x ≤ (n : ℝ)) :
    chebyshevTheta (n + T.h i) *
        (2 * primeX sys T i x n * auxX sys T i x n - auxX sys T i x n ^ 2) ≤
      sieveNu sys.c sys.f T.h x n * chebyshevTheta (n + T.h i) := by
  by_cases hp : (n + T.h i).Prime
  · have hθ : 0 ≤ chebyshevTheta (n + T.h i) := chebyshevTheta_nonneg _
    have hxp : x ≤ ((n + T.h i : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ (T.h i : ℝ) := Nat.cast_nonneg _
      linarith
    have hν : sieveNu sys.c sys.f T.h x n = primeX sys T i x n ^ 2 := by
      unfold sieveNu primeX
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [prod_fin3_coordPair (fun i' => smoothWeight (sys.f j i') x (n + T.h i')) i,
        smoothWeight_prime hx hp hxp (sys.isTestFn_f hϑ1 j i).2.2]
      ring
    rw [hν, mul_comm (primeX sys T i x n ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ hθ
    nlinarith [sq_nonneg (primeX sys T i x n - auxX sys T i x n)]
  · simp [chebyshevTheta, hp]

/-- The lower-bound sum, as a combination of prime sums. -/
noncomputable def lowerSum (i : Fin 3) (x : ℝ) : ℝ :=
  2 * ∑ j : Fin sys.J, ∑ a : Fin sys.K, sys.c j * sys.d a * sys.f j i 0 *
      progSum T.b x (fun n => chebyshevTheta (n + T.h i) *
        (pairWeight (sys.f j (coordPair i).1) (sys.g a 0) x (n + T.h (coordPair i).1) *
          pairWeight (sys.f j (coordPair i).2) (sys.g a 1) x (n + T.h (coordPair i).2))) -
    ∑ a : Fin sys.K, ∑ a' : Fin sys.K, sys.d a * sys.d a' *
      progSum T.b x (fun n => chebyshevTheta (n + T.h i) *
        (pairWeight (sys.g a 0) (sys.g a' 0) x (n + T.h (coordPair i).1) *
          pairWeight (sys.g a 1) (sys.g a' 1) x (n + T.h (coordPair i).2)))

lemma lowerSum_eq (i : Fin 3) (x : ℝ) :
    lowerSum sys T i x = progSum T.b x (fun n => chebyshevTheta (n + T.h i) *
      (2 * primeX sys T i x n * auxX sys T i x n - auxX sys T i x n ^ 2)) := by
  have hpt : (fun n : ℕ => chebyshevTheta (n + T.h i) *
      (2 * primeX sys T i x n * auxX sys T i x n - auxX sys T i x n ^ 2)) = fun n =>
      2 * (∑ j : Fin sys.J, ∑ a : Fin sys.K, sys.c j * sys.d a * sys.f j i 0 *
        (chebyshevTheta (n + T.h i) *
          (pairWeight (sys.f j (coordPair i).1) (sys.g a 0) x (n + T.h (coordPair i).1) *
            pairWeight (sys.f j (coordPair i).2) (sys.g a 1) x (n + T.h (coordPair i).2)))) -
      ∑ a : Fin sys.K, ∑ a' : Fin sys.K, sys.d a * sys.d a' *
        (chebyshevTheta (n + T.h i) *
          (pairWeight (sys.g a 0) (sys.g a' 0) x (n + T.h (coordPair i).1) *
            pairWeight (sys.g a 1) (sys.g a' 1) x (n + T.h (coordPair i).2))) := by
    funext n
    have h1 : primeX sys T i x n * auxX sys T i x n =
        ∑ j : Fin sys.J, ∑ a : Fin sys.K, sys.c j * sys.d a * sys.f j i 0 *
          (pairWeight (sys.f j (coordPair i).1) (sys.g a 0) x (n + T.h (coordPair i).1) *
            pairWeight (sys.f j (coordPair i).2) (sys.g a 1) x (n + T.h (coordPair i).2)) := by
      unfold primeX auxX pairWeight
      rw [sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
      ring
    have h2 : auxX sys T i x n ^ 2 =
        ∑ a : Fin sys.K, ∑ a' : Fin sys.K, sys.d a * sys.d a' *
          (pairWeight (sys.g a 0) (sys.g a' 0) x (n + T.h (coordPair i).1) *
            pairWeight (sys.g a 1) (sys.g a' 1) x (n + T.h (coordPair i).2)) := by
      unfold auxX pairWeight
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
      ring
    calc chebyshevTheta (n + T.h i) *
          (2 * primeX sys T i x n * auxX sys T i x n - auxX sys T i x n ^ 2)
        = 2 * (chebyshevTheta (n + T.h i) * (primeX sys T i x n * auxX sys T i x n)) -
            chebyshevTheta (n + T.h i) * auxX sys T i x n ^ 2 := by ring
      _ = _ := by
        rw [h1, h2]
        exact congrArg₂ (· - ·) (congrArg (2 * ·) (mul_sum_sum _ _ _)) (mul_sum_sum _ _ _)
  have hA : progSum T.b x (fun n => ∑ j : Fin sys.J, ∑ a : Fin sys.K,
      sys.c j * sys.d a * sys.f j i 0 * (chebyshevTheta (n + T.h i) *
        (pairWeight (sys.f j (coordPair i).1) (sys.g a 0) x (n + T.h (coordPair i).1) *
          pairWeight (sys.f j (coordPair i).2) (sys.g a 1) x (n + T.h (coordPair i).2)))) =
      ∑ j : Fin sys.J, ∑ a : Fin sys.K, sys.c j * sys.d a * sys.f j i 0 *
        progSum T.b x (fun n => chebyshevTheta (n + T.h i) *
          (pairWeight (sys.f j (coordPair i).1) (sys.g a 0) x (n + T.h (coordPair i).1) *
            pairWeight (sys.f j (coordPair i).2) (sys.g a 1) x (n + T.h (coordPair i).2))) := by
    rw [progSum_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [progSum_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [progSum_const_mul]
  have hB : progSum T.b x (fun n => ∑ a : Fin sys.K, ∑ a' : Fin sys.K,
      sys.d a * sys.d a' * (chebyshevTheta (n + T.h i) *
        (pairWeight (sys.g a 0) (sys.g a' 0) x (n + T.h (coordPair i).1) *
          pairWeight (sys.g a 1) (sys.g a' 1) x (n + T.h (coordPair i).2)))) =
      ∑ a : Fin sys.K, ∑ a' : Fin sys.K, sys.d a * sys.d a' *
        progSum T.b x (fun n => chebyshevTheta (n + T.h i) *
          (pairWeight (sys.g a 0) (sys.g a' 0) x (n + T.h (coordPair i).1) *
            pairWeight (sys.g a 1) (sys.g a' 1) x (n + T.h (coordPair i).2))) := by
    rw [progSum_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [progSum_sum]
    refine sum_congr rfl fun a' _ => ?_
    rw [progSum_const_mul]
  rw [hpt, progSum_sub, progSum_const_mul, hA, hB]
  rfl

lemma lowerSum_le (hϑ1 : ϑ < 1) (i : Fin 3) {x : ℝ} (hx : 1 < x) :
    lowerSum sys T i x ≤
      progSum T.b x (fun n => sieveNu sys.c sys.f T.h x n * chebyshevTheta (n + T.h i)) := by
  rw [lowerSum_eq]
  exact progSum_le _ _ _ _ fun n hn => theta_mul_lower_le sys T hϑ1 i hx n hn

/-- The limit of the lower-bound sum, with the two coordinates named. -/
lemma tendsto_lowerSum (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hP : PrimeAsymptotic ϑ) (i : Fin 3) :
    Tendsto (fun x : ℝ => lowerSum sys T i x / scale₂ x) atTop
      (𝓝 (2 * ∑ j : Fin sys.J, ∑ a : Fin sys.K, sys.c j * sys.d a * sys.f j i 0 *
          (pairConst (sys.f j (coordPair i).1) (sys.g a 0) *
            pairConst (sys.f j (coordPair i).2) (sys.g a 1)) -
        ∑ a : Fin sys.K, ∑ a' : Fin sys.K, sys.d a * sys.d a' *
          (pairConst (sys.g a 0) (sys.g a' 0) * pairConst (sys.g a 1) (sys.g a' 1)))) := by
  obtain ⟨hne1, hne2, hne3⟩ := T.ne i
  have hexp : ∀ x : ℝ, lowerSum sys T i x / scale₂ x =
      2 * ∑ j : Fin sys.J, ∑ a : Fin sys.K, sys.c j * sys.d a * sys.f j i 0 *
          (progSum T.b x (fun n => chebyshevTheta (n + T.h i) *
            (pairWeight (sys.f j (coordPair i).1) (sys.g a 0) x (n + T.h (coordPair i).1) *
              pairWeight (sys.f j (coordPair i).2) (sys.g a 1) x (n + T.h (coordPair i).2))) /
            scale₂ x) -
        ∑ a : Fin sys.K, ∑ a' : Fin sys.K, sys.d a * sys.d a' *
          (progSum T.b x (fun n => chebyshevTheta (n + T.h i) *
            (pairWeight (sys.g a 0) (sys.g a' 0) x (n + T.h (coordPair i).1) *
              pairWeight (sys.g a 1) (sys.g a' 1) x (n + T.h (coordPair i).2))) /
            scale₂ x) := by
    intro x
    unfold lowerSum
    rw [sub_div, mul_div_assoc]
    exact congrArg₂ (· - ·) (congrArg (2 * ·) (sum_sum_div _ _ _)) (sum_sum_div _ _ _)
  refine Tendsto.congr (fun x => (hexp x).symm) ?_
  refine Tendsto.sub (Tendsto.const_mul 2 ?_) ?_
  · refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun a _ => ?_
    by_cases hf0 : sys.f j i 0 = 0
    · simp only [hf0, mul_zero, zero_mul]
      exact tendsto_const_nhds
    · have h94 := sys.eq94 j i hf0
      rw [sum_erase_fin3, ← sum_coordPair] at h94
      have hg := sys.g_support_sum a
      refine Tendsto.const_mul _ ?_
      exact hP (T.h i) (T.h (coordPair i).1) (T.h (coordPair i).2) hne1 hne2 hne3
        (T.adm_coordPair i) T.b (T.compat_coordPair i)
        (sys.f j (coordPair i).1) (sys.g a 0) (sys.f j (coordPair i).2) (sys.g a 1)
        (sys.S j (coordPair i).1) (sys.Sg a 0) (sys.S j (coordPair i).2) (sys.Sg a 1)
        (sys.isTestFn_f hϑ1 _ _) (sys.isTestFn_g hϑ1 _ _) (sys.isTestFn_f hϑ1 _ _)
        (sys.isTestFn_g hϑ1 _ _)
        (sys.S_nonneg _ _) (sys.Sg_nonneg _ _) (sys.S_nonneg _ _) (sys.Sg_nonneg _ _)
        (sys.f_support_le _ _) (sys.g_support_le _ _) (sys.f_support_le _ _)
        (sys.g_support_le _ _) (by linarith)
  · refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun a' _ => ?_
    have hg := sys.g_support_sum a
    have hg' := sys.g_support_sum a'
    refine Tendsto.const_mul _ ?_
    exact hP (T.h i) (T.h (coordPair i).1) (T.h (coordPair i).2) hne1 hne2 hne3
      (T.adm_coordPair i) T.b (T.compat_coordPair i)
      (sys.g a 0) (sys.g a' 0) (sys.g a 1) (sys.g a' 1)
      (sys.Sg a 0) (sys.Sg a' 0) (sys.Sg a 1) (sys.Sg a' 1)
      (sys.isTestFn_g hϑ1 _ _) (sys.isTestFn_g hϑ1 _ _) (sys.isTestFn_g hϑ1 _ _)
      (sys.isTestFn_g hϑ1 _ _)
      (sys.Sg_nonneg _ _) (sys.Sg_nonneg _ _) (sys.Sg_nonneg _ _) (sys.Sg_nonneg _ _)
      (sys.g_support_le _ _) (sys.g_support_le _ _) (sys.g_support_le _ _)
      (sys.g_support_le _ _) (by linarith)

/-- The limit in `tendsto_lowerSum` is `betaVal`. -/
lemma betaVal_eq (i : Fin 3) :
    betaVal sys.c sys.f sys.d sys.g i =
      2 * ∑ j : Fin sys.J, ∑ a : Fin sys.K, sys.c j * sys.d a * sys.f j i 0 *
          (pairConst (sys.f j (coordPair i).1) (sys.g a 0) *
            pairConst (sys.f j (coordPair i).2) (sys.g a 1)) -
        ∑ a : Fin sys.K, ∑ a' : Fin sys.K, sys.d a * sys.d a' *
          (pairConst (sys.g a 0) (sys.g a' 0) * pairConst (sys.g a 1) (sys.g a' 1)) := by
  rcases hcp : coordPair i with ⟨l₁, l₂⟩
  simp only [betaVal, hcp, pairConst]
  refine congrArg₂ (· - ·)
    (congrArg (2 * ·) (sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_))
    (sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_) <;> ring

/-- The prime-weighted sieve sum is at least `(βᵢ - ε) B⁻² x / φ(W)` for large `x`. -/
theorem eventually_lower_le (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hP : PrimeAsymptotic ϑ) (i : Fin 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, (betaVal sys.c sys.f sys.d sys.g i - ε) * scale₂ x ≤
      progSum T.b x (fun n => sieveNu sys.c sys.f T.h x n * chebyshevTheta (n + T.h i)) := by
  have hlim := tendsto_lowerSum sys T hϑ0 hϑ1 hP i
  rw [← betaVal_eq] at hlim
  have hev := (tendsto_order.1 hlim).1 (betaVal sys.c sys.f sys.d sys.g i - ε) (by linarith)
  filter_upwards [hev, scale₂_pos_eventually, eventually_gt_atTop (1 : ℝ)] with x hx hs hx1
  have h1 : (betaVal sys.c sys.f sys.d sys.g i - ε) * scale₂ x < lowerSum sys T i x :=
    (lt_div_iff₀ hs).mp hx
  exact h1.le.trans (lowerSum_le sys T hϑ1 i hx1)

end System

/-! ### The main reduction -/

/-- **Polymath8b Theorem 3.14 for `k = 3`, `m = 1`, in sieve form.** A smooth tensor system at
level `ϑ ∈ (0, 1)` together with the asymptotics of Theorems 3.5 and 3.6 (ii) at level `ϑ` gives
`DHL[3, 2]`. -/
theorem DHL_three_two_of_system {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (sys : SmoothTensorSystem ϑ) (hNP : NonPrimeAsymptotic ϑ) (hP : PrimeAsymptotic ϑ) :
    DHL 3 2 := by
  intro H hcard hadm
  have himg : univ.image (⇑(H.orderEmbOfFin hcard)) = H := H.image_orderEmbOfFin_univ hcard
  choose b hb using fun x : ℝ => exists_compatible_residue hadm x
  let T : TripleData :=
    { h := ⇑(H.orderEmbOfFin hcard)
      b := b
      inj := (H.orderEmbOfFin hcard).injective
      adm := by rw [himg]; exact hadm
      compat := fun x i => hb x _ (H.orderEmbOfFin_mem hcard i) }
  set β : ℕ → ℝ := fun m =>
    ∑ i : Fin 3, if T.h i = m then betaVal sys.c sys.f sys.d sys.g i else 0 with hβ
  have hβh : ∀ i : Fin 3, β (T.h i) = betaVal sys.c sys.f sys.d sys.g i := by
    intro i
    simp only [hβ, T.inj.eq_iff]
    rw [sum_ite_eq' univ i]
    simp
  have hgap : ((1 : ℕ) : ℝ) * alphaVal sys.c sys.f < ∑ hh ∈ H, β hh := by
    have hsum : ∑ hh ∈ H, β hh = ∑ i : Fin 3, β (T.h i) :=
      (sum_congr himg.symm fun _ _ => rfl).trans (sum_image fun i _ j _ hij => T.inj hij)
    rw [hsum, Nat.cast_one, one_mul]
    calc alphaVal sys.c sys.f < ∑ i : Fin 3, betaVal sys.c sys.f sys.d sys.g i := sys.ratio_lt
      _ = ∑ i : Fin 3, β (T.h i) := sum_congr rfl fun i _ => (hβh i).symm
  have hS1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      ∑ n ∈ (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter
          (fun n => n % sieveParamW x = b x % sieveParamW x),
        sieveNu sys.c sys.f T.h x n ≤
        (alphaVal sys.c sys.f + ε) * (sieveParamB x) ^ (-(H.card : ℤ)) * x /
          (sieveParamW x : ℝ) := by
    intro ε hε
    have hlim := tendsto_progSum_sieveNu sys T hϑ1 hNP
    have hev := (tendsto_order.1 hlim).2 (alphaVal sys.c sys.f + ε) (by linarith)
    filter_upwards [hev, scale₁_pos_eventually] with x hx hs
    have h1 : progSum T.b x (fun n => sieveNu sys.c sys.f T.h x n) <
        (alphaVal sys.c sys.f + ε) * scale₁ x := (div_lt_iff₀ hs).mp hx
    have h2 : (alphaVal sys.c sys.f + ε) * (sieveParamB x) ^ (-(H.card : ℤ)) * x /
        (sieveParamW x : ℝ) = (alphaVal sys.c sys.f + ε) * scale₁ x := by
      rw [hcard]
      unfold scale₁
      push_cast
      ring
    rw [h2]
    exact h1.le
  have hS2 : ∀ hh ∈ H, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      (β hh - ε) * (sieveParamB x) ^ (1 - (H.card : ℤ)) * x /
          ((sieveParamW x).totient : ℝ) ≤
        ∑ n ∈ (Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter
            (fun n => n % sieveParamW x = b x % sieveParamW x),
          sieveNu sys.c sys.f T.h x n * chebyshevTheta (n + hh) := by
    intro hh hhH ε hε
    rw [← himg] at hhH
    obtain ⟨i, -, rfl⟩ := mem_image.mp hhH
    filter_upwards [eventually_lower_le sys T hϑ0 hϑ1 hP i hε] with x hx
    have h2 : (β (T.h i) - ε) * (sieveParamB x) ^ (1 - (H.card : ℤ)) * x /
        ((sieveParamW x).totient : ℝ) =
        (betaVal sys.c sys.f sys.d sys.g i - ε) * scale₂ x := by
      rw [hcard, hβh]
      unfold scale₂
      norm_num
      ring
    rw [h2]
    exact hx
  exact lemma_3_4 H (by omega) 1 le_rfl b (fun x n => sieveNu sys.c sys.f T.h x n)
    (Eventually.of_forall fun x n => sieveNu_nonneg _ _ _ _ _) (alphaVal sys.c sys.f)
    sys.alpha_pos β hgap hS1 hS2

end GEHPrimeGaps.Reduction
