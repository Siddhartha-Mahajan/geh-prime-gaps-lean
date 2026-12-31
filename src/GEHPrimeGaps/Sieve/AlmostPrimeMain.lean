/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.HilbertId
public import GEHPrimeGaps.Sieve.PrimeSimplexAsymptotic
public import GEHPrimeGaps.Arithmetic.DivisorBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Almost-prime dyadic sieve asymptotic (Polymath8b §4.5 Step 5, eqs. (64)–(66))

Proves:
1. `isAlmostPrime`: `2 ≤ n ∧ x ^ ε < (Nat.minFac n : ℝ)`.
2. `c2Eps`: truncated ordered-simplex integral constant over `r = 0, ..., ⌊1 / ε⌋₊`.
3. `tendsto_c2Eps`: for `ContDiff ℝ 1 F` and `ContDiff ℝ 1 G`,
   `c2Eps F G ε → ∫ t in 0..1, deriv F t * deriv G t` as `ε → 0⁺`.
4. `almostPrime_dyadic_sum_asymptotic` (Polymath8b eq. (64)):
   for `ContDiff ℝ ∞` compactly supported `F, G`, fixed `h : ℕ`, and `0 < ε < 1 / 2`,
   `(log x / x) * ∑_{x+h ≤ n ≤ 2x+h, x^ε < minFac n} smoothWeight F x n * smoothWeight G x n`
   converges to `c2Eps F G ε` as `x → ∞`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ContDiff

namespace GEHPrimeGaps.Sieve

/-! ### 1. Almost-prime predicate and truncated constant `c_{2, ε}` -/

/-- An integer `n` is `x^ε`-almost-prime if `n ≥ 2` and every prime factor exceeds `x^ε`. -/
def isAlmostPrime (x ε : ℝ) (n : ℕ) : Prop :=
  2 ≤ n ∧ x ^ ε < (Nat.minFac n : ℝ)

/-- Truncated ordered-simplex bilinear constant `c_{2, ε}(F, G)` (Polymath8b §4.5). -/
noncomputable def c2Eps (F G : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (⌊1 / ε⌋₊ + 1),
    ∫ x in orderedSimplex 1 r ∩ {x | ε ≤ simplexExtend 1 x 0},
      (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
        iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
        ∏ i : Fin (r + 1), simplexExtend 1 x i

/-! ### 2. Convergence `c_{2, ε}(F, G) → ∫_0^1 F'(t) G'(t) dt` as `ε → 0⁺` -/

private lemma abs_iterDiffOp_mul_le {r : ℕ} (F G : ℝ → ℝ) (x : Fin r → ℝ)
    (hx : ∀ i, 0 < simplexExtend 1 x i) :
    |(iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
        iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
        ∏ i : Fin (r + 1), simplexExtend 1 x i| ≤
      ((iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 /
          ∏ i : Fin (r + 1), simplexExtend 1 x i +
        (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) ^ 2 /
          ∏ i : Fin (r + 1), simplexExtend 1 x i) / 2 := by
  have hp : 0 < ∏ i : Fin (r + 1), simplexExtend 1 x i := Finset.prod_pos fun i _ => hx i
  rw [abs_div, abs_of_pos hp, ← add_div, div_div]
  have ham : |iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
      iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0| ≤
      ((iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 +
        (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0| -
      |iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0|),
      sq_abs (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0),
      sq_abs (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0)]
  exact (div_le_div_of_nonneg_right ham hp.le).trans_eq (by ring)

private lemma integrableOn_orderedSimplex_bilinear (r : ℕ) {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    IntegrableOn
      (fun x : Fin r → ℝ =>
        (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
          iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
          ∏ i : Fin (r + 1), simplexExtend 1 x i)
      (orderedSimplex 1 r) volume := by
  have hmeas : Measurable (fun x : Fin r → ℝ =>
      (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
        iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
        ∏ i : Fin (r + 1), simplexExtend 1 x i) :=
    ((((continuous_iterDiffOp_ofFn hF.continuous).comp
        ((continuous_simplexExtend 1 r).prodMk continuous_const)).mul
      ((continuous_iterDiffOp_ofFn hG.continuous).comp
        ((continuous_simplexExtend 1 r).prodMk continuous_const))).measurable).div
      (Finset.measurable_prod _ fun i _ =>
        (measurable_pi_apply i).comp (continuous_simplexExtend 1 r).measurable)
  have hdom : IntegrableOn
      (fun x : Fin r → ℝ =>
        ((iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 /
            ∏ i : Fin (r + 1), simplexExtend 1 x i +
          (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) ^ 2 /
            ∏ i : Fin (r + 1), simplexExtend 1 x i) / 2)
      (orderedSimplex 1 r) volume :=
    ((integrableOn_orderedSimplex zero_lt_one r hF).add
      (integrableOn_orderedSimplex zero_lt_one r hG)).div_const 2
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict (isOpen_orderedSimplex 1 r).measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact abs_iterDiffOp_mul_le F G x hx.1

private lemma tendsto_c2Eps_term (r : ℕ) {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    Tendsto (fun ε : ℝ =>
      ∫ x in orderedSimplex 1 r ∩ {x | ε ≤ simplexExtend 1 x 0},
        (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
          iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
          ∏ i : Fin (r + 1), simplexExtend 1 x i)
      (𝓝[>] 0)
      (𝓝 (∫ x in orderedSimplex 1 r,
        (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
          iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
          ∏ i : Fin (r + 1), simplexExtend 1 x i)) := by
  let φ : (Fin r → ℝ) → ℝ := fun x =>
    (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
      iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
      ∏ i : Fin (r + 1), simplexExtend 1 x i
  let bound : (Fin r → ℝ) → ℝ := fun x =>
    ((iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 /
        ∏ i : Fin (r + 1), simplexExtend 1 x i +
      (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) ^ 2 /
        ∏ i : Fin (r + 1), simplexExtend 1 x i) / 2
  have hmeas_set : ∀ ε : ℝ, MeasurableSet {x : Fin r → ℝ | ε ≤ simplexExtend 1 x 0} := fun ε =>
    (isClosed_le continuous_const ((continuous_apply 0).comp (continuous_simplexExtend 1 r))).measurableSet
  have hφ_int : IntegrableOn φ (orderedSimplex 1 r) volume :=
    integrableOn_orderedSimplex_bilinear r hF hG
  have hbd_int : IntegrableOn bound (orderedSimplex 1 r) volume :=
    ((integrableOn_orderedSimplex zero_lt_one r hF).add
      (integrableOn_orderedSimplex zero_lt_one r hG)).div_const 2
  have hrewrite : ∀ ε : ℝ,
      ∫ x in orderedSimplex 1 r ∩ {x | ε ≤ simplexExtend 1 x 0}, φ x =
        ∫ x in orderedSimplex 1 r, ({x : Fin r → ℝ | ε ≤ simplexExtend 1 x 0}).indicator φ x := by
    intro ε
    rw [MeasureTheory.integral_indicator (hmeas_set ε), Measure.restrict_restrict (hmeas_set ε),
      Set.inter_comm]
  refine Tendsto.congr (fun ε => (hrewrite ε).symm) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbd_int ?_
  · exact Filter.Eventually.of_forall fun ε =>
      hφ_int.aestronglyMeasurable.indicator (hmeas_set ε)
  · exact Filter.Eventually.of_forall fun ε => by
      filter_upwards [self_mem_ae_restrict (isOpen_orderedSimplex 1 r).measurableSet] with x hx
      by_cases hmem : ε ≤ simplexExtend 1 x 0
      · have hm : x ∈ {x : Fin r → ℝ | ε ≤ simplexExtend 1 x 0} := hmem
        rw [Set.indicator_of_mem hm, Real.norm_eq_abs]
        exact abs_iterDiffOp_mul_le F G x hx.1
      · have hm : x ∉ {x : Fin r → ℝ | ε ≤ simplexExtend 1 x 0} := hmem
        rw [Set.indicator_of_notMem hm, norm_zero]
        have hp : 0 < ∏ i : Fin (r + 1), simplexExtend 1 x i := Finset.prod_pos fun i _ => hx.1 i
        exact div_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hp.le)
          (div_nonneg (sq_nonneg _) hp.le)) (by norm_num)
  · filter_upwards [self_mem_ae_restrict (isOpen_orderedSimplex 1 r).measurableSet] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (hx.1 0))] with ε hε
    have hm : x ∈ {x : Fin r → ℝ | ε ≤ simplexExtend 1 x 0} := by
      show ε ≤ simplexExtend 1 x 0
      exact le_of_lt (Set.mem_Iio.mp hε)
    exact (Set.indicator_of_mem hm φ).symm

/-- **Convergence of `c_{2, ε}`** (Polymath8b §4.5, eqs. (65)–(66)):
for `ContDiff ℝ 1 F` and `ContDiff ℝ 1 G`,
`c2Eps F G ε → ∫ t in 0..1, deriv F t * deriv G t` as `ε → 0⁺`. -/
theorem tendsto_c2Eps {F G : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    Tendsto (fun ε : ℝ => c2Eps F G ε) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, deriv F t * deriv G t)) := by
  let term (r : ℕ) : ℝ :=
    ∫ x in orderedSimplex 1 r,
      (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
        iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
        ∏ i : Fin (r + 1), simplexExtend 1 x i
  let termEps (r : ℕ) (ε : ℝ) : ℝ :=
    ∫ x in orderedSimplex 1 r ∩ {x | ε ≤ simplexExtend 1 x 0},
      (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
        iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
        ∏ i : Fin (r + 1), simplexExtend 1 x i
  let maj (r : ℕ) : ℝ := (hilbK 1 (r + 1) F + hilbK 1 (r + 1) G) / 2
  have hmaj_nn : ∀ r : ℕ, 0 ≤ maj r := fun r =>
    div_nonneg (add_nonneg (hilbK_nonneg zero_le_one _ _) (hilbK_nonneg zero_le_one _ _)) (by norm_num)
  have hmaj_sum : HasSum maj ((hilbI 1 F + hilbI 1 G) / 2) :=
    ((hasSum_hilbK_one hF).add (hasSum_hilbK_one hG)).div_const 2
  have hterm_le_maj : ∀ r : ℕ, |term r| ≤ maj r := fun r => by
    have hbd_int : IntegrableOn
        (fun x : Fin r → ℝ =>
          ((iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 /
              ∏ i : Fin (r + 1), simplexExtend 1 x i +
            (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) ^ 2 /
              ∏ i : Fin (r + 1), simplexExtend 1 x i) / 2)
        (orderedSimplex 1 r) volume :=
      ((integrableOn_orderedSimplex zero_lt_one r hF).add
        (integrableOn_orderedSimplex zero_lt_one r hG)).div_const 2
    calc |term r|
        ≤ ∫ x in orderedSimplex 1 r,
            ‖(iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
              iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
              ∏ i : Fin (r + 1), simplexExtend 1 x i‖ :=
          MeasureTheory.norm_integral_le_integral_norm (fun x : Fin r → ℝ =>
            (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
              iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
              ∏ i : Fin (r + 1), simplexExtend 1 x i)
      _ ≤ ∫ x in orderedSimplex 1 r,
            ((iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 /
                ∏ i : Fin (r + 1), simplexExtend 1 x i +
              (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) ^ 2 /
                ∏ i : Fin (r + 1), simplexExtend 1 x i) / 2 :=
          MeasureTheory.setIntegral_mono_on (integrableOn_orderedSimplex_bilinear r hF hG).norm
            hbd_int (isOpen_orderedSimplex 1 r).measurableSet fun x hx => by
              rw [Real.norm_eq_abs]; exact abs_iterDiffOp_mul_le F G x hx.1
      _ = maj r := by
          rw [MeasureTheory.integral_div,
            MeasureTheory.integral_add (integrableOn_orderedSimplex zero_lt_one r hF)
              (integrableOn_orderedSimplex zero_lt_one r hG),
            ← hilbK_eq_orderedSimplex_integral zero_lt_one r hF,
            ← hilbK_eq_orderedSimplex_integral zero_lt_one r hG]
  have htermEps_le_maj : ∀ (r : ℕ) (ε : ℝ), |termEps r ε| ≤ maj r := fun r ε => by
    have hmeas : MeasurableSet (orderedSimplex 1 r ∩ {x | ε ≤ simplexExtend 1 x 0}) :=
      (isOpen_orderedSimplex 1 r).measurableSet.inter
        (isClosed_le continuous_const ((continuous_apply 0).comp (continuous_simplexExtend 1 r))).measurableSet
    have hbd_int : IntegrableOn
        (fun x : Fin r → ℝ =>
          ((iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 /
              ∏ i : Fin (r + 1), simplexExtend 1 x i +
            (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) ^ 2 /
              ∏ i : Fin (r + 1), simplexExtend 1 x i) / 2)
        (orderedSimplex 1 r) volume :=
      ((integrableOn_orderedSimplex zero_lt_one r hF).add
        (integrableOn_orderedSimplex zero_lt_one r hG)).div_const 2
    calc |termEps r ε|
        ≤ ∫ x in orderedSimplex 1 r ∩ {x | ε ≤ simplexExtend 1 x 0},
            ‖(iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
              iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
              ∏ i : Fin (r + 1), simplexExtend 1 x i‖ :=
          MeasureTheory.norm_integral_le_integral_norm (fun x : Fin r → ℝ =>
            (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
              iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
              ∏ i : Fin (r + 1), simplexExtend 1 x i)
      _ ≤ ∫ x in orderedSimplex 1 r ∩ {x | ε ≤ simplexExtend 1 x 0},
            ((iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 /
                ∏ i : Fin (r + 1), simplexExtend 1 x i +
              (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) ^ 2 /
                ∏ i : Fin (r + 1), simplexExtend 1 x i) / 2 :=
          MeasureTheory.setIntegral_mono_on
            ((integrableOn_orderedSimplex_bilinear r hF hG).mono_set Set.inter_subset_left).norm
            (hbd_int.mono_set Set.inter_subset_left) hmeas fun x hx => by
              rw [Real.norm_eq_abs]; exact abs_iterDiffOp_mul_le F G x hx.1.1
      _ ≤ ∫ x in orderedSimplex 1 r,
            ((iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 /
                ∏ i : Fin (r + 1), simplexExtend 1 x i +
              (iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) ^ 2 /
                ∏ i : Fin (r + 1), simplexExtend 1 x i) / 2 :=
          MeasureTheory.setIntegral_mono_set hbd_int
            (Filter.eventually_of_mem (self_mem_ae_restrict (isOpen_orderedSimplex 1 r).measurableSet)
              fun x hx => by
                have hp : 0 < ∏ i : Fin (r + 1), simplexExtend 1 x i :=
                  Finset.prod_pos fun i _ => hx.1 i
                exact div_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hp.le)
                  (div_nonneg (sq_nonneg _) hp.le)) (by norm_num))
            Set.inter_subset_left.eventuallySubset
      _ = maj r := by
          rw [MeasureTheory.integral_div,
            MeasureTheory.integral_add (integrableOn_orderedSimplex zero_lt_one r hF)
              (integrableOn_orderedSimplex zero_lt_one r hG),
            ← hilbK_eq_orderedSimplex_integral zero_lt_one r hF,
            ← hilbK_eq_orderedSimplex_integral zero_lt_one r hG]
  have hterm_sum : HasSum term (∫ t in (0 : ℝ)..1, deriv F t * deriv G t) :=
    hasSum_orderedSimplex_bilinear hF hG
  rw [Metric.tendsto_nhds]
  intro η hη
  have hmaj_tend := (hasSum_iff_tendsto_nat_of_nonneg hmaj_nn _).mp hmaj_sum
  have hterm_tend := hterm_sum.tendsto_sum_nat
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℕ, 1 ≤ R ∧
      (hilbI 1 F + hilbI 1 G) / 2 - ∑ r ∈ Finset.range R, maj r < η / 3 ∧
      |(∑ r ∈ Finset.range R, term r) - ∫ t in (0 : ℝ)..1, deriv F t * deriv G t| < η / 3 := by
    have h1 := (Metric.tendsto_atTop.mp hmaj_tend (η / 3) (by linarith))
    have h2 := (Metric.tendsto_atTop.mp hterm_tend (η / 3) (by linarith))
    obtain ⟨R₁, hR₁⟩ := h1
    obtain ⟨R₂, hR₂⟩ := h2
    let R := max (max R₁ R₂) 1
    refine ⟨R, le_max_right _ _, ?_, ?_⟩
    · have := (abs_lt.mp (by simpa [Real.dist_eq] using hR₁ R ((le_max_left _ _).trans (le_max_left _ _)))).1
      linarith
    · simpa [Real.dist_eq] using hR₂ R ((le_max_right _ _).trans (le_max_left _ _))
  have hhead_tend : Tendsto (fun ε : ℝ => ∑ r ∈ Finset.range R, termEps r ε)
      (𝓝[>] 0) (𝓝 (∑ r ∈ Finset.range R, term r)) :=
    tendsto_finsetSum (Finset.range R) fun r _ => tendsto_c2Eps_term r hF hG
  have hhead_ev := Metric.tendsto_nhds.mp hhead_tend (η / 3) (by linarith)
  have hε_small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / (R : ℝ) :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < 1 / (R : ℝ)))
  filter_upwards [self_mem_nhdsWithin, hhead_ev, hε_small] with ε hε_pos hhead hε_lt
  have hε0 : 0 < ε := hε_pos
  have hR_le : R ≤ ⌊1 / ε⌋₊ + 1 := by
    have h1 : (R : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ hε0]
      have := (lt_div_iff₀ (show (0 : ℝ) < (R : ℝ) by exact_mod_cast hR1)).mp hε_lt
      linarith
    have h2 : R ≤ ⌊1 / ε⌋₊ := Nat.le_floor h1.le
    omega
  have hsplit : c2Eps F G ε = (∑ r ∈ Finset.range R, termEps r ε) +
      ∑ r ∈ Finset.Ico R (⌊1 / ε⌋₊ + 1), termEps r ε := by
    change ∑ r ∈ Finset.range (⌊1 / ε⌋₊ + 1), termEps r ε = _
    rw [← Finset.sum_range_add_sum_Ico _ hR_le]
  have htail_bd : |∑ r ∈ Finset.Ico R (⌊1 / ε⌋₊ + 1), termEps r ε| < η / 3 := by
    have h1 : |∑ r ∈ Finset.Ico R (⌊1 / ε⌋₊ + 1), termEps r ε| ≤
        ∑ r ∈ Finset.Ico R (⌊1 / ε⌋₊ + 1), maj r :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => htermEps_le_maj r ε)
    have h2 : (∑ r ∈ Finset.range R, maj r) + ∑ r ∈ Finset.Ico R (⌊1 / ε⌋₊ + 1), maj r ≤
        (hilbI 1 F + hilbI 1 G) / 2 := by
      rw [Finset.sum_range_add_sum_Ico _ hR_le]
      exact hmaj_sum.summable.sum_le_tsum (Finset.range (⌊1 / ε⌋₊ + 1)) (fun r _ => hmaj_nn r)
        |>.trans_eq hmaj_sum.tsum_eq
    linarith [hR2.1]
  rw [Real.dist_eq, hsplit]
  have hhead' : |(∑ r ∈ Finset.range R, termEps r ε) - ∑ r ∈ Finset.range R, term r| < η / 3 := by
    simpa [Real.dist_eq] using hhead
  have ht1 := abs_add_le
    ((∑ r ∈ Finset.range R, termEps r ε) - ∫ t in (0 : ℝ)..1, deriv F t * deriv G t)
    (∑ r ∈ Finset.Ico R (⌊1 / ε⌋₊ + 1), termEps r ε)
  have ht2 := abs_sub_le (∑ r ∈ Finset.range R, termEps r ε) (∑ r ∈ Finset.range R, term r)
    (∫ t in (0 : ℝ)..1, deriv F t * deriv G t)
  have heq : (∑ r ∈ Finset.range R, termEps r ε) +
      (∑ r ∈ Finset.Ico R (⌊1 / ε⌋₊ + 1), termEps r ε) -
      ∫ t in (0 : ℝ)..1, deriv F t * deriv G t =
    ((∑ r ∈ Finset.range R, termEps r ε) - ∫ t in (0 : ℝ)..1, deriv F t * deriv G t) +
      ∑ r ∈ Finset.Ico R (⌊1 / ε⌋₊ + 1), termEps r ε := by ring
  rw [heq]
  linarith [hR2.2]

/-! ### 3. Almost-prime dyadic sum asymptotic (Polymath8b eq. (64)) -/

/-- Upper bound on the number of prime factors (with multiplicity) when `minFac n > x^ε`
and `n ≤ 2 * x + h`. -/
private lemma primeFactorsList_length_le_of_minFac {n R : ℕ} {x ε : ℝ}
    (hx : 0 < x) (hn : 2 ≤ n) (hmin : x ^ ε < (Nat.minFac n : ℝ))
    (hhi : (n : ℝ) < (x ^ ε) ^ (R + 1)) :
    n.primeFactorsList.length ≤ R := by
  by_contra hgt
  push Not at hgt
  have hlen : R + 1 ≤ n.primeFactorsList.length := hgt
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 ≤ x ^ ε := Real.rpow_nonneg hx.le ε
  by_cases h1 : 1 ≤ x ^ ε
  · have hall : ∀ p ∈ n.primeFactorsList, x ^ ε ≤ (p : ℝ) := fun p hp =>
      hmin.le.trans (by
        exact_mod_cast Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
          (Nat.dvd_of_mem_primeFactorsList hp))
    have hpow : ∀ l : List ℕ, (∀ p ∈ l, x ^ ε ≤ (p : ℝ)) →
        (x ^ ε) ^ l.length ≤ (l.prod : ℝ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
        exact mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
          (pow_nonneg hy _) (Nat.cast_nonneg _)
    have hge := (pow_le_pow_right₀ h1 hlen).trans (hpow _ hall)
    rw [hprod] at hge
    linarith
  · push Not at h1
    have : (x ^ ε) ^ (R + 1) ≤ 1 := pow_le_one₀ hy h1.le
    linarith

/-- Divisor count bound for integers with at most `R` prime factors (with multiplicity). -/
private lemma card_divisors_le_two_pow_length {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have h1 : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn
  have h2 : n.primeFactorsList.length = ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [← List.sum_toFinset_count_eq_length, Nat.toFinset_factors]
    exact Finset.sum_congr rfl fun p _ => Nat.primeFactorsList_count_eq
  rw [h1, h2, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun p _ => ?_
  have hnat : ∀ e : ℕ, e + 1 ≤ 2 ^ e := fun e => by
    induction e with
    | zero => simp
    | succ e ih => calc e + 1 + 1 ≤ 2 * (e + 1) := by omega
        _ ≤ 2 * 2 ^ e := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (e + 1) := by ring
  exact hnat _

/-- Elementary telescoping bound: `∑_{k ∈ Ioc M N} 1 / k^2 ≤ 1 / M` for `1 ≤ M`. -/
private lemma sum_Ioc_inv_sq_le {M N : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ (1 : ℝ) / (M : ℝ) := by
  by_cases hMN : N ≤ M
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · push Not at hMN
    have hstep : ∀ k ∈ Finset.Ioc M N,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk_gt : M < k := (Finset.mem_Ioc.mp hk).1
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have hk2 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hcast]
      have hk1' : 0 < (k : ℝ) - 1 := by linarith
      field_simp [hk1'.ne', hk2.ne']
      nlinarith
    calc ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Ioc M N, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (1 : ℝ) / (M : ℝ) - (1 : ℝ) / (N : ℝ) := by
          have htel : ∀ n : ℕ, M ≤ n →
              ∑ k ∈ Finset.Ioc M n, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
                (1 : ℝ) / (M : ℝ) - (1 : ℝ) / (n : ℝ) := by
            intro n hn
            induction n with
            | zero => omega
            | succ n ih =>
              rcases eq_or_lt_of_le hn with heq | hlt
              · rw [heq, Finset.Ioc_self, Finset.sum_empty, sub_self]
              · rw [Finset.sum_Ioc_succ_top (by omega : M ≤ n), ih (by omega), Nat.add_sub_cancel]
                ring
          exact htel N hMN.le
      _ ≤ (1 : ℝ) / (M : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

/-- Count of non-squarefree `n ∈ [1, ⌊2x⌋₊]` with `minFac n > x^ε` is at most `4 * x^(1 - ε)`. -/
private lemma card_nonSquarefree_almostPrime_le {x ε : ℝ} (hx : 0 < x) (hxe : 2 ≤ x ^ ε) :
    (((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter
      (fun n => x ^ ε < (Nat.minFac n : ℝ) ∧ ¬ Squarefree n)).card : ℝ) ≤
      4 * x ^ (1 - ε) := by
  let S := (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter
    (fun n => x ^ ε < (Nat.minFac n : ℝ) ∧ ¬ Squarefree n)
  let P_big := (Finset.Ioc ⌊x ^ ε⌋₊ ⌊2 * x⌋₊).filter Nat.Prime
  have hsub : S ⊆ P_big.biUnion (fun p => (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => p ^ 2 ∣ n)) := by
    intro n hn
    obtain ⟨hIcc, hmin, hnsq⟩ := Finset.mem_filter.mp hn
    have ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hIcc
    have hn_pos : 1 ≤ n := by
      have : ⌈x⌉₊ ≥ 1 := Nat.ceil_pos.mpr hx
      omega
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨p, hp, hdvd⟩ := hnsq
    have hp_gt : x ^ ε < (p : ℝ) :=
      hmin.trans_le (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le ((dvd_mul_right p p).trans hdvd))
    have hp_le : p ≤ ⌊2 * x⌋₊ := (Nat.le_of_dvd hn_pos ((dvd_mul_right p p).trans hdvd)).trans hn_hi
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (Real.rpow_nonneg hx.le ε)).mpr hp_gt, hp_le⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hn_hi⟩, by rwa [sq]⟩⟩
  have hdvd_card : ∀ p : ℕ, 1 ≤ p →
      (((Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ) ≤
        2 * x / (p : ℝ) ^ 2 := by
    intro p hp
    have hinj : Set.InjOn (fun n => n / p ^ 2)
        (((Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => p ^ 2 ∣ n)) : Set ℕ) := by
      intro n₁ h₁ n₂ h₂ hdiv
      have d₁ := (Finset.mem_filter.mp h₁).2
      have d₂ := (Finset.mem_filter.mp h₂).2
      have hdiv' : n₁ / p ^ 2 = n₂ / p ^ 2 := hdiv
      rw [← Nat.mul_div_cancel' d₁, ← Nat.mul_div_cancel' d₂, hdiv']
    have himg : ((Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => p ^ 2 ∣ n)).image (· / p ^ 2) ⊆
        Finset.Icc 1 (⌊2 * x⌋₊ / p ^ 2) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      have ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hn
      have ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hIcc
      refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hn2⟩
      by_contra h0; push Not at h0
      have hdiv0 : n / p ^ 2 = 0 := Nat.lt_one_iff.mp h0
      have hmul := Nat.mul_div_cancel' hdvd
      rw [hdiv0, mul_zero] at hmul; omega
    have hcard : ((Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => p ^ 2 ∣ n)).card ≤ ⌊2 * x⌋₊ / p ^ 2 := by
      calc _ = (((Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => p ^ 2 ∣ n)).image (· / p ^ 2)).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (⌊2 * x⌋₊ / p ^ 2)).card := Finset.card_le_card himg
        _ = ⌊2 * x⌋₊ / p ^ 2 := by simp [Nat.card_Icc]
    calc (((Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ)
        ≤ ((⌊2 * x⌋₊ / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ (⌊2 * x⌋₊ : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ 2 * x / (p : ℝ) ^ 2 := by
          rw [Nat.cast_pow]; gcongr; exact Nat.floor_le (by linarith)
  have hM1 : 1 ≤ ⌊x ^ ε⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hfl_ge : x ^ ε / 2 ≤ (⌊x ^ ε⌋₊ : ℝ) := by
    have : x ^ ε - 1 < (⌊x ^ ε⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x ^ ε)]
    linarith
  calc (S.card : ℝ)
      ≤ ((P_big.biUnion (fun p => (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => p ^ 2 ∣ n))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P_big, (((Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P_big, 2 * x / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum fun p hp => hdvd_card p (Finset.mem_filter.mp hp).2.one_le
    _ = 2 * x * ∑ p ∈ P_big, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * x * ∑ k ∈ Finset.Ioc ⌊x ^ ε⌋₊ ⌊2 * x⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
          (by linarith)
    _ ≤ 2 * x * ((1 : ℝ) / (⌊x ^ ε⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hM1) (by linarith)
    _ ≤ 2 * x * (2 / x ^ ε) :=
        mul_le_mul_of_nonneg_left
          (by rw [div_le_div_iff₀ (by exact_mod_cast hM1) (by linarith)]; linarith) (by linarith)
    _ = 4 * x ^ (1 - ε) := by
        rw [Real.rpow_sub hx, Real.rpow_one]; ring

/-- **Polymath8b eq. (64)**: for smooth compactly supported `F, G : ℝ → ℝ`, fixed `h : ℕ`,
and `0 < ε < 1 / 2`,
`(log x / x) * ∑_{x + h ≤ n ≤ 2x + h, x^ε < minFac n} smoothWeight F x n * smoothWeight G x n`
converges to `c2Eps F G ε` as `x → ∞`. -/
theorem almostPrime_dyadic_sum_asymptotic
    {F G : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (hG : ContDiff ℝ ∞ G) (hG_supp : HasCompactSupport G)
    (h : ℕ) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) :
    Tendsto (fun x : ℝ =>
      (Real.log x / x) *
        ∑ n ∈ (Finset.Icc ⌈x + (h : ℝ)⌉₊ ⌊2 * x + (h : ℝ)⌋₊).filter
          (fun n => x ^ ε < (Nat.minFac n : ℝ)),
          smoothWeight F x n * smoothWeight G x n)
      atTop (𝓝 (c2Eps F G ε)) := by
  classical
  have hε1 : ε < 1 := by linarith
  let R : ℕ := ⌊1 / ε⌋₊ + 1
  -- Compact-support supremum bounds on `F` and `G`
  obtain ⟨MF, hMF⟩ := hF.continuous.bounded_above_of_compact_support hF_supp
  obtain ⟨MG, hMG⟩ := hG.continuous.bounded_above_of_compact_support hG_supp
  have hMF_bd : ∀ t : ℝ, |F t| ≤ max MF 0 := fun t => (hMF t).trans (le_max_left _ _)
  have hMG_bd : ∀ t : ℝ, |G t| ≤ max MG 0 := fun t => (hMG t).trans (le_max_left _ _)
  let M : ℝ := (max MF 0) * (max MG 0) * ((2 : ℝ) ^ R) ^ 2
  have hM_nn : 0 ≤ M := by positivity
  -- Main term: sum of `r + 1`-prime sums over `r ∈ range R`
  let mainSum (x : ℝ) : ℝ :=
    (Real.log x / x) *
      ∑ r ∈ Finset.range R,
        ∑ p ∈ primeOrderedTuples x ε (r + 1),
          iterDiffOp (List.ofFn (fun i => logBase x (p i))) F 0 *
            iterDiffOp (List.ofFn (fun i => logBase x (p i))) G 0
  have hmain_tend : Tendsto mainSum atTop (𝓝 (c2Eps F G ε)) := by
    have heq : mainSum = fun x =>
        ∑ r ∈ Finset.range R,
          (Real.log x / x) *
            ∑ p ∈ primeOrderedTuples x ε (r + 1),
              iterDiffOp (List.ofFn (fun i => logBase x (p i))) F 0 *
                iterDiffOp (List.ofFn (fun i => logBase x (p i))) G 0 := by
      ext x; dsimp only [mainSum]; rw [Finset.mul_sum]
    rw [heq]
    refine tendsto_finsetSum (Finset.range R) fun r _ => ?_
    have hcont_Φ : Continuous (fun t : Fin (r + 1) → ℝ =>
        iterDiffOp (List.ofFn t) F 0 * iterDiffOp (List.ofFn t) G 0) :=
      ((continuous_iterDiffOp_ofFn hF.continuous).comp (continuous_id.prodMk continuous_const)).mul
        ((continuous_iterDiffOp_ofFn hG.continuous).comp (continuous_id.prodMk continuous_const))
    exact tendsto_prime_orderedSimplex_sum hε hε1 r hcont_Φ
  -- Show the difference from `mainSum x` tends to `0`
  suffices hdiff : Tendsto (fun x : ℝ =>
      (Real.log x / x) *
        ∑ n ∈ (Finset.Icc ⌈x + (h : ℝ)⌉₊ ⌊2 * x + (h : ℝ)⌋₊).filter
          (fun n => x ^ ε < (Nat.minFac n : ℝ)),
          smoothWeight F x n * smoothWeight G x n -
      mainSum x) atTop (𝓝 0) by
    have := hdiff.add hmain_tend
    simp only [zero_add] at this
    exact this.congr fun x => by ring
  have hbound_tend : Tendsto (fun x : ℝ =>
      (Real.log x / x) * (M * ((2 * (h : ℝ) + 4) + 4 * x ^ (1 - ε)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
    have h3 := (h1.const_mul (M * (2 * (h : ℝ) + 4))).add (h2.const_mul (4 * M))
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hxpos
    have : x ^ (1 - ε) = x / x ^ ε := by rw [Real.rpow_sub hxpos, Real.rpow_one]
    rw [this]; field_simp [hxpos.ne', (Real.rpow_pos_of_pos hxpos ε).ne']
  have hexp_gt : 0 < ((R + 1 : ℕ) : ℝ) * ε - 1 := by
    have hgt : 1 / ε < (⌊1 / ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / ε)
    have hmul : 1 < ((⌊1 / ε⌋₊ : ℝ) + 1) * ε := by
      have := (div_lt_iff₀ hε).mp hgt; linarith
    have : ((R + 1 : ℕ) : ℝ) = (⌊1 / ε⌋₊ : ℝ) + 2 := by dsimp only [R]; push_cast; ring
    rw [this]; linarith
  refine squeeze_zero_norm' ?_ hbound_tend
  have hpow_ev : ∀ᶠ x : ℝ in atTop, 2 * x + (h : ℝ) < (x ^ ε) ^ (R + 1) := by
    have h1 : ∀ᶠ x : ℝ in atTop, 3 < x ^ (((R + 1 : ℕ) : ℝ) * ε - 1) :=
      (tendsto_rpow_atTop hexp_gt).eventually (eventually_gt_atTop 3)
    filter_upwards [h1, eventually_ge_atTop (max (h : ℝ) 1)] with x hx hxm
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hxm)
    have hxh : (h : ℝ) ≤ x := (le_max_left _ _).trans hxm
    have hrw : (x ^ ε) ^ (R + 1) = x * x ^ (((R + 1 : ℕ) : ℝ) * ε - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_one_add' hxpos.le]
      · congr 1; ring
      · linarith
    rw [hrw]; nlinarith
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop (2 : ℝ)), hpow_ev]
    with x hx2 hxe_ge2 hpow_gt
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  let I_h := (Finset.Icc ⌈x + (h : ℝ)⌉₊ ⌊2 * x + (h : ℝ)⌋₊).filter
    (fun n => x ^ ε < (Nat.minFac n : ℝ))
  let I_0 := (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter
    (fun n => x ^ ε < (Nat.minFac n : ℝ))
  let I_sqf := I_0.filter Squarefree
  let I_nsqf := I_0.filter (fun n => ¬ Squarefree n)
  -- Pointwise bound on `smoothWeight F x n * smoothWeight G x n`
  have hwt_bd : ∀ n : ℕ, 2 ≤ n → x ^ ε < (Nat.minFac n : ℝ) → (n : ℝ) ≤ 2 * x + (h : ℝ) →
      |smoothWeight F x n * smoothWeight G x n| ≤ M := by
    intro n hn hmin hhi
    have hlen : n.primeFactorsList.length ≤ R :=
      primeFactorsList_length_le_of_minFac hxpos hn hmin (hhi.trans_lt hpow_gt)
    have hτ : (n.divisors.card : ℝ) ≤ (2 : ℝ) ^ R := by
      exact_mod_cast (card_divisors_le_two_pow_length (by omega)).trans
        (Nat.pow_le_pow_right (by norm_num) hlen)
    rw [abs_mul]
    calc |smoothWeight F x n| * |smoothWeight G x n|
        ≤ (max MF 0 * (n.divisors.card : ℝ)) * (max MG 0 * (n.divisors.card : ℝ)) :=
          mul_le_mul (abs_smoothWeight_le hMF_bd x n) (abs_smoothWeight_le hMG_bd x n)
            (abs_nonneg _) (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
      _ = max MF 0 * max MG 0 * (n.divisors.card : ℝ) ^ 2 := by ring
      _ ≤ max MF 0 * max MG 0 * ((2 : ℝ) ^ R) ^ 2 := by
          gcongr
  -- Exact bijection: squarefree `n ∈ I_sqf` ↔ unique `(r, p)` with `r < R` and `p ∈ primeOrderedTuples x ε (r + 1)`
  have hsqf_eq :
      ∑ n ∈ I_sqf, smoothWeight F x n * smoothWeight G x n =
        ∑ r ∈ Finset.range R,
          ∑ p ∈ primeOrderedTuples x ε (r + 1),
            iterDiffOp (List.ofFn (fun i => logBase x (p i))) F 0 *
              iterDiffOp (List.ofFn (fun i => logBase x (p i))) G 0 := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun ⟨r, p⟩ _ => ∏ i : Fin (r + 1), p i) ?_ ?_ ?_ ?_
    · rintro ⟨r, p⟩ hsig
      have ⟨hr_mem, hp_mem⟩ := Finset.mem_sigma.mp hsig
      have ⟨hpi, hmono, hlo, hhi⟩ := Finset.mem_filter.mp hp_mem
      have hP : ∀ i : Fin (r + 1), (p i).Prime ∧ x ^ ε < (p i : ℝ) := by
        intro i
        have ⟨hIoc, hpp⟩ := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hpi i)
        refine ⟨hpp, ?_⟩
        have : (⌊x ^ ε⌋₊ : ℝ) + 1 ≤ (p i : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hIoc).1
        linarith [Nat.lt_floor_add_one (x ^ ε)]
      have hprod_ge2 : 2 ≤ ∏ i : Fin (r + 1), p i := by
        have h1 : p 0 ≤ ∏ i : Fin (r + 1), p i :=
          Finset.single_le_prod' (fun i _ => (hP i).1.one_le) (Finset.mem_univ 0)
        exact (hP 0).1.two_le.trans h1
      have hmin_gt : x ^ ε < (Nat.minFac (∏ i : Fin (r + 1), p i) : ℝ) := by
        have hmp := Nat.minFac_prime (by omega : (∏ i : Fin (r + 1), p i) ≠ 1)
        obtain ⟨i, _, hdvd⟩ := (hmp.prime.dvd_finsetProd_iff _).mp (Nat.minFac_dvd _)
        have heq : Nat.minFac (∏ i : Fin (r + 1), p i) = p i :=
          (Nat.prime_dvd_prime_iff_eq hmp (hP i).1).mp hdvd
        rw [heq]; exact (hP i).2
      have hsqf : Squarefree (∏ i : Fin (r + 1), p i) := by
        rw [← Finset.prod_image (f := fun q : ℕ => q) hmono.injective.injOn,
          Nat.squarefree_iff_prime_squarefree]
        intro q hq hdvd
        have hne : (∏ a ∈ Finset.univ.image p, a) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun a ha => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
            exact (hP i).1.ne_zero
        have hfac := (hq.pow_dvd_iff_le_factorization hne).mp (show q ^ 2 ∣ _ by rwa [sq])
        rw [Nat.factorization_prod_apply fun a ha => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          exact (hP i).1.ne_zero] at hfac
        have hle : ∑ a ∈ Finset.univ.image p, a.factorization q ≤
            ∑ a ∈ Finset.univ.image p, if a = q then 1 else 0 := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          rw [(hP i).1.factorization, Finsupp.single_apply]
          split_ifs <;> omega
        rw [Finset.sum_ite_eq'] at hle
        split_ifs at hle <;> omega
      have hcast_prod : ((∏ i : Fin (r + 1), p i : ℕ) : ℝ) = ∏ i : Fin (r + 1), (p i : ℝ) := by
        push_cast; rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith [hcast_prod, hlo]),
          Nat.le_floor (by linarith [hcast_prod, hhi])⟩, hmin_gt⟩, hsqf⟩
    · rintro ⟨r₁, p₁⟩ h₁ ⟨r₂, p₂⟩ h₂ heq
      have heq' : ∏ i, p₁ i = ∏ i, p₂ i := heq
      have hP₁ : ∀ i, (p₁ i).Prime := fun i =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).1 i)).2
      have hP₂ : ∀ i, (p₂ i).Prime := fun i =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).1 i)).2
      have hm₁ : StrictMono p₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2.1
      have hm₂ : StrictMono p₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2.1
      have himg : ∀ (m : ℕ) (q : Fin m → ℕ), (∀ i, (q i).Prime) → Function.Injective q →
          (∏ i, q i).primeFactors = Finset.univ.image q := fun m q hq hinj => by
        rw [← Finset.prod_image (f := fun a : ℕ => a) hinj.injOn]
        exact Nat.primeFactors_prod (by simpa using hq)
      have hset : Finset.univ.image p₁ = Finset.univ.image p₂ := by
        rw [← himg _ p₁ hP₁ hm₁.injective, ← himg _ p₂ hP₂ hm₂.injective, heq']
      have hcard : r₁ + 1 = r₂ + 1 := by
        have := congrArg Finset.card hset
        rwa [Finset.card_image_of_injective _ hm₁.injective,
          Finset.card_image_of_injective _ hm₂.injective, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin] at this
      obtain rfl : r₁ = r₂ := by omega
      have hc : (Finset.univ.image p₁).card = r₁ + 1 := by
        rw [Finset.card_image_of_injective _ hm₁.injective, Finset.card_univ, Fintype.card_fin]
      have e1 := Finset.orderEmbOfFin_unique hc (f := p₁)
        (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm₁
      have e2 := Finset.orderEmbOfFin_unique hc (f := p₂)
        (fun i => hset ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm₂
      have hp : p₁ = p₂ := e1.trans e2.symm
      subst hp; rfl
    · intro n hn
      obtain ⟨hI0, hsqf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hIcc, hmin⟩ := Finset.mem_filter.mp hI0
      have ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hIcc
      have hn_lo_r : x ≤ (n : ℝ) := Nat.ceil_le.mp hn_lo
      have hn_hi_r : (n : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hn_hi).trans (Nat.floor_le (by linarith))
      have hn2 : 2 ≤ n := by
        have : (2 : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      have hk : 0 < n.primeFactors.card := (Nat.nonempty_primeFactors.mpr (by omega)).card_pos
      have hreq : n.primeFactors.card = (n.primeFactors.card - 1) + 1 := by omega
      have hr_lt : n.primeFactors.card - 1 < R := by
        have h1 : n.primeFactors.card ≤ n.primeFactorsList.length := by
          rw [← Nat.toFinset_factors]; exact List.toFinset_card_le _
        have h2 := primeFactorsList_length_le_of_minFac (R := R) hxpos hn2 hmin
          (by linarith [hpow_gt])
        omega
      generalize n.primeFactors.card - 1 = r at hreq hr_lt
      let p : Fin (r + 1) → ℕ := n.primeFactors.orderEmbOfFin hreq
      have hp_mem : ∀ i, p i ∈ n.primeFactors := fun i => Finset.orderEmbOfFin_mem _ _ _
      have hp_mono : StrictMono p := (n.primeFactors.orderEmbOfFin hreq).strictMono
      have himg : Finset.univ.image p = n.primeFactors := Finset.image_orderEmbOfFin_univ _ _
      have hp_prod : ∏ i, p i = n := by
        rw [← Finset.prod_image (f := fun a : ℕ => a) hp_mono.injective.injOn, himg]
        exact Nat.prod_primeFactors_of_squarefree hsqf
      have hcast_prod : ∏ i : Fin (r + 1), (p i : ℝ) = (n : ℝ) := by
        exact_mod_cast hp_prod
      refine ⟨⟨r, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hr_lt,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hp_mono,
          by linarith [hcast_prod, hn_lo_r], by linarith [hcast_prod, hn_hi_r]⟩⟩, hp_prod⟩
      have hpp := Nat.prime_of_mem_primeFactors (hp_mem i)
      have hdvd := Nat.dvd_of_mem_primeFactors (hp_mem i)
      have hgt : x ^ ε < (p i : ℝ) :=
        hmin.trans_le (by exact_mod_cast Nat.minFac_le_of_dvd hpp.two_le hdvd)
      have hle : (p i : ℝ) ≤ 2 * x :=
        (by exact_mod_cast Nat.le_of_dvd (by omega) hdvd : (p i : ℝ) ≤ (n : ℝ)).trans hn_hi_r
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨(Nat.floor_lt (Real.rpow_nonneg hxpos.le ε)).mpr hgt, Nat.le_floor hle⟩, hpp⟩
    · rintro ⟨r, p⟩ hsig
      have ⟨hpi, hmono, _, _⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hsig).2
      have hP : ∀ i : Fin (r + 1), (p i).Prime := fun i =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hpi i)).2
      have hlist_prod : (List.ofFn p).prod = ∏ i : Fin (r + 1), p i := List.prod_ofFn
      have hnodup : (List.ofFn p).Nodup := List.nodup_ofFn.mpr hmono.injective
      have hlist_P : ∀ q ∈ List.ofFn p, q.Prime := by
        intro q hq; rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩; exact hP i
      show iterDiffOp (List.ofFn fun i => logBase x (p i)) F 0 *
          iterDiffOp (List.ofFn fun i => logBase x (p i)) G 0 =
        smoothWeight F x (∏ i, p i) * smoothWeight G x (∏ i, p i)
      rw [← hlist_prod,
        smoothWeight_list_prod_primes_eq_iterDiffOp F x (List.ofFn p) hnodup hlist_P,
        smoothWeight_list_prod_primes_eq_iterDiffOp G x (List.ofFn p) hnodup hlist_P]
      have hmap : (List.ofFn p).map (logBase x) = List.ofFn (fun i => logBase x (p i)) := by
        rw [List.map_ofFn]; rfl
      rw [hmap]
      have hsign : ((-1 : ℝ) ^ (List.ofFn p).length) * ((-1 : ℝ) ^ (List.ofFn p).length) = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination (-(iterDiffOp (List.ofFn fun i => logBase x (p i)) F 0 *
        iterDiffOp (List.ofFn fun i => logBase x (p i)) G 0)) * hsign
  -- Compare `∑_{I_h}` to `∑_{I_0}` and `∑_{I_0}` to `∑_{I_sqf}`
  have hsymm_diff_card : ((I_h \ I_0).card + (I_0 \ I_h).card : ℝ) ≤ 2 * (h : ℝ) + 4 := by
    have hsub1 : I_h \ I_0 ⊆ Finset.Ioc ⌊2 * x⌋₊ ⌊2 * x + (h : ℝ)⌋₊ := by
      intro n hn
      have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hn
      have ⟨hI1, hmin1⟩ := Finset.mem_filter.mp h1
      have ⟨hlo1, hhi1⟩ := Finset.mem_Icc.mp hI1
      have hlo0 : ⌈x⌉₊ ≤ n := (Nat.ceil_mono (by linarith : x ≤ x + (h : ℝ))).trans hlo1
      have hgt0 : ⌊2 * x⌋₊ < n := by
        by_contra hle; push Not at hle
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo0, hle⟩, hmin1⟩)
      exact Finset.mem_Ioc.mpr ⟨hgt0, hhi1⟩
    have hsub2 : I_0 \ I_h ⊆ Finset.Ico ⌈x⌉₊ ⌈x + (h : ℝ)⌉₊ := by
      intro n hn
      have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hn
      have ⟨hI1, hmin1⟩ := Finset.mem_filter.mp h1
      have ⟨hlo1, hhi1⟩ := Finset.mem_Icc.mp hI1
      have hhi_h : n ≤ ⌊2 * x + (h : ℝ)⌋₊ := hhi1.trans (Nat.floor_mono (by linarith))
      have hlt_h : n < ⌈x + (h : ℝ)⌉₊ := by
        by_contra hge; push Not at hge
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge, hhi_h⟩, hmin1⟩)
      exact Finset.mem_Ico.mpr ⟨hlo1, hlt_h⟩
    have hc1 : ((I_h \ I_0).card : ℝ) ≤ (h : ℝ) + 2 := by
      have hnat : (I_h \ I_0).card ≤ ⌊2 * x + (h : ℝ)⌋₊ - ⌊2 * x⌋₊ := by
        simpa [Nat.card_Ioc] using Finset.card_le_card hsub1
      have h1 : (⌊2 * x + (h : ℝ)⌋₊ : ℝ) ≤ 2 * x + (h : ℝ) := Nat.floor_le (by linarith)
      have h2 : 2 * x - 1 < (⌊2 * x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (2 * x)]
      have hle : (⌊2 * x⌋₊ : ℝ) ≤ (⌊2 * x + (h : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast Nat.floor_mono (by linarith : 2 * x ≤ 2 * x + (h : ℝ))
      calc ((I_h \ I_0).card : ℝ)
          ≤ ((⌊2 * x + (h : ℝ)⌋₊ - ⌊2 * x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (⌊2 * x + (h : ℝ)⌋₊ : ℝ) - (⌊2 * x⌋₊ : ℝ) :=
            Nat.cast_sub (Nat.floor_mono (by linarith))
        _ ≤ (h : ℝ) + 2 := by linarith
    have hc2 : ((I_0 \ I_h).card : ℝ) ≤ (h : ℝ) + 2 := by
      have hnat : (I_0 \ I_h).card ≤ ⌈x + (h : ℝ)⌉₊ - ⌈x⌉₊ := by
        simpa [Nat.card_Ico] using Finset.card_le_card hsub2
      have h1 : (⌈x + (h : ℝ)⌉₊ : ℝ) < x + (h : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
      have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      calc ((I_0 \ I_h).card : ℝ)
          ≤ ((⌈x + (h : ℝ)⌉₊ - ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (⌈x + (h : ℝ)⌉₊ : ℝ) - (⌈x⌉₊ : ℝ) :=
            Nat.cast_sub (Nat.ceil_mono (by linarith))
        _ ≤ (h : ℝ) + 2 := by linarith
    linarith
  have hdiff_h0 : |(∑ n ∈ I_h, smoothWeight F x n * smoothWeight G x n) -
      (∑ n ∈ I_0, smoothWeight F x n * smoothWeight G x n)| ≤ M * (2 * (h : ℝ) + 4) := by
    have hrw : (∑ n ∈ I_h, smoothWeight F x n * smoothWeight G x n) -
        (∑ n ∈ I_0, smoothWeight F x n * smoothWeight G x n) =
      (∑ n ∈ I_h \ I_0, smoothWeight F x n * smoothWeight G x n) -
      (∑ n ∈ I_0 \ I_h, smoothWeight F x n * smoothWeight G x n) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := I_h) (s₂ := I_0)),
        ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := I_h) (s₂ := I_0))]
      have e1 : I_h \ (I_h ∩ I_0) = I_h \ I_0 := by ext n; simp [and_comm]
      have e2 : I_0 \ (I_h ∩ I_0) = I_0 \ I_h := by ext n; simp
      rw [e1, e2]; ring
    rw [hrw]
    have hb1 : |∑ n ∈ I_h \ I_0, smoothWeight F x n * smoothWeight G x n| ≤ M * ((I_h \ I_0).card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ I_h \ I_0, |smoothWeight F x n * smoothWeight G x n|
          ≤ ∑ _n ∈ I_h \ I_0, M := Finset.sum_le_sum fun n hn => by
            have ⟨hI, hmin⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1
            have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
            have h2 : 2 ≤ n := by
              have : (2 : ℝ) ≤ (n : ℝ) :=
                (by linarith : (2 : ℝ) ≤ x + (h : ℝ)).trans (Nat.ceil_le.mp hlo)
              exact_mod_cast this
            exact hwt_bd n h2 hmin ((Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith)))
        _ = M * ((I_h \ I_0).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hb2 : |∑ n ∈ I_0 \ I_h, smoothWeight F x n * smoothWeight G x n| ≤ M * ((I_0 \ I_h).card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ I_0 \ I_h, |smoothWeight F x n * smoothWeight G x n|
          ≤ ∑ _n ∈ I_0 \ I_h, M := Finset.sum_le_sum fun n hn => by
            have ⟨hI, hmin⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1
            have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
            have h2 : 2 ≤ n := by
              have : (2 : ℝ) ≤ (n : ℝ) := hx2.trans (Nat.ceil_le.mp hlo); exact_mod_cast this
            exact hwt_bd n h2 hmin (((Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith))).trans (by linarith))
        _ = M * ((I_0 \ I_h).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc |(∑ n ∈ I_h \ I_0, smoothWeight F x n * smoothWeight G x n) -
            (∑ n ∈ I_0 \ I_h, smoothWeight F x n * smoothWeight G x n)|
        ≤ |∑ n ∈ I_h \ I_0, smoothWeight F x n * smoothWeight G x n| +
            |∑ n ∈ I_0 \ I_h, smoothWeight F x n * smoothWeight G x n| := abs_sub _ _
      _ ≤ M * (((I_h \ I_0).card : ℝ) + ((I_0 \ I_h).card : ℝ)) := by linarith
      _ ≤ M * (2 * (h : ℝ) + 4) := mul_le_mul_of_nonneg_left hsymm_diff_card hM_nn
  have hdiff_nsqf : |∑ n ∈ I_nsqf, smoothWeight F x n * smoothWeight G x n| ≤ M * (4 * x ^ (1 - ε)) := by
    calc |∑ n ∈ I_nsqf, smoothWeight F x n * smoothWeight G x n|
        ≤ ∑ n ∈ I_nsqf, |smoothWeight F x n * smoothWeight G x n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ I_nsqf, M := Finset.sum_le_sum fun n hn => by
          have ⟨hI0, _⟩ := Finset.mem_filter.mp hn
          have ⟨hIcc, hmin⟩ := Finset.mem_filter.mp hI0
          have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
          have h2 : 2 ≤ n := by
            have : (2 : ℝ) ≤ (n : ℝ) := hx2.trans (Nat.ceil_le.mp hlo); exact_mod_cast this
          exact hwt_bd n h2 hmin (((Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith))).trans (by linarith))
      _ = M * (I_nsqf.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ M * (4 * x ^ (1 - ε)) := mul_le_mul_of_nonneg_left (by
          have heq : I_nsqf = (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).filter
              (fun n => x ^ ε < (Nat.minFac n : ℝ) ∧ ¬ Squarefree n) := by
            ext n; simp [I_nsqf, I_0, and_assoc]
          rw [heq]; exact card_nonSquarefree_almostPrime_le hxpos hxe_ge2) hM_nn
  have hsplit_0 : ∑ n ∈ I_0, smoothWeight F x n * smoothWeight G x n =
      (∑ n ∈ I_sqf, smoothWeight F x n * smoothWeight G x n) +
      (∑ n ∈ I_nsqf, smoothWeight F x n * smoothWeight G x n) := by
    rw [← Finset.sum_filter_add_sum_filter_not I_0 Squarefree]
  rw [Real.norm_eq_abs, show (Real.log x / x) *
        ∑ n ∈ I_h, smoothWeight F x n * smoothWeight G x n - mainSum x =
      (Real.log x / x) *
        (((∑ n ∈ I_h, smoothWeight F x n * smoothWeight G x n) -
            (∑ n ∈ I_0, smoothWeight F x n * smoothWeight G x n)) +
          ∑ n ∈ I_nsqf, smoothWeight F x n * smoothWeight G x n) by
    dsimp only [mainSum]; rw [← hsqf_eq, hsplit_0]; ring,
    abs_mul, abs_of_pos (div_pos hlogx hxpos)]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans ((add_le_add hdiff_h0 hdiff_nsqf).trans_eq (by ring)))
    (div_nonneg hlogx.le hxpos.le)

end GEHPrimeGaps.Sieve
