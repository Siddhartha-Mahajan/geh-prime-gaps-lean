/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Reduction.Regularize
public import GEHPrimeGaps.Reduction.TensorSystem
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Tensor-product smooth approximation (Polymath8b Theorem 3.14)

Given a variational witness `w : Variational.VariationalWitness` and `ϑ ∈ (0, 1)` with
`2 * funcI w.F < ϑ * funcJ w.F`, constructs a `SmoothTensorSystem ϑ`: a finite collection of
smooth (`C^∞`, i.e., `ContDiff ℝ ∞`) compactly supported 1D functions `(c, f, S)` (forming the
sieve majorant `ν(n) = x(n)²`) together with an auxiliary 2D tensor collection `(d, g, Sg)`
supported on `Sg a 0 + Sg a 1 < (3/4) * (ϑ/2)` (forming `x₁(n)` for the exact pointwise lower
bound `ν(n) = x(n)² ≥ x₁(n) (2 x(n) - x₁(n))`).

This completely eliminates any derivative blowup at the `J₁` boundary
`{u + v = (3/4) * (ϑ/2)}`:
- `(c, f, S)` approximates the `leftCutoff`-modulated 3D antiderivative `H_lc` of `F₃` (from
  `Regularize.lean`) uniformly across all 8 mixed partials indexed by `Bool × Bool × Bool`
  (order `≤ 1` in each coordinate) using a fixed smooth partition of unity `Φ` and 3D Landau
  polynomial kernel convolution `conv3D n_f H_lc`, so the mixed derivative `F₄` approximates
  `-F₃` uniformly and the boundary marginals match `M(F₃)`.
- `(d, g, Sg)` approximates the smoothly truncated marginal `χ(u + v) * M(F₃)(u, v)` uniformly
  using a fixed 2D smooth partition of unity `Ψ` and 2D Landau polynomial kernel convolution,
  integrating each 1D factor from `1` to `t` and multiplying by `leftCutoff t`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace GEHPrimeGaps.Reduction

/-! ### Reusable parametric interval-integral helpers -/

private lemma continuous_intervalIntegral_param {α : Type*} [TopologicalSpace α] {a b : ℝ}
    {f : α → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p => ∫ t in a..b, f p t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

private lemma hasDerivAt_intervalIntegral_param {a b : ℝ} {f f' : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hf' : Continuous (Function.uncurry f'))
    (hd : ∀ s t, HasDerivAt (fun r => f r t) (f' s t) s) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ t in a..b, f s t) (∫ t in a..b, f' s₀ t) s₀ := by
  have hc : IsCompact (Metric.closedBall s₀ 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hf'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall s₀ 1) (bound := fun _ => max B 0)
    (Metric.closedBall_mem_nhds s₀ zero_lt_one)
    (by filter_upwards with s
        exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun t ht s hs => (hB (s, t) ⟨hs, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (ae_of_all _ fun t _ s _ => hd s t)).2

private lemma intervalIntegral_swap_of_continuous {G : ℝ → ℝ → ℝ}
    (hG : Continuous (Function.uncurry G)) (a b c d : ℝ) :
    (∫ s in a..b, ∫ t in c..d, G s t) = ∫ t in c..d, ∫ s in a..b, G s t :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hG.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private lemma hasDerivAt_integral_right_one {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun s => ∫ t in s..(1 : ℝ), g t) (-g x) x := by
  have h1 : (fun s => ∫ t in s..(1 : ℝ), g t) = fun s => -(∫ t in (1 : ℝ)..s, g t) := by
    ext s; exact intervalIntegral.integral_symm 1 s
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 1 x)
    (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt).neg

private lemma contDiff_integral_from_one {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ s in (1 : ℝ)..t, g s) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 1 t)
      (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuous.continuousAt).differentiableAt,
    ?_⟩
  have heq : deriv (fun t : ℝ => ∫ s in (1 : ℝ)..t, g s) = g := funext fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 1 t)
      (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuous.continuousAt).deriv
  rwa [heq]

/-! ### Smooth transitions and 1D partition of unity -/

private noncomputable def smoothStep (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

private lemma smoothStep_contDiff (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_id.sub contDiff_const).div_const (b - a))

private lemma smoothStep_nonneg (a b t : ℝ) : 0 ≤ smoothStep a b t :=
  Real.smoothTransition.nonneg _

private lemma smoothStep_le_one (a b t : ℝ) : smoothStep a b t ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma smoothStep_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    smoothStep a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma smoothStep_eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    smoothStep a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

private noncomputable def leftCutoff (t : ℝ) : ℝ := smoothStep (-1) (-1 / 2) t
private lemma leftCutoff_contDiff : ContDiff ℝ ∞ leftCutoff := smoothStep_contDiff _ _
private lemma leftCutoff_zero {t : ℝ} (ht : t ≤ -1) : leftCutoff t = 0 :=
  smoothStep_eq_zero (by norm_num) ht
private lemma leftCutoff_one {t : ℝ} (ht : -1 / 2 ≤ t) : leftCutoff t = 1 :=
  smoothStep_eq_one (by norm_num) ht

private noncomputable def partUnit (δ : ℝ) (M : ℕ) (a : Fin M) (t : ℝ) : ℝ :=
  if a.val = 0 then 1 - smoothStep (δ - δ / 4) (δ + δ / 4) t
  else smoothStep (a.val * δ - δ / 4) (a.val * δ + δ / 4) t -
    smoothStep ((a.val + 1 : ℕ) * δ - δ / 4) ((a.val + 1 : ℕ) * δ + δ / 4) t

private lemma partUnit_contDiff (δ : ℝ) (M : ℕ) (a : Fin M) :
    ContDiff ℝ ∞ (partUnit δ M a) := by
  unfold partUnit; split_ifs
  · exact contDiff_const.sub (smoothStep_contDiff _ _)
  · exact (smoothStep_contDiff _ _).sub (smoothStep_contDiff _ _)

private lemma partUnit_zero_of_ge {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (a : Fin M) {t : ℝ}
    (ht : (a.val + 1 : ℕ) * δ + δ / 4 ≤ t) : partUnit δ M a t = 0 := by
  unfold partUnit; split_ifs with ha
  · have : ((a.val + 1 : ℕ) : ℝ) = 1 := by simp [ha]
    rw [this, one_mul] at ht
    rw [smoothStep_eq_one (by linarith) ht, sub_self]
  · have h2 : (a.val : ℝ) * δ + δ / 4 ≤ t := by
      have : (a.val : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      nlinarith
    rw [smoothStep_eq_one (by linarith) h2, smoothStep_eq_one (by linarith) ht, sub_self]

private lemma partUnit_zero_of_le {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (a : Fin M) (ha : 0 < a.val)
    {t : ℝ} (ht : t ≤ a.val * δ - δ / 4) : partUnit δ M a t = 0 := by
  unfold partUnit; rw [if_neg ha.ne']
  have h2 : t ≤ (a.val + 1 : ℕ) * δ - δ / 4 := by
    have : (a.val : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    nlinarith
  rw [smoothStep_eq_zero (by linarith) ht, smoothStep_eq_zero (by linarith) h2, sub_self]

private lemma partUnit_sum_eq_one {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hM : 1 ≤ M)
    (hcov : 1 ≤ M * δ - δ / 4) {t : ℝ} (ht : t ≤ 1) :
    ∑ a : Fin M, partUnit δ M a t = 1 := by
  have htel : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      ∑ a ∈ Finset.univ.filter (fun a : Fin M => a.val < k), partUnit δ M a t =
        1 - smoothStep (k * δ - δ / 4) (k * δ + δ / 4) t := by
    intro k hk1 hkM
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have : Finset.univ.filter (fun a : Fin M => a.val < 1) = {⟨0, hM⟩} := by
          ext a; simp [Fin.ext_iff]
        rw [this, Finset.sum_singleton]; simp [partUnit]
      · have hsplit : Finset.univ.filter (fun a : Fin M => a.val < k + 1) =
            insert ⟨k, hkM⟩ (Finset.univ.filter (fun a : Fin M => a.val < k)) := by
          ext a; simp [Fin.ext_iff]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih (Nat.pos_of_ne_zero hk0) (by omega)]
        unfold partUnit; rw [if_neg hk0]; dsimp only; ring
  have h := htel M hM le_rfl
  rw [show Finset.univ.filter (fun a : Fin M => a.val < M) = Finset.univ by
    ext a; simp] at h
  rw [h, smoothStep_eq_zero (by linarith) (by linarith), sub_zero]

/-! ### 1D Landau polynomial kernel and convolutions -/

private noncomputable def landauRaw (n : ℕ) (t : ℝ) : ℝ := (1 - (t / 2) ^ 2) ^ n
private noncomputable def landauNorm (n : ℕ) : ℝ := ∫ t in (-2 : ℝ)..2, landauRaw n t
private noncomputable def landauKer (n : ℕ) (t : ℝ) : ℝ := (landauNorm n)⁻¹ * landauRaw n t

private lemma landauRaw_nonneg (n : ℕ) {t : ℝ} (ht : |t| ≤ 2) : 0 ≤ landauRaw n t := by
  apply pow_nonneg
  have : (t / 2) ^ 2 ≤ 1 := by
    rw [← sq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [abs_nonneg t]
  linarith

private lemma landauRaw_contDiff (n : ℕ) : ContDiff ℝ ∞ (landauRaw n) := by
  unfold landauRaw; exact (contDiff_const.sub ((contDiff_id.div_const 2).pow 2)).pow n

private lemma landauNorm_ge (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    r * (1 - (r / 4) ^ 2) ^ n ≤ landauNorm n := by
  unfold landauNorm
  have hint : ∀ a b : ℝ, IntervalIntegrable (landauRaw n) volume a b := fun a b =>
    (landauRaw_contDiff n).continuous.intervalIntegrable a b
  have hnn : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ landauRaw n t := fun t ht =>
    landauRaw_nonneg n (abs_le.mpr ht)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-2) (-r / 2)) (hint (-r / 2) (r / 2))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-2) (r / 2)) (hint (r / 2) 2)
  have hp1 : 0 ≤ ∫ t in (-2 : ℝ)..(-r / 2), landauRaw n t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht => hnn t ⟨ht.1, by linarith [ht.2]⟩
  have hp2 : 0 ≤ ∫ t in (r / 2 : ℝ)..2, landauRaw n t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht => hnn t ⟨by linarith [ht.1], ht.2⟩
  have hmid : r * (1 - (r / 4) ^ 2) ^ n ≤ ∫ t in (-r / 2)..(r / 2), landauRaw n t := by
    calc r * (1 - (r / 4) ^ 2) ^ n
        = ∫ _ in (-r / 2)..(r / 2), (1 - (r / 4) ^ 2) ^ n := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (-r / 2)..(r / 2), landauRaw n t := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hint _ _) fun t ht => pow_le_pow_left₀ (by nlinarith) ?_ n
          have ht_abs : |t| ≤ r / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          have : (t / 2) ^ 2 ≤ (r / 4) ^ 2 := by
            rw [← sq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [abs_nonneg t]
          linarith
  linarith

private lemma landauNorm_pos (n : ℕ) : 0 < landauNorm n := by
  have h := landauNorm_ge n (r := 1) (by norm_num) (by norm_num)
  linarith [show (0 : ℝ) < (1 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2) ^ n by positivity]

private lemma landauKer_contDiff (n : ℕ) : ContDiff ℝ ∞ (landauKer n) :=
  contDiff_const.mul (landauRaw_contDiff n)

private lemma landauKer_nonneg (n : ℕ) {t : ℝ} (ht : |t| ≤ 2) : 0 ≤ landauKer n t :=
  mul_nonneg (inv_nonneg.mpr (landauNorm_pos n).le) (landauRaw_nonneg n ht)

private lemma landauKer_integral (n : ℕ) : ∫ t in (-2 : ℝ)..2, landauKer n t = 1 := by
  unfold landauKer
  rw [intervalIntegral.integral_const_mul,
    show (∫ t in (-2 : ℝ)..2, landauRaw n t) = landauNorm n from rfl]
  exact inv_mul_cancel₀ (landauNorm_pos n).ne'

private lemma landauKer_integral_affine (n : ℕ) (a b : ℝ) :
    ∫ t in (-2 : ℝ)..2, (a * landauKer n t + b) = a + 4 * b := by
  have h1 : IntervalIntegrable (fun t => a * landauKer n t) volume (-2) 2 :=
    (continuous_const.mul (landauKer_contDiff n).continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 intervalIntegrable_const, intervalIntegral.integral_const_mul,
    landauKer_integral, mul_one, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma landauKer_tail {r ε : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, r ≤ |t| → |t| ≤ 2 → landauKer n t ≤ ε := by
  set q : ℝ := (1 - (r / 2) ^ 2) / (1 - (r / 4) ^ 2)
  have hden_pos : 0 < 1 - (r / 4) ^ 2 := by nlinarith
  have hnum_nn : 0 ≤ 1 - (r / 2) ^ 2 := by nlinarith
  have hq_nn : 0 ≤ q := div_nonneg hnum_nn hden_pos.le
  have hq_lt : q < 1 := (div_lt_one hden_pos).mpr (by nlinarith)
  have htend : Tendsto (fun n : ℕ => r⁻¹ * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul r⁻¹
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨N, fun n hn t htr ht2 => ?_⟩
  have hraw : landauRaw n t ≤ (1 - (r / 2) ^ 2) ^ n := by
    unfold landauRaw; refine pow_le_pow_left₀ ?_ ?_ n
    · have : (t / 2) ^ 2 ≤ 1 := by
        rw [← sq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [abs_nonneg t]
      linarith
    · have : (r / 2) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [← sq_abs (t / 2), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [abs_nonneg t]
      linarith
  calc landauKer n t = landauRaw n t / landauNorm n := by unfold landauKer; ring
    _ ≤ (1 - (r / 2) ^ 2) ^ n / (r * (1 - (r / 4) ^ 2) ^ n) :=
        div_le_div₀ (pow_nonneg hnum_nn n) hraw (by positivity) (landauNorm_ge n hr0 hr2)
    _ = r⁻¹ * q ^ n := by
        have : q ^ n = (1 - (r / 2) ^ 2) ^ n / (1 - (r / 4) ^ 2) ^ n := div_pow _ _ _
        rw [this]; ring
    _ ≤ ε := (hN n hn).le

private lemma landauKer_poly_expand (n : ℕ) :
    ∃ (L : ℕ) (coeff : Fin L → ℝ) (degX degS : Fin L → ℕ),
      ∀ x s : ℝ, landauKer n (x - s) = ∑ l : Fin L, coeff l * x ^ (degX l) * s ^ (degS l) := by
  let Idx := Σ j : Fin (n + 1), Fin (2 * j.val + 1)
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let cIdx : Idx → ℝ := fun ⟨j, r⟩ =>
    (landauNorm n)⁻¹ * ((-(1 / 4 : ℝ)) ^ j.val * (n.choose j.val : ℝ)) *
      ((-1 : ℝ) ^ (2 * j.val - r.val) * ((2 * j.val).choose r.val : ℝ))
  refine ⟨Fintype.card Idx, fun l => cIdx (e l), fun l => (e l).2.val,
    fun l => 2 * (e l).1.val - (e l).2.val, fun x s => ?_⟩
  rw [show (∑ l : Fin (Fintype.card Idx),
      cIdx (e l) * x ^ (e l).2.val * s ^ (2 * (e l).1.val - (e l).2.val)) =
      ∑ p : Idx, cIdx p * x ^ p.2.val * s ^ (2 * p.1.val - p.2.val) from
      Equiv.sum_comp e (fun p : Idx => cIdx p * x ^ p.2.val * s ^ (2 * p.1.val - p.2.val))]
  rw [Fintype.sum_sigma]; unfold landauKer landauRaw
  rw [show 1 - ((x - s) / 2) ^ 2 = (-(1 / 4 : ℝ) * (x - s) ^ 2) + 1 by ring, add_pow,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, mul_pow, ← pow_mul, show x - s = x + (-s) by ring, add_pow,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp [cIdx]
  rw [show (-s) ^ (2 * j.val - r.val) = (-1 : ℝ) ^ (2 * j.val - r.val) * s ^ (2 * j.val - r.val) by
    rw [← mul_pow]; ring]
  ring

private lemma intervalIntegral_shift_Icc {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : ∀ s : ℝ, (s ≤ -1 ∨ 1 ≤ s) → g s = 0)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (-1 : ℝ)..1, g s * landauKer n (x - s)) =
      ∫ t in (-2 : ℝ)..2, g (x - t) * landauKer n t := by
  have heq := intervalIntegral.integral_comp_sub_left
    (fun s => g s * landauKer n (x - s)) x (a := x - 1) (b := x + 1)
  have heq2 : (∫ s in (-1 : ℝ)..1, g s * landauKer n (x - s)) =
      ∫ t in (x - 1)..(x + 1), g (x - t) * landauKer n t := by
    simpa [show x - (x - 1) = 1 by ring, show x - (x + 1) = -1 by ring, sub_sub_cancel] using heq.symm
  rw [heq2]
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun t => g (x - t) * landauKer n t) volume a b := fun a b =>
    ((hg_cont.comp (continuous_const.sub continuous_id)).mul
      (landauKer_contDiff n).continuous).intervalIntegrable a b
  have hl : ∫ t in (-2 : ℝ)..(x - 1), g (x - t) * landauKer n t = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [hx.1])]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      simp [hg_supp (x - t) (Or.inr (by linarith [ht.2]))]
  have hr : ∫ t in (x + 1)..2, g (x - t) * landauKer n t = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [hx.2])]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      simp [hg_supp (x - t) (Or.inl (by linarith [ht.1]))]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (-2) (x - 1)) (hint (x - 1) (x + 1))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (-2) (x + 1)) (hint (x + 1) 2)
  linarith

private noncomputable def conv1D (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, g s * landauKer n (x - s)

private lemma conv1D_hasDerivAt (n : ℕ) {g : ℝ → ℝ} (hg_cont : Continuous g) (x : ℝ) :
    HasDerivAt (conv1D n g) (∫ s in (-1 : ℝ)..1, g s * deriv (landauKer n) (x - s)) x := by
  obtain ⟨L, coeff, degX, degS, hexp⟩ := landauKer_poly_expand n
  have hconv_eq : conv1D n g = fun y => ∑ l : Fin L,
      (coeff l * ∫ s in (-1 : ℝ)..1, g s * s ^ degS l) * y ^ degX l := by
    ext y; unfold conv1D
    have : (fun s => g s * landauKer n (y - s)) =
        fun s => ∑ l : Fin L, (coeff l * y ^ degX l) * (g s * s ^ degS l) := by
      ext s; rw [hexp y s, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [this, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun l _ => by rw [intervalIntegral.integral_const_mul]; ring
    · intro l _; exact (continuous_const.mul (hg_cont.mul (continuous_pow _))).intervalIntegrable _ _
  have hd_ker : ∀ s : ℝ, deriv (landauKer n) (x - s) =
      ∑ l : Fin L, coeff l * ((degX l : ℝ) * x ^ (degX l - 1)) * s ^ degS l := by
    intro s
    have h1 : HasDerivAt (fun z => landauKer n (z - s)) (deriv (landauKer n) (x - s)) x :=
      ((landauKer_contDiff n).differentiable (by simp) (x - s)).hasDerivAt.comp_sub_const x s
    have h2 : HasDerivAt (fun z => landauKer n (z - s))
        (∑ l : Fin L, coeff l * ((degX l : ℝ) * x ^ (degX l - 1)) * s ^ degS l) x := by
      rw [show (fun z => landauKer n (z - s)) = fun z => ∑ l : Fin L, coeff l * z ^ degX l * s ^ degS l
        from funext fun z => hexp z s]
      exact HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
        ((hasDerivAt_pow (degX l) x).const_mul (coeff l)).mul_const (s ^ degS l)
    exact h1.unique h2
  rw [hconv_eq]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
    (hasDerivAt_pow (degX l) x).const_mul (coeff l * ∫ s in (-1 : ℝ)..1, g s * s ^ degS l)
  refine hsum.congr_deriv ?_
  have hint : (∫ s in (-1 : ℝ)..1, g s * deriv (landauKer n) (x - s)) =
      ∫ s in (-1 : ℝ)..1, ∑ l, (coeff l * ((degX l : ℝ) * x ^ (degX l - 1))) * (g s * s ^ degS l) :=
    intervalIntegral.integral_congr fun s _ => by
      rw [hd_ker, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [hint, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  · intro l _; exact (continuous_const.mul (hg_cont.mul (continuous_pow _))).intervalIntegrable _ _

private lemma deriv_conv1D (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgm1 : g (-1) = 0) (hg1 : g 1 = 0) (x : ℝ) :
    deriv (conv1D n g) x = conv1D n (deriv g) x := by
  rw [(conv1D_hasDerivAt n hg.continuous x).deriv]
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (v := fun s => -landauKer n (x - s))
    (u' := deriv g) (v' := fun s => deriv (landauKer n) (x - s))
    (a := -1) (b := 1)
    (fun s _ => (hg.differentiable one_ne_zero s).hasDerivAt)
    (fun s _ => by
      have := ((((landauKer_contDiff n).differentiable (by simp) (x - s)).hasDerivAt).comp_const_sub x s).neg
      rw [neg_neg] at this
      exact this)
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)
    ((((landauKer_contDiff n).continuous_deriv (by simp)).comp
      (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  simp only [hgm1, hg1, zero_mul, sub_zero] at hIBP
  rw [hIBP]; unfold conv1D; simp [mul_neg, intervalIntegral.integral_neg]

private noncomputable def conv2D (n : ℕ) (h : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
    h (s, t) * landauKer n (x - s) * landauKer n (y - t)

private noncomputable def conv3D (n : ℕ) (h : ℝ × ℝ × ℝ → ℝ) (x y z : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
    h (s, t, u) * landauKer n (x - s) * landauKer n (y - t) * landauKer n (z - u)

private lemma conv2D_uniform_tendsto {h : ℝ × ℝ → ℝ} (hh_cont : Continuous h)
    (hh_supp : ∀ p : ℝ × ℝ, (p.1 ≤ -1 ∨ 1 ≤ p.1 ∨ p.2 ≤ -1 ∨ 1 ≤ p.2) → h p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |conv2D n h x y - h (x, y)| ≤ ε := by
  set K : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hh_cont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM (0, 0) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
  have hM_all : ∀ p : ℝ × ℝ, |h p| ≤ M := fun p => by
    by_cases hp : p ∈ K
    · simpa [Real.norm_eq_abs] using hM p hp
    · simp [hh_supp p (by by_contra hc; push Not at hc; exact hp ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩), hM0]
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hh_cont.continuousOn) (ε / 2) (by positivity)
  set r : ℝ := min r₀ 1
  set δ_k : ℝ := ε / (32 * (M + 1))
  obtain ⟨N, hN⟩ := landauKer_tail (lt_min hr₀_pos zero_lt_one)
    ((min_le_right _ _).trans_lt (by norm_num)) (show 0 < δ_k by positivity)
  refine ⟨N, fun n hn x hx y hy => ?_⟩
  have hK_nn : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ landauKer n t := fun t ht =>
    landauKer_nonneg n (abs_le.mpr ht)
  have hK_c : Continuous (landauKer n) := (landauKer_contDiff n).continuous
  have hshift : conv2D n h x y =
      ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2, h (x - t₁, y - t₂) * landauKer n t₁ * landauKer n t₂ := by
    unfold conv2D
    have h1 : ∀ s, (∫ t in (-1 : ℝ)..1, h (s, t) * landauKer n (x - s) * landauKer n (y - t)) =
        (∫ t₂ in (-2 : ℝ)..2, h (s, y - t₂) * landauKer n t₂) * landauKer n (x - s) := fun s => by
      have hs := intervalIntegral_shift_Icc (g := fun t => h (s, t))
        (hh_cont.comp (continuous_const.prodMk continuous_id))
        (fun t ht => hh_supp (s, t) (by rcases ht with h1 | h2; exact Or.inr (Or.inr (Or.inl h1)); exact Or.inr (Or.inr (Or.inr h2))))
        n hy
      calc ∫ t in (-1 : ℝ)..1, h (s, t) * landauKer n (x - s) * landauKer n (y - t)
          = (∫ t in (-1 : ℝ)..1, h (s, t) * landauKer n (y - t)) * landauKer n (x - s) := by
              rw [← intervalIntegral.integral_mul_const]; congr 1; ext t; ring
        _ = (∫ t₂ in (-2 : ℝ)..2, h (s, y - t₂) * landauKer n t₂) * landauKer n (x - s) := by rw [hs]
    simp_rw [h1]
    have hc_out : Continuous (fun s => ∫ t₂ in (-2 : ℝ)..2, h (s, y - t₂) * landauKer n t₂) :=
      continuous_intervalIntegral_param
        ((hh_cont.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).mul
          (hK_c.comp continuous_snd))
    rw [intervalIntegral_shift_Icc hc_out
      (fun s hs => by
        have h0 : ∀ t₂, h (s, y - t₂) = 0 := fun t₂ =>
          hh_supp (s, y - t₂) (by rcases hs with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2))
        simp [h0]) n hx]
    congr 1; ext t₁; rw [← intervalIntegral.integral_mul_const]; congr 1; ext t₂; ring
  have hconst : h (x, y) =
      ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2, h (x, y) * landauKer n t₁ * landauKer n t₂ := by
    simp only [intervalIntegral.integral_const_mul, landauKer_integral, mul_one]
  have hco1 : Continuous (fun t₁ => ∫ t₂ in (-2 : ℝ)..2,
      h (x - t₁, y - t₂) * landauKer n t₁ * landauKer n t₂) :=
    continuous_intervalIntegral_param
      (((hh_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).mul
        (hK_c.comp continuous_fst)).mul (hK_c.comp continuous_snd))
  have hco2 : Continuous (fun t₁ => ∫ t₂ in (-2 : ℝ)..2,
      h (x, y) * landauKer n t₁ * landauKer n t₂) :=
    continuous_intervalIntegral_param
      ((continuous_const.mul (hK_c.comp continuous_fst)).mul (hK_c.comp continuous_snd))
  have hc_abs : Continuous (fun t₁ => ∫ t₂ in (-2 : ℝ)..2,
      |h (x - t₁, y - t₂) - h (x, y)| * landauKer n t₁ * landauKer n t₂) :=
    continuous_intervalIntegral_param
      ((((hh_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).sub
        continuous_const).abs.mul (hK_c.comp continuous_fst)).mul (hK_c.comp continuous_snd))
  have hsub_eq : conv2D n h x y - h (x, y) =
      ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2,
        (h (x - t₁, y - t₂) - h (x, y)) * landauKer n t₁ * landauKer n t₂ := by
    conv_lhs => rw [hshift, hconst]
    rw [← intervalIntegral.integral_sub (hco1.intervalIntegrable _ _) (hco2.intervalIntegrable _ _)]
    congr 1; ext t₁
    rw [← intervalIntegral.integral_sub]
    · congr 1; ext t₂; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hco_rhs : Continuous (fun t₁ => ∫ t₂ in (-2 : ℝ)..2,
      ((ε / 2) * landauKer n t₁ * landauKer n t₂ +
        2 * M * (δ_k * landauKer n t₂ + landauKer n t₁ * δ_k))) :=
    continuous_intervalIntegral_param
      (((continuous_const.mul (hK_c.comp continuous_fst)).mul (hK_c.comp continuous_snd)).add
        (continuous_const.mul ((continuous_const.mul (hK_c.comp continuous_snd)).add
          ((hK_c.comp continuous_fst).mul continuous_const))))
  have hrhs_eval : ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2,
      ((ε / 2) * landauKer n t₁ * landauKer n t₂ +
        2 * M * (δ_k * landauKer n t₂ + landauKer n t₁ * δ_k)) = ε / 2 + 16 * M * δ_k := by
    have hin : ∀ t₁, ∫ t₂ in (-2 : ℝ)..2,
        ((ε / 2) * landauKer n t₁ * landauKer n t₂ +
          2 * M * (δ_k * landauKer n t₂ + landauKer n t₁ * δ_k)) =
        (ε / 2) * landauKer n t₁ + 2 * M * (δ_k + 4 * δ_k * landauKer n t₁) := fun t₁ => by
      refine (intervalIntegral.integral_congr
        (g := fun t₂ => (ε / 2 * landauKer n t₁ + 2 * M * δ_k) * landauKer n t₂ +
          2 * M * δ_k * landauKer n t₁) fun t₂ _ => by ring).trans ?_
      rw [landauKer_integral_affine]; ring
    simp_rw [hin]
    refine (intervalIntegral.integral_congr
      (g := fun t₁ => (ε / 2 + 8 * M * δ_k) * landauKer n t₁ + 2 * M * δ_k) fun t₁ _ => by ring).trans ?_
    rw [landauKer_integral_affine]; ring
  rw [hsub_eq]
  have h1 : |∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2,
      (h (x - t₁, y - t₂) - h (x, y)) * landauKer n t₁ * landauKer n t₂| ≤
      ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2,
        |h (x - t₁, y - t₂) - h (x, y)| * landauKer n t₁ * landauKer n t₂ := by
    calc _ ≤ ∫ t₁ in (-2 : ℝ)..2, |∫ t₂ in (-2 : ℝ)..2,
            (h (x - t₁, y - t₂) - h (x, y)) * landauKer n t₁ * landauKer n t₂| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ (hc_abs.intervalIntegrable _ _)
            fun t₁ ht₁ => ?_
          · refine ((hco1.sub hco2).abs.intervalIntegrable _ _).congr fun t₁ _ => ?_
            show |(∫ t₂ in (-2 : ℝ)..2, h (x - t₁, y - t₂) * landauKer n t₁ * landauKer n t₂) -
                ∫ t₂ in (-2 : ℝ)..2, h (x, y) * landauKer n t₁ * landauKer n t₂| =
              |∫ t₂ in (-2 : ℝ)..2, (h (x - t₁, y - t₂) - h (x, y)) * landauKer n t₁ * landauKer n t₂|
            rw [← intervalIntegral.integral_sub]
            · congr 1; congr 1; ext t₂; ring
            · exact Continuous.intervalIntegrable (by fun_prop) _ _
            · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · calc _ ≤ ∫ t₂ in (-2 : ℝ)..2,
                    |(h (x - t₁, y - t₂) - h (x, y)) * landauKer n t₁ * landauKer n t₂| :=
                  intervalIntegral.abs_integral_le_integral_abs (by norm_num)
              _ = _ := intervalIntegral.integral_congr fun t₂ ht₂ => by
                  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at ht₂
                  rw [abs_mul, abs_mul, abs_of_nonneg (hK_nn t₁ ht₁), abs_of_nonneg (hK_nn t₂ ht₂)]
  have h2 : ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2,
      |h (x - t₁, y - t₂) - h (x, y)| * landauKer n t₁ * landauKer n t₂ ≤
      ε / 2 + 16 * M * δ_k := by
    rw [← hrhs_eval]
    refine intervalIntegral.integral_mono_on (by norm_num) (hc_abs.intervalIntegrable _ _)
      (hco_rhs.intervalIntegrable _ _) fun t₁ ht₁ =>
      intervalIntegral.integral_mono_on (by norm_num)
        (((((hh_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).sub
          continuous_const).abs.mul continuous_const).mul hK_c).intervalIntegrable _ _)
        (((continuous_const.mul hK_c).add (continuous_const.mul
          ((continuous_const.mul hK_c).add continuous_const))).intervalIntegrable _ _)
        fun t₂ ht₂ => ?_
    have hk1 := hK_nn t₁ ht₁; have hk2 := hK_nn t₂ ht₂
    by_cases hs : |t₁| < r ∧ |t₂| < r
    · have hm1 : (x - t₁, y - t₂) ∈ K :=
        ⟨⟨by linarith [hx.1, (abs_lt.mp hs.1).2, (min_le_right r₀ 1)],
          by linarith [hx.2, (abs_lt.mp hs.1).1, (min_le_right r₀ 1)]⟩,
         ⟨by linarith [hy.1, (abs_lt.mp hs.2).2, (min_le_right r₀ 1)],
          by linarith [hy.2, (abs_lt.mp hs.2).1, (min_le_right r₀ 1)]⟩⟩
      have hd : dist (x - t₁, y - t₂) (x, y) < r₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using hs.1.trans_le (min_le_left _ _),
          by simpa [Real.dist_eq] using hs.2.trans_le (min_le_left _ _)⟩
      have hxy : (x, y) ∈ K :=
        ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      have hdiff : |h (x - t₁, y - t₂) - h (x, y)| ≤ ε / 2 := by
        have := hr₀ _ hm1 _ hxy hd
        rw [Real.dist_eq] at this; exact this.le
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff hk1) hk2
      linarith [show 0 ≤ 2 * M * (δ_k * landauKer n t₂ + landauKer n t₁ * δ_k) by positivity]
    · have hbig : r ≤ |t₁| ∨ r ≤ |t₂| := by by_contra hc; push Not at hc; exact hs hc
      have hdiff : |h (x - t₁, y - t₂) - h (x, y)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hM_all (x - t₁, y - t₂), hM_all (x, y)])
      have hpos : 0 ≤ (ε / 2) * landauKer n t₁ * landauKer n t₂ := by positivity
      rcases hbig with hb | hb
      · have := mul_le_mul_of_nonneg_right (mul_le_mul hdiff (hN n hn t₁ hb (abs_le.mpr ht₁)) hk1 (by linarith)) hk2
        linarith [show 0 ≤ 2 * M * (landauKer n t₁ * δ_k) by positivity]
      · have := mul_le_mul (mul_le_mul_of_nonneg_right hdiff hk1) (hN n hn t₂ hb (abs_le.mpr ht₂)) hk2 (by positivity)
        linarith [show 0 ≤ 2 * M * (δ_k * landauKer n t₂) by positivity]
  have h3 : 16 * M * δ_k ≤ ε / 2 := by
    dsimp [δ_k]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-! ### Separating a triple tensor sum -/

private lemma mul_sum_mul_sum_mul_sum {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A : ℝ) (f₁ : ι₁ → ℝ) (f₂ : ι₂ → ℝ) (f₃ : ι₃ → ℝ) :
    A * (∑ i, f₁ i) * (∑ j, f₂ j) * (∑ k, f₃ k) = ∑ i, ∑ j, ∑ k, A * f₁ i * f₂ j * f₃ k := by
  rw [mul_assoc, mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma sum_tensor_separate {κ L β₁ β₂ β₃ : Type*} [Fintype κ] [Fintype L] [Fintype β₁]
    [Fintype β₂] [Fintype β₃] (K : L → L → L → ℝ)
    (a₁ : κ → β₁ → ℝ) (a₂ : κ → β₂ → ℝ) (a₃ : κ → β₃ → ℝ)
    (p₁ : L → β₁ → ℝ) (p₂ : L → β₂ → ℝ) (p₃ : L → β₃ → ℝ) :
    ∑ p : κ × L × L × L, K p.2.1 p.2.2.1 p.2.2.2 * (∑ b, a₁ p.1 b * p₁ p.2.1 b) *
        (∑ b, a₂ p.1 b * p₂ p.2.2.1 b) * (∑ b, a₃ p.1 b * p₃ p.2.2.2 b) =
      ∑ b₁, ∑ b₂, ∑ b₃, (∑ q, a₁ q b₁ * a₂ q b₂ * a₃ q b₃) *
        (∑ l₁, ∑ l₂, ∑ l₃, K l₁ l₂ l₃ * p₁ l₁ b₁ * p₂ l₂ b₂ * p₃ l₃ b₃) := by
  simp_rw [mul_sum_mul_sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₃ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l₃ _ => by ring

/-! ### `HasMixedPartials3`, `conv3D` uniform convergence, and `anti3` -/

private structure HasMixedPartials3 (h : Bool × Bool × Bool → ℝ × ℝ × ℝ → ℝ) : Prop where
  cont : ∀ b, Continuous (h b)
  derivX : ∀ b₁ b₂ x y z,
    HasDerivAt (fun s => h (false, b₁, b₂) (s, y, z)) (h (true, b₁, b₂) (x, y, z)) x
  derivY : ∀ b₀ b₂ x y z,
    HasDerivAt (fun t => h (b₀, false, b₂) (x, t, z)) (h (b₀, true, b₂) (x, y, z)) y
  derivZ : ∀ b₀ b₁ x y z,
    HasDerivAt (fun u => h (b₀, b₁, false) (x, y, u)) (h (b₀, b₁, true) (x, y, z)) z

private lemma conv3D_swap_xy (n : ℕ) {h : ℝ × ℝ × ℝ → ℝ} (hh : Continuous h) (x y z : ℝ) :
    conv3D n h x y z = conv3D n (fun p => h (p.2.1, p.1, p.2.2)) y x z := by
  unfold conv3D; have hK : Continuous (landauKer n) := (landauKer_contDiff n).continuous
  have hGc : Continuous (fun p : ℝ × ℝ => ∫ u in (-1 : ℝ)..1,
      h (p.1, p.2, u) * landauKer n (x - p.1) * landauKer n (y - p.2) * landauKer n (z - u)) :=
    continuous_intervalIntegral_param
      ((((hh.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).mul
        (hK.comp (continuous_const.sub (continuous_fst.comp continuous_fst)))).mul
        (hK.comp (continuous_const.sub (continuous_snd.comp continuous_fst)))).mul
        (hK.comp (continuous_const.sub continuous_snd)))
  refine (intervalIntegral_swap_of_continuous (G := fun s t => ∫ u in (-1 : ℝ)..1,
      h (s, t, u) * landauKer n (x - s) * landauKer n (y - t) * landauKer n (z - u)) hGc _ _ _ _).trans ?_
  congr 1; ext t; congr 1; ext s; congr 1; ext u; ring

private lemma conv3D_swap_yz (n : ℕ) {h : ℝ × ℝ × ℝ → ℝ} (hh : Continuous h) (x y z : ℝ) :
    conv3D n h x y z = conv3D n (fun p => h (p.1, p.2.2, p.2.1)) x z y := by
  unfold conv3D; have hK : Continuous (landauKer n) := (landauKer_contDiff n).continuous
  congr 1; ext s
  have hfc : Continuous (fun p : ℝ × ℝ =>
      h (s, p.1, p.2) * landauKer n (x - s) * landauKer n (y - p.1) * landauKer n (z - p.2)) :=
    (((hh.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).mul
      continuous_const).mul (hK.comp (continuous_const.sub continuous_fst))).mul
      (hK.comp (continuous_const.sub continuous_snd))
  refine (intervalIntegral_swap_of_continuous (G := fun t u =>
      h (s, t, u) * landauKer n (x - s) * landauKer n (y - t) * landauKer n (z - u)) hfc _ _ _ _).trans ?_
  congr 1; ext u; congr 1; ext t; ring

private lemma hasDerivAt_doubleIntegral_param {h h' : ℝ × ℝ × ℝ → ℝ}
    (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ s t u, HasDerivAt (fun r => h (r, t, u)) (h' (s, t, u)) s)
    {K₂ K₃ : ℝ → ℝ} (hK₂ : Continuous K₂) (hK₃ : Continuous K₃) (s : ℝ) :
    HasDerivAt (fun s => ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, h (s, t, u) * K₂ t * K₃ u)
      (∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, h' (s, t, u) * K₂ t * K₃ u) s := by
  have hF : Continuous (fun p : (ℝ × ℝ) × ℝ => h (p.1.1, p.1.2, p.2) * K₂ p.1.2 * K₃ p.2) := by
    fun_prop
  have hF' : Continuous (fun p : (ℝ × ℝ) × ℝ => h' (p.1.1, p.1.2, p.2) * K₂ p.1.2 * K₃ p.2) := by
    fun_prop
  exact hasDerivAt_intervalIntegral_param
    (f := fun s t => ∫ u in (-1 : ℝ)..1, h (s, t, u) * K₂ t * K₃ u)
    (f' := fun s t => ∫ u in (-1 : ℝ)..1, h' (s, t, u) * K₂ t * K₃ u)
    (continuous_intervalIntegral_param hF) (continuous_intervalIntegral_param hF')
    (fun r t => hasDerivAt_intervalIntegral_param
      (f := fun r u => h (r, t, u) * K₂ t * K₃ u) (f' := fun r u => h' (r, t, u) * K₂ t * K₃ u)
      (show Continuous (fun p : ℝ × ℝ => h (p.1, t, p.2) * K₂ t * K₃ p.2) by fun_prop)
      (show Continuous (fun p : ℝ × ℝ => h' (p.1, t, p.2) * K₂ t * K₃ p.2) by fun_prop)
      (fun a u => ((hd a t u).mul_const _).mul_const _) r) s

private lemma hasDerivAt_conv3D_x (n : ℕ) {h h' : ℝ × ℝ × ℝ → ℝ}
    (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ s t u, HasDerivAt (fun r => h (r, t, u)) (h' (s, t, u)) s)
    (hm1 : ∀ t u, h (-1, t, u) = 0) (hp1 : ∀ t u, h (1, t, u) = 0) (x y z : ℝ) :
    HasDerivAt (fun r => conv3D n h r y z) (conv3D n h' x y z) x := by
  have hK : Continuous (landauKer n) := (landauKer_contDiff n).continuous
  let g : ℝ → ℝ := fun s => ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
    h (s, t, u) * landauKer n (y - t) * landauKer n (z - u)
  let g' : ℝ → ℝ := fun s => ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
    h' (s, t, u) * landauKer n (y - t) * landauKer n (z - u)
  have hky : Continuous (fun t => landauKer n (y - t)) := by fun_prop
  have hkz : Continuous (fun u => landauKer n (z - u)) := by fun_prop
  have hdg : ∀ s, HasDerivAt g (g' s) s := fun s =>
    hasDerivAt_doubleIntegral_param hh hh' hd hky hkz s
  have hg'_c : Continuous g' := by
    have hF' : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        h' (p.1.1, p.1.2, p.2) * landauKer n (y - p.1.2) * landauKer n (z - p.2)) := by fun_prop
    exact continuous_intervalIntegral_param
      (f := fun s t => ∫ u in (-1 : ℝ)..1, h' (s, t, u) * landauKer n (y - t) * landauKer n (z - u))
      (continuous_intervalIntegral_param hF')
  have hg_cd : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
    ⟨fun s => (hdg s).differentiableAt,
     by rw [show deriv g = g' from funext fun s => (hdg s).deriv]; exact hg'_c⟩
  have h1 : (fun r => conv3D n h r y z) = conv1D n g := by
    ext r; unfold conv3D conv1D; congr 1; ext s; dsimp [g]
    rw [← intervalIntegral.integral_mul_const]; congr 1; ext t
    rw [← intervalIntegral.integral_mul_const]; congr 1; ext u; ring
  have h2 : conv3D n h' x y z = conv1D n g' x := by
    unfold conv3D conv1D; congr 1; ext s; dsimp [g']
    rw [← intervalIntegral.integral_mul_const]; congr 1; ext t
    rw [← intervalIntegral.integral_mul_const]; congr 1; ext u; ring
  rw [h1, h2, ← show deriv g = g' from funext fun s => (hdg s).deriv,
    ← deriv_conv1D n hg_cd (by simp [g, hm1]) (by simp [g, hp1]) x]
  exact (conv1D_hasDerivAt n hg_cd.continuous x).differentiableAt.hasDerivAt

private lemma abs_triple_integral_sub_le {F G B : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2))
    (hG : Continuous (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2))
    (hB : Continuous (fun p : (ℝ × ℝ) × ℝ => B p.1.1 p.1.2 p.2))
    (h : ∀ t₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ t₂ ∈ Set.Icc (-2 : ℝ) 2, ∀ t₃ ∈ Set.Icc (-2 : ℝ) 2,
      |F t₁ t₂ t₃ - G t₁ t₂ t₃| ≤ B t₁ t₂ t₃) :
    |(∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2, ∫ t₃ in (-2 : ℝ)..2, F t₁ t₂ t₃) -
        ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2, ∫ t₃ in (-2 : ℝ)..2, G t₁ t₂ t₃| ≤
      ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2, ∫ t₃ in (-2 : ℝ)..2, B t₁ t₂ t₃ := by
  have key : ∀ {f g b : ℝ → ℝ}, Continuous f → Continuous g → Continuous b →
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, |f t - g t| ≤ b t) →
      |(∫ t in (-2 : ℝ)..2, f t) - ∫ t in (-2 : ℝ)..2, g t| ≤ ∫ t in (-2 : ℝ)..2, b t := by
    intro f g b hf hg hb hfg
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num) ((hf.sub hg).abs.intervalIntegrable _ _)
        (hb.intervalIntegrable _ _) hfg)
  have c3 : ∀ {H : ℝ → ℝ → ℝ → ℝ}, Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.1.2 p.2) →
      ∀ t₁ t₂, Continuous (fun t₃ => H t₁ t₂ t₃) := fun hH t₁ t₂ =>
    hH.comp (continuous_const.prodMk continuous_id : Continuous (fun t₃ : ℝ => ((t₁, t₂), t₃)))
  have c2 : ∀ {H : ℝ → ℝ → ℝ → ℝ}, Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.1.2 p.2) →
      Continuous (fun q : ℝ × ℝ => ∫ t₃ in (-2 : ℝ)..2, H q.1 q.2 t₃) := fun {H} hH =>
    continuous_intervalIntegral_param (f := fun q : ℝ × ℝ => fun t₃ => H q.1 q.2 t₃) hH
  have c2' : ∀ {H : ℝ → ℝ → ℝ → ℝ}, Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.1.2 p.2) →
      ∀ t₁, Continuous (fun t₂ => ∫ t₃ in (-2 : ℝ)..2, H t₁ t₂ t₃) := fun hH t₁ =>
    (c2 hH).comp (continuous_const.prodMk continuous_id : Continuous (fun t₂ : ℝ => (t₁, t₂)))
  have c1 : ∀ {H : ℝ → ℝ → ℝ → ℝ}, Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.1.2 p.2) →
      Continuous (fun t₁ => ∫ t₂ in (-2 : ℝ)..2, ∫ t₃ in (-2 : ℝ)..2, H t₁ t₂ t₃) := fun {H} hH =>
    continuous_intervalIntegral_param (f := fun t₁ t₂ => ∫ t₃ in (-2 : ℝ)..2, H t₁ t₂ t₃) (c2 hH)
  refine key (c1 hF) (c1 hG) (c1 hB) fun t₁ ht₁ => ?_
  refine key (c2' hF t₁) (c2' hG t₁) (c2' hB t₁) fun t₂ ht₂ => ?_
  exact key (c3 hF t₁ t₂) (c3 hG t₁ t₂) (c3 hB t₁ t₂) (h t₁ ht₁ t₂ ht₂)

private lemma conv3D_uniform_tendsto {h : ℝ × ℝ × ℝ → ℝ} (hh_cont : Continuous h)
    (hh_supp : ∀ p : ℝ × ℝ × ℝ,
      (p.1 ≤ -1 ∨ 1 ≤ p.1 ∨ p.2.1 ≤ -1 ∨ 1 ≤ p.2.1 ∨ p.2.2 ≤ -1 ∨ 1 ≤ p.2.2) → h p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |conv3D n h x y z - h (x, y, z)| ≤ ε := by
  set K : Set (ℝ × ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hh_cont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM (0, 0, 0) ⟨⟨by norm_num, by norm_num⟩, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩)
  have hM_all : ∀ p : ℝ × ℝ × ℝ, |h p| ≤ M := fun p => by
    by_cases hp : p ∈ K
    · simpa [Real.norm_eq_abs] using hM p hp
    · simp [hh_supp p (by by_contra hc; push Not at hc; exact hp ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩), hM0]
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hh_cont.continuousOn) (ε / 2) (by positivity)
  set r : ℝ := min r₀ 1
  set δ_k : ℝ := ε / (48 * (M + 1))
  obtain ⟨N, hN⟩ := landauKer_tail (lt_min hr₀_pos zero_lt_one)
    ((min_le_right _ _).trans_lt (by norm_num)) (show 0 < δ_k by positivity)
  refine ⟨N, fun n hn x hx y hy z hz => ?_⟩
  have hK_nn : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ landauKer n t := fun t ht =>
    landauKer_nonneg n (abs_le.mpr ht)
  have hK_c : Continuous (landauKer n) := (landauKer_contDiff n).continuous
  -- Shift all 3 variables to `[-2, 2]`
  have hshift : conv3D n h x y z =
      ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2, ∫ t₃ in (-2 : ℝ)..2,
        h (x - t₁, y - t₂, z - t₃) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ := by
    unfold conv3D
    have h1 : ∀ s t, (∫ u in (-1 : ℝ)..1, h (s, t, u) * landauKer n (x - s) * landauKer n (y - t) * landauKer n (z - u)) =
        (∫ t₃ in (-2 : ℝ)..2, h (s, t, z - t₃) * landauKer n t₃) * (landauKer n (x - s) * landauKer n (y - t)) := fun s t => by
      have hs := intervalIntegral_shift_Icc (g := fun u => h (s, t, u))
        (hh_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (fun u hu => hh_supp (s, t, u) (by rcases hu with h1 | h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))))
        n hz
      calc _ = (∫ u in (-1 : ℝ)..1, h (s, t, u) * landauKer n (z - u)) * (landauKer n (x - s) * landauKer n (y - t)) := by
              rw [← intervalIntegral.integral_mul_const]; congr 1; ext u; ring
        _ = _ := by rw [hs]
    simp_rw [h1]
    have h2 : ∀ s, (∫ t in (-1 : ℝ)..1, (∫ t₃ in (-2 : ℝ)..2, h (s, t, z - t₃) * landauKer n t₃) *
          (landauKer n (x - s) * landauKer n (y - t))) =
        (∫ t₂ in (-2 : ℝ)..2, ∫ t₃ in (-2 : ℝ)..2, h (s, y - t₂, z - t₃) * landauKer n t₂ * landauKer n t₃) *
          landauKer n (x - s) := fun s => by
      have hc2 : Continuous (fun t => ∫ t₃ in (-2 : ℝ)..2, h (s, t, z - t₃) * landauKer n t₃) :=
        continuous_intervalIntegral_param
          ((hh_cont.comp (continuous_const.prodMk (continuous_fst.prodMk (continuous_const.sub continuous_snd)))).mul
            (hK_c.comp continuous_snd))
      have hs := intervalIntegral_shift_Icc hc2
        (fun t ht => by
          have h0 : ∀ t₃, h (s, t, z - t₃) = 0 := fun t₃ =>
            hh_supp (s, t, z - t₃) (by rcases ht with h1 | h2; exact Or.inr (Or.inr (Or.inl h1)); exact Or.inr (Or.inr (Or.inr (Or.inl h2))))
          simp [h0]) n hy
      calc _ = (∫ t in (-1 : ℝ)..1, (∫ t₃ in (-2 : ℝ)..2, h (s, t, z - t₃) * landauKer n t₃) * landauKer n (y - t)) *
                landauKer n (x - s) := by
              rw [← intervalIntegral.integral_mul_const]; congr 1; ext t; ring
        _ = (∫ t₂ in (-2 : ℝ)..2, (∫ t₃ in (-2 : ℝ)..2, h (s, y - t₂, z - t₃) * landauKer n t₃) * landauKer n t₂) *
              landauKer n (x - s) := by rw [hs]
        _ = _ := by
              congr 1; congr 1; ext t₂; rw [← intervalIntegral.integral_mul_const]; congr 1; ext t₃; ring
    simp_rw [h2]
    have hc3 : Continuous (fun s => ∫ t₂ in (-2 : ℝ)..2, ∫ t₃ in (-2 : ℝ)..2,
        h (s, y - t₂, z - t₃) * landauKer n t₂ * landauKer n t₃) :=
      continuous_intervalIntegral_param (continuous_intervalIntegral_param
        (((hh_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_const.sub (continuous_snd.comp continuous_fst)).prodMk (continuous_const.sub continuous_snd)))).mul
          (hK_c.comp (continuous_snd.comp continuous_fst))).mul (hK_c.comp continuous_snd)))
    rw [intervalIntegral_shift_Icc hc3
      (fun s hs => by
        have h0 : ∀ t₂ t₃, h (s, y - t₂, z - t₃) = 0 := fun t₂ t₃ =>
          hh_supp (s, y - t₂, z - t₃) (by rcases hs with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2))
        simp [h0]) n hx]
    congr 1; ext t₁; rw [← intervalIntegral.integral_mul_const]; congr 1; ext t₂
    rw [← intervalIntegral.integral_mul_const]; congr 1; ext t₃; ring
  have hconst : h (x, y, z) = ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2, ∫ t₃ in (-2 : ℝ)..2,
      h (x, y, z) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ := by
    simp only [intervalIntegral.integral_const_mul, landauKer_integral, mul_one]
  -- Helper: pointwise bound `|h(p-t) - h(p)| K₁ K₂ K₃ ≤ (ε/2) K₁ K₂ K₃ + 2M(δ K₂ K₃ + K₁ δ K₃ + K₁ K₂ δ)`
  have hpt : ∀ t₁ ∈ Set.Icc (-2 : ℝ) 2, ∀ t₂ ∈ Set.Icc (-2 : ℝ) 2, ∀ t₃ ∈ Set.Icc (-2 : ℝ) 2,
      |h (x - t₁, y - t₂, z - t₃) - h (x, y, z)| * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ ≤
        (ε / 2) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ +
          2 * M * (δ_k * landauKer n t₂ * landauKer n t₃ +
            landauKer n t₁ * δ_k * landauKer n t₃ + landauKer n t₁ * landauKer n t₂ * δ_k) := by
    intro t₁ ht₁ t₂ ht₂ t₃ ht₃
    have hk1 := hK_nn t₁ ht₁; have hk2 := hK_nn t₂ ht₂; have hk3 := hK_nn t₃ ht₃
    by_cases hs : |t₁| < r ∧ |t₂| < r ∧ |t₃| < r
    · have hm1 : (x - t₁, y - t₂, z - t₃) ∈ K :=
        ⟨⟨by linarith [hx.1, (abs_lt.mp hs.1).2, (min_le_right r₀ 1)],
          by linarith [hx.2, (abs_lt.mp hs.1).1, (min_le_right r₀ 1)]⟩,
         ⟨⟨by linarith [hy.1, (abs_lt.mp hs.2.1).2, (min_le_right r₀ 1)],
           by linarith [hy.2, (abs_lt.mp hs.2.1).1, (min_le_right r₀ 1)]⟩,
          ⟨by linarith [hz.1, (abs_lt.mp hs.2.2).2, (min_le_right r₀ 1)],
           by linarith [hz.2, (abs_lt.mp hs.2.2).1, (min_le_right r₀ 1)]⟩⟩⟩
      have hd : dist (x - t₁, y - t₂, z - t₃) (x, y, z) < r₀ := by
        rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using hs.1.trans_le (min_le_left _ _),
          by simpa [Real.dist_eq] using hs.2.1.trans_le (min_le_left _ _),
          by simpa [Real.dist_eq] using hs.2.2.trans_le (min_le_left _ _)⟩
      have hxyz : (x, y, z) ∈ K :=
        ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
         ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩⟩
      have hdiff : |h (x - t₁, y - t₂, z - t₃) - h (x, y, z)| ≤ ε / 2 := by
        have := hr₀ _ hm1 _ hxyz hd
        rw [Real.dist_eq] at this; exact this.le
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff hk1) hk2) hk3
      linarith [show 0 ≤ 2 * M * (δ_k * landauKer n t₂ * landauKer n t₃ +
        landauKer n t₁ * δ_k * landauKer n t₃ + landauKer n t₁ * landauKer n t₂ * δ_k) by positivity]
    · have hbig : r ≤ |t₁| ∨ r ≤ |t₂| ∨ r ≤ |t₃| := by by_contra hc; push Not at hc; exact hs hc
      have hdiff : |h (x - t₁, y - t₂, z - t₃) - h (x, y, z)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hM_all (x - t₁, y - t₂, z - t₃), hM_all (x, y, z)])
      have hpos : 0 ≤ (ε / 2) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ := by positivity
      rcases hbig with hb | hb | hb
      · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hdiff (hN n hn t₁ hb (abs_le.mpr ht₁)) hk1 (by linarith)) hk2) hk3
        linarith [show 0 ≤ 2 * M * (landauKer n t₁ * δ_k * landauKer n t₃ +
          landauKer n t₁ * landauKer n t₂ * δ_k) by positivity]
      · have := mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right hdiff hk1) (hN n hn t₂ hb (abs_le.mpr ht₂)) hk2 (by positivity)) hk3
        linarith [show 0 ≤ 2 * M * (δ_k * landauKer n t₂ * landauKer n t₃ +
          landauKer n t₁ * landauKer n t₂ * δ_k) by positivity]
      · have := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff hk1) hk2)
          (hN n hn t₃ hb (abs_le.mpr ht₃)) hk3 (by positivity)
        linarith [show 0 ≤ 2 * M * (δ_k * landauKer n t₂ * landauKer n t₃ +
          landauKer n t₁ * δ_k * landauKer n t₃) by positivity]
  have hRHS_eval : ∫ t₁ in (-2 : ℝ)..2, ∫ t₂ in (-2 : ℝ)..2, ∫ t₃ in (-2 : ℝ)..2,
      ((ε / 2) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ +
        2 * M * (δ_k * landauKer n t₂ * landauKer n t₃ +
          landauKer n t₁ * δ_k * landauKer n t₃ + landauKer n t₁ * landauKer n t₂ * δ_k)) =
      ε / 2 + 24 * M * δ_k := by
    have hi3 : ∀ t₁ t₂, ∫ t₃ in (-2 : ℝ)..2,
        ((ε / 2) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ +
          2 * M * (δ_k * landauKer n t₂ * landauKer n t₃ +
            landauKer n t₁ * δ_k * landauKer n t₃ + landauKer n t₁ * landauKer n t₂ * δ_k)) =
        (ε / 2) * landauKer n t₁ * landauKer n t₂ +
          2 * M * (δ_k * landauKer n t₂ + landauKer n t₁ * δ_k + 4 * δ_k * landauKer n t₁ * landauKer n t₂) := by
      intro t₁ t₂
      refine (intervalIntegral.integral_congr
        (g := fun t₃ => (ε / 2 * landauKer n t₁ * landauKer n t₂ + 2 * M * δ_k * landauKer n t₂ +
            2 * M * δ_k * landauKer n t₁) * landauKer n t₃ +
          2 * M * δ_k * landauKer n t₁ * landauKer n t₂) fun t₃ _ => by ring).trans ?_
      rw [landauKer_integral_affine]; ring
    simp_rw [hi3]
    have hi2 : ∀ t₁, ∫ t₂ in (-2 : ℝ)..2,
        ((ε / 2) * landauKer n t₁ * landauKer n t₂ +
          2 * M * (δ_k * landauKer n t₂ + landauKer n t₁ * δ_k + 4 * δ_k * landauKer n t₁ * landauKer n t₂)) =
        (ε / 2) * landauKer n t₁ + 2 * M * (δ_k + 4 * δ_k * landauKer n t₁ + 4 * δ_k * landauKer n t₁) := by
      intro t₁
      refine (intervalIntegral.integral_congr
        (g := fun t₂ => (ε / 2 * landauKer n t₁ + 2 * M * δ_k + 8 * M * δ_k * landauKer n t₁) *
            landauKer n t₂ + 2 * M * δ_k * landauKer n t₁) fun t₂ _ => by ring).trans ?_
      rw [landauKer_integral_affine]; ring
    simp_rw [hi2]
    refine (intervalIntegral.integral_congr
      (g := fun t₁ => (ε / 2 + 16 * M * δ_k) * landauKer n t₁ + 2 * M * δ_k) fun t₁ _ => by ring).trans ?_
    rw [landauKer_integral_affine]; ring
  have h1 : |conv3D n h x y z - h (x, y, z)| ≤ ε / 2 + 24 * M * δ_k := by
    rw [hshift, hconst, ← hRHS_eval]
    refine abs_triple_integral_sub_le
      (F := fun t₁ t₂ t₃ =>
        h (x - t₁, y - t₂, z - t₃) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃)
      (G := fun t₁ t₂ t₃ => h (x, y, z) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃)
      (B := fun t₁ t₂ t₃ => (ε / 2) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ +
        2 * M * (δ_k * landauKer n t₂ * landauKer n t₃ +
          landauKer n t₁ * δ_k * landauKer n t₃ + landauKer n t₁ * landauKer n t₂ * δ_k))
      (by fun_prop) (by fun_prop) (by fun_prop) ?_
    intro t₁ ht₁ t₂ ht₂ t₃ ht₃
    rw [show h (x - t₁, y - t₂, z - t₃) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ -
        h (x, y, z) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃ =
        (h (x - t₁, y - t₂, z - t₃) - h (x, y, z)) * landauKer n t₁ * landauKer n t₂ * landauKer n t₃
        by ring,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (hK_nn t₁ ht₁), abs_of_nonneg (hK_nn t₂ ht₂),
      abs_of_nonneg (hK_nn t₃ ht₃)]
    exact hpt t₁ ht₁ t₂ ht₂ t₃ ht₃
  have h2 : 24 * M * δ_k ≤ ε / 2 := by
    dsimp [δ_k]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-! ### `alphaVal` and `betaVal` as integrals of tensor sums -/

private lemma integral_mul_tensor₂ {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℝ) (d : κ → ℝ)
    {a₁ a₂ : ι → ℝ → ℝ} {b₁ b₂ : κ → ℝ → ℝ}
    (ha₁ : ∀ j, Continuous (a₁ j)) (ha₂ : ∀ j, Continuous (a₂ j))
    (hb₁ : ∀ k, Continuous (b₁ k)) (hb₂ : ∀ k, Continuous (b₂ k)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (∑ j, c j * a₁ j x * a₂ j y) * (∑ k, d k * b₁ k x * b₂ k y) =
      ∑ j, ∑ k, c j * d k * (∫ t in (0 : ℝ)..1, a₁ j t * b₁ k t) *
        (∫ t in (0 : ℝ)..1, a₂ j t * b₂ k t) := by
  have hsum : ∀ (F : ι → κ → ℝ → ℝ), (∀ j k, Continuous (F j k)) →
      ∫ t in (0 : ℝ)..1, ∑ j, ∑ k, F j k t = ∑ j, ∑ k, ∫ t in (0 : ℝ)..1, F j k t := fun F hF => by
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ =>
        intervalIntegral.integral_finsetSum fun k _ => (hF j k).intervalIntegrable _ _
    · exact fun j _ => (continuous_finsetSum _ fun k _ => hF j k).intervalIntegrable _ _
  have hexp : ∀ x y, (∑ j, c j * a₁ j x * a₂ j y) * (∑ k, d k * b₁ k x * b₂ k y) =
      ∑ j, ∑ k, c j * d k * (a₁ j x * b₁ k x) * (a₂ j y * b₂ k y) := fun x y => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hin : ∀ x, ∫ y in (0 : ℝ)..1, (∑ j, c j * a₁ j x * a₂ j y) * (∑ k, d k * b₁ k x * b₂ k y) =
      ∑ j, ∑ k, c j * d k * (∫ t in (0 : ℝ)..1, a₂ j t * b₂ k t) * (a₁ j x * b₁ k x) := fun x => by
    simp_rw [hexp]
    rw [hsum (fun j k y => c j * d k * (a₁ j x * b₁ k x) * (a₂ j y * b₂ k y))
      fun j k => continuous_const.mul ((ha₂ j).mul (hb₂ k))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [hin]
  rw [hsum (fun j k x => c j * d k * (∫ t in (0 : ℝ)..1, a₂ j t * b₂ k t) * (a₁ j x * b₁ k x))
    fun j k => continuous_const.mul ((ha₁ j).mul (hb₁ k))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]; ring

private lemma integral_sq_tensor₃ {ι : Type*} [Fintype ι] (c : ι → ℝ) {f : ι → Fin 3 → ℝ → ℝ}
    (hf : ∀ j i, Continuous (f j i)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        (∑ j, c j * f j 0 x * f j 1 y * f j 2 z) ^ 2 =
      ∑ j, ∑ k, c j * c k * ∏ i : Fin 3, ∫ t in (0 : ℝ)..1, f j i t * f k i t := by
  have h : ∀ x, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        (∑ j, c j * f j 0 x * f j 1 y * f j 2 z) ^ 2 =
      ∑ j, ∑ k, c j * c k * (∫ t in (0 : ℝ)..1, f j 1 t * f k 1 t) *
        (∫ t in (0 : ℝ)..1, f j 2 t * f k 2 t) * (f j 0 x * f k 0 x) := fun x => by
    simp_rw [sq]
    rw [integral_mul_tensor₂ (fun j => c j * f j 0 x) (fun j => c j * f j 0 x)
      (fun j => hf j 1) (fun j => hf j 2) (fun j => hf j 1) (fun j => hf j 2)]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h]
  have hi : ∀ j k, IntervalIntegrable (fun x => c j * c k *
      (∫ t in (0 : ℝ)..1, f j 1 t * f k 1 t) * (∫ t in (0 : ℝ)..1, f j 2 t * f k 2 t) *
      (f j 0 x * f k 0 x)) volume 0 1 := fun j k =>
    (continuous_const.mul ((hf j 0).mul (hf k 0))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun j _ => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ fun k _ => hi j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum fun k _ => hi j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, Fin.prod_univ_three]; ring

private lemma betaVal_eq_integral {J K : ℕ} (c : Fin J → ℝ) (f : Fin J → Fin 3 → ℝ → ℝ)
    (d : Fin K → ℝ) (g : Fin K → Fin 2 → ℝ → ℝ) (i : Fin 3)
    (hf : ∀ j l, Continuous (deriv (f j l))) (hg : ∀ a l, Continuous (deriv (g a l))) :
    betaVal c f d g i = ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (2 * (∑ j, c j * f j i 0 * deriv (f j (coordPair i).1) u * deriv (f j (coordPair i).2) v) *
          (∑ a, d a * deriv (g a 0) u * deriv (g a 1) v) -
        (∑ a, d a * deriv (g a 0) u * deriv (g a 1) v) ^ 2) := by
  -- `2 M N - N² = (2 M - N) N`, and `2 M - N` is one tensor sum over `Fin J ⊕ Fin K`
  have h := integral_mul_tensor₂
    (Sum.elim (fun j => 2 * (c j * f j i 0)) (fun a => -d a)) d
    (a₁ := Sum.elim (fun j => deriv (f j (coordPair i).1)) (fun a => deriv (g a 0)))
    (a₂ := Sum.elim (fun j => deriv (f j (coordPair i).2)) (fun a => deriv (g a 1)))
    (b₁ := fun a => deriv (g a 0)) (b₂ := fun a => deriv (g a 1))
    (Sum.rec (fun j => hf j _) (fun a => hg a _)) (Sum.rec (fun j => hf j _) (fun a => hg a _))
    (fun a => hg a _) (fun a => hg a _)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h
  have e1 : (∑ j, ∑ a, 2 * (c j * f j i 0) * d a *
        (∫ t in (0 : ℝ)..1, deriv (f j (coordPair i).1) t * deriv (g a 0) t) *
        (∫ t in (0 : ℝ)..1, deriv (f j (coordPair i).2) t * deriv (g a 1) t)) =
      2 * ∑ j, ∑ a, c j * d a * f j i 0 *
        (∫ t in (0 : ℝ)..1, deriv (f j (coordPair i).1) t * deriv (g a 0) t) *
        (∫ t in (0 : ℝ)..1, deriv (f j (coordPair i).2) t * deriv (g a 1) t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [neg_mul, Finset.sum_neg_distrib] at h
  rw [e1, ← sub_eq_add_neg] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · rfl
  · refine intervalIntegral.integral_congr fun u _ =>
      intervalIntegral.integral_congr fun v _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

/-! ### Main theorem: `exists_smoothTensorSystem` -/

set_option maxHeartbeats 4000000 in
-- The construction is one long declaration with many interdependent local definitions.
/-- Existence of a smooth tensor-product sieve system (Polymath8b Theorem 3.14). -/
theorem exists_smoothTensorSystem (w : Variational.VariationalWitness) (ϑ : ℝ)
    (hϑ_pos : 0 < ϑ) (hϑ_lt : ϑ < 1)
    (h_ratio : 2 * Variational.funcI w.F < ϑ * Variational.funcJ w.F) :
    Nonempty (SmoothTensorSystem ϑ) := by
  obtain ⟨F₃, δ₂, hδ₂_pos, hδ₂_lt, hF₃_cd, hF₃_supp, hF₃_symm, hF₃_vanish, hI₃_pos, h_ratio₃⟩ :=
    exists_regularized_witness w ϑ hϑ_pos hϑ_lt h_ratio
  set R₀ : ℝ := ϑ / 2 with hR₀_def
  set R : ℝ := (3 / 4) * R₀
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_lt : R₀ < 1 / 2 := by rw [hR₀_def]; linarith
  have hR_pos : 0 < R := by positivity
  have hR_lt1 : R < 1 := by dsimp [R]; linarith
  have hF₃_c : Continuous F₃ := hF₃_cd.continuous
  -- Margin function `M (x, y) := ∫ z in (0 : ℝ)..1, F₃ (x, y, z) = ∫ z : ℝ, F₃ (x, y, z)`
  let M : ℝ × ℝ → ℝ := fun q => ∫ z in (0 : ℝ)..1, F₃ (q.1, q.2, z)
  have hM_eq_univ : ∀ x y : ℝ, M (x, y) = ∫ z : ℝ, F₃ (x, y, z) := fun x y => by
    dsimp [M]; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]; symm; by_contra hne
      have ⟨h1, h2, h3, h4⟩ := hF₃_supp (x, y, z) hne
      exact hz ⟨by linarith, by linarith⟩
  have hM_c : Continuous M :=
    continuous_intervalIntegral_param
      (hF₃_c.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hM_supp : ∀ q : ℝ × ℝ, M q ≠ 0 →
      δ₂ / 2 ≤ q.1 ∧ δ₂ / 2 ≤ q.2 ∧ q.1 + q.2 ≤ (3 / 2) * R₀ - δ₂ / 2 := fun q hq => by
    by_contra hbad; apply hq; rw [hM_eq_univ]
    apply integral_eq_zero_of_ae; filter_upwards with z
    by_contra hne; have ⟨h1, h2, h3, h4⟩ := hF₃_supp (q.1, q.2, z) hne
    exact hbad ⟨h1, h2, by linarith⟩
  obtain ⟨CM, hCM⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hM_c.continuousOn
  have hCM0 : 0 ≤ CM := (norm_nonneg _).trans (hCM (0, 0) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
  have hM_bdd : ∀ q : ℝ × ℝ, |M q| ≤ CM := fun q => by
    by_cases hq : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    · simpa [Real.norm_eq_abs] using hCM q hq
    · have h0 : M q = 0 := by
        by_contra hne; have ⟨h1, h2, h3⟩ := hM_supp q hne
        exact hq ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      simp [h0, hCM0]
  -- Rewrite `I₃` and `J₃` as iterated interval integrals on `[0, 1]`
  set I₃ : ℝ := ∫ p : ℝ × ℝ × ℝ, (F₃ p) ^ 2
  set J₃ : ℝ := 3 * ∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..(R - x), (M (x, y)) ^ 2
  have hI₃_iter : I₃ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (F₃ (x, y, z)) ^ 2 := by
    have hF₃_sq_int : Integrable (fun p : ℝ × ℝ × ℝ => (F₃ p) ^ 2) volume := by
      let B : Set (ℝ × ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      have hBc : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hcs : HasCompactSupport (fun p : ℝ × ℝ × ℝ => (F₃ p) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact hBc fun p hp => by
          have ⟨h1, h2, h3, h4⟩ := hF₃_supp p (fun h0 => hp (by simp [h0]))
          exact ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      exact (hF₃_c.pow 2).integrable_of_hasCompactSupport hcs
    have hind : (fun p : ℝ × ℝ × ℝ => (F₃ p) ^ 2) =
        (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)).indicator
          (fun p => (F₃ p) ^ 2) := by
      ext p; by_cases hp : p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; by_contra hne
        have ⟨h1, h2, h3, h4⟩ := hF₃_supp p (fun h0 => hne (by simp [h0]))
        exact hp ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    change ∫ p : ℝ × ℝ × ℝ, (F₃ p) ^ 2 = _
    conv_lhs => rw [hind]
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← hind, ← Measure.volume_eq_prod])]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hi2 : Integrable (fun q : ℝ × ℝ =>
          (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)).indicator
            (fun p => (F₃ p) ^ 2) (x, q)) (volume.prod volume) := by
        rw [← hind]
        exact (hF₃_c.comp (continuous_const.prodMk continuous_id) |>.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) fun q hq => by
            have ⟨h1, h2, h3, h4⟩ := hF₃_supp (x, q.1, q.2) (fun h0 => hq (by simp [h0]))
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      dsimp only
      rw [Measure.volume_eq_prod, integral_prod _ hi2,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ Set.Ioc (0 : ℝ) 1
        · have hmem : (x, y, z) ∈ Set.Ioc (0 : ℝ) 1 ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) :=
            ⟨hx, hy, hz⟩
          dsimp only
          rw [Set.indicator_of_mem hz, Set.indicator_of_mem hmem]
        · have hmem : (x, y, z) ∉ Set.Ioc (0 : ℝ) 1 ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) :=
            fun h => hz h.2.2
          dsimp only
          rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hmem]
      · rw [Set.indicator_of_notMem hy]
        exact integral_eq_zero_of_ae (ae_of_all _ fun z =>
          Set.indicator_of_notMem (fun (h : (x, y, z) ∈
            Set.Ioc (0 : ℝ) 1 ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)) => hy h.2.1) _)
    · rw [Set.indicator_of_notMem hx]
      exact integral_eq_zero_of_ae (ae_of_all _ fun q =>
        Set.indicator_of_notMem (fun (h : (x, q) ∈
          Set.Ioc (0 : ℝ) 1 ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)) => hx h.1) _)
  have hJ₃_lt : I₃ < J₃ := by
    have : J₃ = 3 * ∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..(R - x), (∫ z : ℝ, F₃ (x, y, z)) ^ 2 := by
      dsimp [J₃]; simp_rw [← hM_eq_univ]
    rw [this]; exact h_ratio₃
  -- Helper: continuity of `x ↦ ∫ y in 0..(a - x), (M (x, y)) ^ 2` via linear substitution
  have hc_int : ∀ a : ℝ, Continuous (fun x => ∫ y in (0 : ℝ)..(a - x), (M (x, y)) ^ 2) := fun a => by
    have heq : (fun x => ∫ y in (0 : ℝ)..(a - x), (M (x, y)) ^ 2) =
        fun x => (a - x) * ∫ t in (0 : ℝ)..1, (M (x, (a - x) * t)) ^ 2 := by
      ext x
      have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun y => (M (x, y)) ^ 2) (a - x)
      simp only [mul_zero, mul_one, smul_eq_mul] at h
      exact h.symm
    rw [heq]
    exact (continuous_const.sub continuous_id).mul
      (continuous_intervalIntegral_param
        ((hM_c.comp (continuous_fst.prodMk
          ((continuous_const.sub continuous_fst).mul continuous_snd))).pow 2))
  have hM_sec : ∀ x : ℝ, Continuous (fun y => (M (x, y)) ^ 2) := fun x =>
    (hM_c.comp (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x, y)))).pow 2
  -- Shrink `R` to `R - 2 * γ` keeping strict inequality
  set gap : ℝ := J₃ - I₃
  have hgap_pos : 0 < gap := sub_pos.mpr hJ₃_lt
  set γ : ℝ := min (R / 8) (gap / (24 * R * (CM ^ 2 + 1)))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ_le_R : γ ≤ R / 8 := min_le_left _ _
  have hJ_shrink : I₃ + gap / 2 <
      3 * ∫ x in (0 : ℝ)..(R - 2 * γ), ∫ y in (0 : ℝ)..(R - 2 * γ - x), (M (x, y)) ^ 2 := by
    have hloss : (∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..(R - x), (M (x, y)) ^ 2) -
        (∫ x in (0 : ℝ)..(R - 2 * γ), ∫ y in (0 : ℝ)..(R - 2 * γ - x), (M (x, y)) ^ 2) ≤
        4 * γ * R * CM ^ 2 := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hc_int R |>.intervalIntegrable (μ := volume) 0 (R - 2 * γ))
        (hc_int R |>.intervalIntegrable (μ := volume) (R - 2 * γ) R)
      have htail : ∫ x in (R - 2 * γ)..R, ∫ y in (0 : ℝ)..(R - x), (M (x, y)) ^ 2 ≤
          2 * γ * R * CM ^ 2 := by
        calc _ ≤ ∫ _ in (R - 2 * γ)..R, (R * CM ^ 2) :=
              intervalIntegral.integral_mono_on (by linarith)
                ((hc_int R).intervalIntegrable _ _) intervalIntegrable_const fun x hx => by
                calc ∫ y in (0 : ℝ)..(R - x), (M (x, y)) ^ 2
                    ≤ ∫ _ in (0 : ℝ)..(R - x), CM ^ 2 :=
                      intervalIntegral.integral_mono_on (by linarith [hx.2])
                        ((hM_c.comp (continuous_const.prodMk continuous_id) |>.pow 2).intervalIntegrable _ _)
                        intervalIntegrable_const fun y _ => by
                          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_bdd _) 2
                  _ = (R - x) * CM ^ 2 := by simp
                  _ ≤ R * CM ^ 2 := mul_le_mul_of_nonneg_right (by linarith [hx.1]) (sq_nonneg _)
          _ = 2 * γ * R * CM ^ 2 := by simp; ring
      have hmain : (∫ x in (0 : ℝ)..(R - 2 * γ), ∫ y in (0 : ℝ)..(R - x), (M (x, y)) ^ 2) -
          (∫ x in (0 : ℝ)..(R - 2 * γ), ∫ y in (0 : ℝ)..(R - 2 * γ - x), (M (x, y)) ^ 2) ≤
          2 * γ * R * CM ^ 2 := by
        rw [← intervalIntegral.integral_sub ((hc_int R).intervalIntegrable _ _)
          ((hc_int (R - 2 * γ)).intervalIntegrable _ _)]
        calc _ ≤ ∫ _ in (0 : ℝ)..(R - 2 * γ), (2 * γ * CM ^ 2) :=
              intervalIntegral.integral_mono_on (by linarith)
                (((hc_int R).sub (hc_int (R - 2 * γ))).intervalIntegrable _ _)
                intervalIntegrable_const fun x hx => by
                have hsp := intervalIntegral.integral_add_adjacent_intervals
                  ((hM_sec x).intervalIntegrable (μ := volume) 0 (R - 2 * γ - x))
                  ((hM_sec x).intervalIntegrable (μ := volume) (R - 2 * γ - x) (R - x))
                simp only [Pi.sub_apply]
                rw [show (∫ y in (0 : ℝ)..(R - x), (M (x, y)) ^ 2) -
                    ∫ y in (0 : ℝ)..(R - 2 * γ - x), (M (x, y)) ^ 2 =
                    ∫ y in (R - 2 * γ - x)..(R - x), (M (x, y)) ^ 2 by linarith]
                calc _ ≤ ∫ _ in (R - 2 * γ - x)..(R - x), CM ^ 2 :=
                      intervalIntegral.integral_mono_on (by linarith)
                        ((hM_sec x).intervalIntegrable _ _)
                        intervalIntegrable_const fun y _ => by
                          show (M (x, y)) ^ 2 ≤ CM ^ 2
                          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_bdd _) 2
                  _ = 2 * γ * CM ^ 2 := by
                      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ = (R - 2 * γ) * (2 * γ * CM ^ 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          _ ≤ 2 * γ * R * CM ^ 2 := by
              nlinarith [mul_nonneg (mul_nonneg hγ_pos.le hγ_pos.le) (sq_nonneg CM)]
      linarith
    have hγ_gap : 12 * γ * R * CM ^ 2 < gap / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 24 * R * (CM ^ 2 + 1))).mp (min_le_right _ _ : γ ≤ _)
      have : 0 < γ * R := mul_pos hγ_pos hR_pos
      nlinarith [sq_nonneg CM]
    dsimp [J₃, gap] at *; linarith
  -- Smooth cutoff `χ(x + y)` for the auxiliary 2D function `M₀`
  let χ : ℝ → ℝ := fun t => 1 - smoothStep (R - 2 * γ) (R - γ) t
  let M₀ : ℝ × ℝ → ℝ := fun q => χ (q.1 + q.2) * M q
  have hM₀_c : Continuous M₀ :=
    ((contDiff_const.sub (smoothStep_contDiff _ _)).continuous.comp
      (continuous_fst.add continuous_snd)).mul hM_c
  have hM₀_supp : ∀ q : ℝ × ℝ, M₀ q ≠ 0 →
      δ₂ / 2 ≤ q.1 ∧ δ₂ / 2 ≤ q.2 ∧ q.1 + q.2 < R - γ := fun q hq => by
    have hχne : χ (q.1 + q.2) ≠ 0 := fun h0 => hq (by simp [M₀, h0])
    have hMne : M q ≠ 0 := fun h0 => hq (by simp [M₀, h0])
    have ⟨h1, h2, _⟩ := hM_supp q hMne
    refine ⟨h1, h2, ?_⟩
    by_contra hge; push Not at hge
    exact hχne (by dsimp [χ]; rw [smoothStep_eq_one (by linarith) hge, sub_self])
  -- Target lower bound `J₀ := 3 * ∫_{[0,1]²} (2 * M * M₀ - M₀²) > I₃ + gap / 2`
  set J₀ : ℝ := 3 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2)
  have hJ₀_gt : I₃ + gap / 2 < J₀ := by
    have hpt : ∀ x y : ℝ, 0 ≤ 2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2 := fun x y => by
      dsimp [M₀, χ]
      have h0 : 0 ≤ smoothStep (R - 2 * γ) (R - γ) (x + y) := smoothStep_nonneg _ _ _
      have h1 : smoothStep (R - 2 * γ) (R - γ) (x + y) ≤ 1 := smoothStep_le_one _ _ _
      nlinarith [sq_nonneg (M (x, y))]
    have hpt_eq : ∀ x y : ℝ, x + y ≤ R - 2 * γ →
        2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2 = (M (x, y)) ^ 2 := fun x y hxy => by
      dsimp [M₀, χ]; rw [smoothStep_eq_zero (by linarith) hxy]; ring
    have hcont_I : Continuous (fun p : ℝ × ℝ => 2 * M p * M₀ p - (M₀ p) ^ 2) :=
      ((continuous_const.mul hM_c).mul hM₀_c).sub (hM₀_c.pow 2)
    have hsub : ∫ x in (0 : ℝ)..(R - 2 * γ), ∫ y in (0 : ℝ)..(R - 2 * γ - x), (M (x, y)) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2) := by
      have hco : Continuous (fun x => ∫ y in (0 : ℝ)..1, (2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2)) :=
        continuous_intervalIntegral_param hcont_I
      have hco_s : Continuous (fun x => ∫ y in (0 : ℝ)..(R - 2 * γ - x), (M (x, y)) ^ 2) :=
        hc_int (R - 2 * γ)
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hco.intervalIntegrable (μ := volume) 0 (R - 2 * γ)) (hco.intervalIntegrable (μ := volume) (R - 2 * γ) 1)
      have hnn : 0 ≤ ∫ x in (R - 2 * γ)..1, ∫ y in (0 : ℝ)..1, (2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ =>
          intervalIntegral.integral_nonneg (by norm_num) fun y _ => hpt x y
      have hle : ∫ x in (0 : ℝ)..(R - 2 * γ), ∫ y in (0 : ℝ)..(R - 2 * γ - x), (M (x, y)) ^ 2 ≤
          ∫ x in (0 : ℝ)..(R - 2 * γ), ∫ y in (0 : ℝ)..1, (2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hco_s.intervalIntegrable _ _) (hco.intervalIntegrable _ _) fun x hx => ?_
        have hsec : Continuous (fun y => 2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2) :=
          hcont_I.comp (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x, y)))
        have hiy := intervalIntegral.integral_add_adjacent_intervals
          (hsec.intervalIntegrable (μ := volume) 0 (R - 2 * γ - x))
          (hsec.intervalIntegrable (μ := volume) (R - 2 * γ - x) 1)
        have hnn_y : 0 ≤ ∫ y in (R - 2 * γ - x)..1, (2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2) :=
          intervalIntegral.integral_nonneg (by linarith [hx.1]) fun y _ => hpt x y
        have heq_y : ∫ y in (0 : ℝ)..(R - 2 * γ - x), (M (x, y)) ^ 2 =
            ∫ y in (0 : ℝ)..(R - 2 * γ - x), (2 * M (x, y) * M₀ (x, y) - (M₀ (x, y)) ^ 2) :=
          intervalIntegral.integral_congr fun y hy => by
            rw [Set.uIcc_of_le (by linarith [hx.2])] at hy
            exact (hpt_eq x y (by linarith [hy.2])).symm
        linarith
      linarith
    dsimp [J₀]; linarith
  -- Symmetry helpers for `F₃`
  have hF₃_swap12 : ∀ x y z : ℝ, F₃ (y, x, z) = F₃ (x, y, z) := hF₃_symm.1
  have hF₃_swap23 : ∀ x y z : ℝ, F₃ (x, z, y) = F₃ (x, y, z) := hF₃_symm.2
  -- Step 1: Construct the auxiliary 2D tensor system `(K, d, g, Sg)` approximating `M₀`
  have hM₀_bdd : ∀ q : ℝ × ℝ, |M₀ q| ≤ CM := fun q => by
    have h0 : 0 ≤ χ (q.1 + q.2) := by
      dsimp [χ]; linarith [smoothStep_le_one (R - 2 * γ) (R - γ) (q.1 + q.2)]
    have h1 : χ (q.1 + q.2) ≤ 1 := by
      dsimp [χ]; linarith [smoothStep_nonneg (R - 2 * γ) (R - γ) (q.1 + q.2)]
    calc |χ (q.1 + q.2) * M q| = χ (q.1 + q.2) * |M q| := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ 1 * CM := mul_le_mul h1 (hM_bdd q) (abs_nonneg _) zero_le_one
      _ = CM := one_mul _
  set ε_g : ℝ := min 1 (gap / (144 * (CM + 1)))
  have hε_g_pos : 0 < ε_g := lt_min zero_lt_one (by positivity)
  set δ_g : ℝ := min (γ / 4) (δ₂ / 16)
  have hδ_g_pos : 0 < δ_g := lt_min (by positivity) (by positivity)
  set M_g : ℕ := Nat.ceil (2 / δ_g) + 2
  have hM_g_ge : 1 ≤ M_g := by omega
  have hM_g_cov : 1 ≤ (M_g : ℝ) * δ_g - δ_g / 4 := by
    have hceil : 2 / δ_g ≤ (Nat.ceil (2 / δ_g) : ℝ) := Nat.le_ceil _
    have hmul : 2 ≤ (Nat.ceil (2 / δ_g) : ℝ) * δ_g := (div_le_iff₀ hδ_g_pos).mp hceil
    have : (M_g : ℝ) = (Nat.ceil (2 / δ_g) : ℝ) + 2 := by push_cast [M_g]; ring
    rw [this]; nlinarith
  let φ_g : Fin M_g → ℝ → ℝ := partUnit δ_g M_g
  let kept_g : Finset (Fin M_g × Fin M_g) := Finset.univ.filter fun p =>
    δ₂ / 2 ≤ ((p.1.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4 ∧
    δ₂ / 2 ≤ ((p.2.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4 ∧
    max ((p.1.val : ℝ) * δ_g - δ_g / 4) 0 + max ((p.2.val : ℝ) * δ_g - δ_g / 4) 0 < R - γ
  have hΨ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (∑ p ∈ kept_g, φ_g p.1 x * φ_g p.2 y) * M₀ (x, y) = M₀ (x, y) := by
    intro x hx y hy
    by_cases h0 : M₀ (x, y) = 0
    · simp [h0]
    · have ⟨hx0, hy0, hxy⟩ := hM₀_supp (x, y) h0
      have hsum : ∑ p ∈ kept_g, φ_g p.1 x * φ_g p.2 y =
          ∑ p : Fin M_g × Fin M_g, φ_g p.1 x * φ_g p.2 y := by
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        by_contra hne
        have h1ne : φ_g p.1 x ≠ 0 := fun h => hne (by simp [h])
        have h2ne : φ_g p.2 y ≠ 0 := fun h => hne (by simp [h])
        have hu1 : x < ((p.1.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4 := by
          by_contra hc; push Not at hc; exact h1ne (partUnit_zero_of_ge hδ_g_pos p.1 hc)
        have hu2 : y < ((p.2.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4 := by
          by_contra hc; push Not at hc; exact h2ne (partUnit_zero_of_ge hδ_g_pos p.2 hc)
        have hl1 : max ((p.1.val : ℝ) * δ_g - δ_g / 4) 0 ≤ x := by
          refine max_le ?_ hx.1
          by_cases hpa : p.1.val = 0
          · simp [hpa]; linarith
          · by_contra hc; push Not at hc
            exact h1ne (partUnit_zero_of_le hδ_g_pos p.1 (Nat.pos_of_ne_zero hpa) hc.le)
        have hl2 : max ((p.2.val : ℝ) * δ_g - δ_g / 4) 0 ≤ y := by
          refine max_le ?_ hy.1
          by_cases hpb : p.2.val = 0
          · simp [hpb]; linarith
          · by_contra hc; push Not at hc
            exact h2ne (partUnit_zero_of_le hδ_g_pos p.2 (Nat.pos_of_ne_zero hpb) hc.le)
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, by linarith, by linarith⟩)
      rw [hsum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [partUnit_sum_eq_one hδ_g_pos hM_g_ge hM_g_cov hx.2,
          partUnit_sum_eq_one hδ_g_pos hM_g_ge hM_g_cov hy.2]
      ring
  have hφ_g_bdd : ∀ a t, |φ_g a t| ≤ 1 := fun a t => by
    unfold φ_g partUnit; split_ifs
    · rw [abs_le]
      exact ⟨by linarith [smoothStep_le_one (δ_g - δ_g / 4) (δ_g + δ_g / 4) t],
             by linarith [smoothStep_nonneg (δ_g - δ_g / 4) (δ_g + δ_g / 4) t]⟩
    · rw [abs_le]
      exact ⟨by linarith [smoothStep_nonneg ((a.val : ℝ) * δ_g - δ_g / 4) ((a.val : ℝ) * δ_g + δ_g / 4) t,
                          smoothStep_le_one ((a.val + 1 : ℕ) * δ_g - δ_g / 4) ((a.val + 1 : ℕ) * δ_g + δ_g / 4) t],
             by linarith [smoothStep_le_one ((a.val : ℝ) * δ_g - δ_g / 4) ((a.val : ℝ) * δ_g + δ_g / 4) t,
                          smoothStep_nonneg ((a.val + 1 : ℕ) * δ_g - δ_g / 4) ((a.val + 1 : ℕ) * δ_g + δ_g / 4) t]⟩
  obtain ⟨m_g, hm_g⟩ := conv2D_uniform_tendsto hM₀_c
    (fun p hp => by
      by_contra hne; have ⟨h1, h2, h3⟩ := hM₀_supp p hne
      rcases hp with h | h | h | h <;> linarith)
    (ε := ε_g / ((kept_g.card : ℝ) + 1)) (by positivity)
  obtain ⟨L_g, coeff_g, degX_g, degS_g, hexp_g⟩ := landauKer_poly_expand m_g
  let Idx_g := kept_g × Fin L_g × Fin L_g
  let e_g : Fin (Fintype.card Idx_g) ≃ Idx_g := (Fintype.equivFin Idx_g).symm
  let d : Fin (Fintype.card Idx_g) → ℝ := fun a =>
    let p := e_g a
    coeff_g p.2.1 * coeff_g p.2.2 *
      ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, M₀ (s, t) * s ^ degS_g p.2.1 * t ^ degS_g p.2.2
  let g : Fin (Fintype.card Idx_g) → Fin 2 → ℝ → ℝ := fun a l t =>
    let p := e_g a
    match l with
    | 0 => leftCutoff t * ∫ s in (1 : ℝ)..t, φ_g p.1.1.1 s * s ^ degX_g p.2.1
    | 1 => leftCutoff t * ∫ s in (1 : ℝ)..t, φ_g p.1.1.2 s * s ^ degX_g p.2.2
  let Sg : Fin (Fintype.card Idx_g) → Fin 2 → ℝ := fun a l =>
    let p := e_g a
    match l with
    | 0 => ((p.1.1.1.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4
    | 1 => ((p.1.1.2.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4
  have hSg_nn : ∀ a l, 0 ≤ Sg a l := fun a l => by
    fin_cases l <;> (dsimp [Sg]; positivity)
  have hSg_sum : ∀ a, Sg a 0 + Sg a 1 < R := fun a => by
    have hmem := Finset.mem_filter.mp (e_g a).1.2
    have hδ_g_γ : δ_g ≤ γ / 4 := min_le_left _ _
    have hδ_g_δ₂ : δ_g ≤ δ₂ / 16 := min_le_right _ _
    have hpos1 : 0 ≤ ((e_g a).1.1.1.val : ℝ) * δ_g - δ_g / 4 := by
      have : ((e_g a).1.1.1.val + 1 : ℕ) * δ_g + δ_g / 4 =
          ((e_g a).1.1.1.val : ℝ) * δ_g - δ_g / 4 + (3 / 2) * δ_g := by push_cast; ring
      linarith [hmem.2.1]
    have hpos2 : 0 ≤ ((e_g a).1.1.2.val : ℝ) * δ_g - δ_g / 4 := by
      have : ((e_g a).1.1.2.val + 1 : ℕ) * δ_g + δ_g / 4 =
          ((e_g a).1.1.2.val : ℝ) * δ_g - δ_g / 4 + (3 / 2) * δ_g := by push_cast; ring
      linarith [hmem.2.2.1]
    have hm := hmem.2.2.2
    rw [max_eq_left hpos1, max_eq_left hpos2] at hm
    dsimp [Sg]; push_cast; linarith
  have hg_smooth : ∀ a l, ContDiff ℝ ∞ (g a l) := fun a l => by
    fin_cases l <;>
      exact leftCutoff_contDiff.mul (contDiff_integral_from_one
        ((partUnit_contDiff _ _ _).mul (contDiff_id.pow _)))
  have hg_supp_le : ∀ a l t, Sg a l < t → g a l t = 0 := fun a l t ht => by
    have hSg1 : ∀ l', Sg a l' < 1 := fun l' => by
      have h1 := hSg_sum a
      have h2 := hSg_nn a 0
      have h3 := hSg_nn a 1
      fin_cases l'
      · show Sg a 0 < 1
        linarith
      · show Sg a 1 < 1
        linarith
    have haux : ∀ (u : Fin M_g) (k : ℕ), ((u.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4 < 1 →
        ((u.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4 < t →
        ∫ s in (1 : ℝ)..t, φ_g u s * s ^ k = 0 := fun u k h1u hlt => by
      rcases le_total 1 t with h1t | ht1
      · rw [intervalIntegral.integral_of_le h1t]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
          have h' : ((u.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4 ≤ s := by linarith [hs.1]
          rw [show φ_g u s = 0 from partUnit_zero_of_ge hδ_g_pos u h', zero_mul]
      · rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le ht1]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
          have h' : ((u.val + 1 : ℕ) : ℝ) * δ_g + δ_g / 4 ≤ s := by linarith [hs.1]
          rw [show φ_g u s = 0 from partUnit_zero_of_ge hδ_g_pos u h', zero_mul]
    fin_cases l
    · change leftCutoff t * ∫ s in (1 : ℝ)..t, φ_g (e_g a).1.1.1 s * s ^ degX_g (e_g a).2.1 = 0
      rw [haux _ _ (hSg1 0) ht, mul_zero]
    · change leftCutoff t * ∫ s in (1 : ℝ)..t, φ_g (e_g a).1.1.2 s * s ^ degX_g (e_g a).2.2 = 0
      rw [haux _ _ (hSg1 1) ht, mul_zero]
  have hg_compact : ∀ a l, HasCompactSupport (g a l) := fun a l =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := Sg a l)) fun t ht => by
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        apply ht; fin_cases l <;> (dsimp [g]; rw [leftCutoff_zero hlt.le, zero_mul])
      · by_contra hgt; push Not at hgt
        exact ht (hg_supp_le a l t hgt)
  have hderiv_g : ∀ a l t, 0 ≤ t →
      deriv (g a l) t = match l with
        | 0 => φ_g (e_g a).1.1.1 t * t ^ degX_g (e_g a).2.1
        | 1 => φ_g (e_g a).1.1.2 t * t ^ degX_g (e_g a).2.2 := by
    intro a l t ht
    have haux : ∀ (u : Fin M_g) (k : ℕ),
        deriv (fun r => leftCutoff r * ∫ s in (1 : ℝ)..r, φ_g u s * s ^ k) t = φ_g u t * t ^ k := by
      intro u k
      have hev : (fun r => leftCutoff r * ∫ s in (1 : ℝ)..r, φ_g u s * s ^ k) =ᶠ[𝓝 t]
          fun r => ∫ s in (1 : ℝ)..r, φ_g u s * s ^ k := by
        filter_upwards [Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < t)] with r hr
        rw [leftCutoff_one hr.le, one_mul]
      rw [hev.deriv_eq]
      exact (intervalIntegral.integral_hasDerivAt_right
        (((partUnit_contDiff _ _ _).continuous.mul (continuous_pow _)).intervalIntegrable 1 t)
        (((partUnit_contDiff _ _ _).continuous.mul (continuous_pow _)).stronglyMeasurableAtFilter _ _)
        (((partUnit_contDiff _ _ _).continuous.mul (continuous_pow _)).continuousAt)).deriv
    fin_cases l
    · exact haux _ _
    · exact haux _ _
  let M₁ : ℝ × ℝ → ℝ := fun q =>
    ∑ a : Fin (Fintype.card Idx_g), d a * deriv (g a 0) q.1 * deriv (g a 1) q.2
  have hM₁_approx : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |M₁ (x, y) - M₀ (x, y)| ≤ ε_g := by
    intro x hx y hy
    have hM₁_eq : M₁ (x, y) = (∑ p ∈ kept_g, φ_g p.1 x * φ_g p.2 y) * conv2D m_g M₀ x y := by
      dsimp [M₁]
      simp_rw [hderiv_g _ 0 x hx.1, hderiv_g _ 1 y hy.1]
      rw [show (∑ a : Fin (Fintype.card Idx_g),
          d a * (φ_g (e_g a).1.1.1 x * x ^ degX_g (e_g a).2.1) *
            (φ_g (e_g a).1.1.2 y * y ^ degX_g (e_g a).2.2)) =
          ∑ p : Idx_g,
            (coeff_g p.2.1 * coeff_g p.2.2 *
              ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, M₀ (s, t) * s ^ degS_g p.2.1 * t ^ degS_g p.2.2) *
            (φ_g p.1.1.1 x * x ^ degX_g p.2.1) * (φ_g p.1.1.2 y * y ^ degX_g p.2.2)
          from Equiv.sum_comp e_g (fun p : Idx_g =>
            (coeff_g p.2.1 * coeff_g p.2.2 *
              ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, M₀ (s, t) * s ^ degS_g p.2.1 * t ^ degS_g p.2.2) *
            (φ_g p.1.1.1 x * x ^ degX_g p.2.1) * (φ_g p.1.1.2 y * y ^ degX_g p.2.2))]
      rw [Fintype.sum_prod_type]
      have hconv_exp : conv2D m_g M₀ x y =
          ∑ l₁ : Fin L_g, ∑ l₂ : Fin L_g,
            (coeff_g l₁ * coeff_g l₂ *
              ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, M₀ (s, t) * s ^ degS_g l₁ * t ^ degS_g l₂) *
            x ^ degX_g l₁ * y ^ degX_g l₂ := by
        unfold conv2D
        have hker : ∀ s t, M₀ (s, t) * landauKer m_g (x - s) * landauKer m_g (y - t) =
            ∑ l₁ : Fin L_g, ∑ l₂ : Fin L_g,
              (coeff_g l₁ * coeff_g l₂ * x ^ degX_g l₁ * y ^ degX_g l₂) *
                (M₀ (s, t) * s ^ degS_g l₁ * t ^ degS_g l₂) := by
          intro s t; rw [hexp_g x s, hexp_g y t, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l₂ _ => by ring
        simp_rw [hker]
        have hi_t : ∀ s, (∫ t in (-1 : ℝ)..1, ∑ l₁ : Fin L_g, ∑ l₂ : Fin L_g,
              (coeff_g l₁ * coeff_g l₂ * x ^ degX_g l₁ * y ^ degX_g l₂) *
                (M₀ (s, t) * s ^ degS_g l₁ * t ^ degS_g l₂)) =
            ∑ l₁ : Fin L_g, ∑ l₂ : Fin L_g,
              (coeff_g l₁ * coeff_g l₂ * x ^ degX_g l₁ * y ^ degX_g l₂) *
                ∫ t in (-1 : ℝ)..1, M₀ (s, t) * s ^ degS_g l₁ * t ^ degS_g l₂ := fun s => by
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun l₁ _ => ?_
            rw [intervalIntegral.integral_finsetSum]
            · refine Finset.sum_congr rfl fun l₂ _ => intervalIntegral.integral_const_mul _ _
            · intro l₂ _
              exact (continuous_const.mul
                (((hM₀_c.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
                  (continuous_pow _))).intervalIntegrable _ _
          · intro l₁ _
            exact (continuous_finsetSum _ fun l₂ _ => continuous_const.mul
              (((hM₀_c.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
                (continuous_pow _))).intervalIntegrable _ _
        simp_rw [hi_t]
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun l₂ _ => by
              rw [intervalIntegral.integral_const_mul]; ring
          · intro l₂ _
            exact (continuous_const.mul (continuous_intervalIntegral_param
              (((hM₀_c.mul ((continuous_pow _).comp continuous_fst)).mul
                ((continuous_pow _).comp continuous_snd))))).intervalIntegrable _ _
        · intro l₁ _
          exact (continuous_finsetSum _ fun l₂ _ => continuous_const.mul (continuous_intervalIntegral_param
            (((hM₀_c.mul ((continuous_pow _).comp continuous_fst)).mul
              ((continuous_pow _).comp continuous_snd))))).intervalIntegrable _ _
      rw [hconv_exp, Finset.sum_mul, ← Finset.sum_coe_sort kept_g]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₂ _ => by ring
    rw [hM₁_eq, ← hΨ_eq x hx y hy, ← mul_sub, abs_mul]
    have hΨ_bdd : |∑ p ∈ kept_g, φ_g p.1 x * φ_g p.2 y| ≤ (kept_g.card : ℝ) := by
      calc |∑ p ∈ kept_g, φ_g p.1 x * φ_g p.2 y|
          ≤ ∑ p ∈ kept_g, |φ_g p.1 x * φ_g p.2 y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ kept_g, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
            rw [abs_mul]; exact mul_le_one₀ (hφ_g_bdd _ _) (abs_nonneg _) (hφ_g_bdd _ _)
        _ = (kept_g.card : ℝ) := by simp
    calc |∑ p ∈ kept_g, φ_g p.1 x * φ_g p.2 y| * |conv2D m_g M₀ x y - M₀ (x, y)|
        ≤ (kept_g.card : ℝ) * (ε_g / ((kept_g.card : ℝ) + 1)) :=
          mul_le_mul hΨ_bdd (hm_g m_g le_rfl x hx y hy) (abs_nonneg _) (Nat.cast_nonneg _)
      _ ≤ ε_g := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith [hε_g_pos]
  have hM₁_bdd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |M₁ (x, y)| ≤ CM + 1 := by
    intro x hx y hy
    have h1 := hM₁_approx x hx y hy
    have h2 := hM₀_bdd (x, y)
    have h3 : ε_g ≤ 1 := min_le_left _ _
    have := abs_add_le (M₁ (x, y) - M₀ (x, y)) (M₀ (x, y))
    rw [sub_add_cancel] at this; linarith
  -- Step 2: Construct the 3D antiderivative `h_base` and its `leftCutoff`-modulated version `H_lc`
  let h_base : Bool × Bool × Bool → ℝ × ℝ × ℝ → ℝ
    | (false, false, false), p => ∫ s in p.1..1, ∫ t in p.2.1..1, ∫ u in p.2.2..1, F₃ (s, t, u)
    | (true,  false, false), p => -∫ t in p.2.1..1, ∫ u in p.2.2..1, F₃ (p.1, t, u)
    | (false, true,  false), p => -∫ s in p.1..1, ∫ u in p.2.2..1, F₃ (s, p.2.1, u)
    | (false, false, true ), p => -∫ s in p.1..1, ∫ t in p.2.1..1, F₃ (s, t, p.2.2)
    | (true,  true,  false), p => ∫ u in p.2.2..1, F₃ (p.1, p.2.1, u)
    | (true,  false, true ), p => ∫ t in p.2.1..1, F₃ (p.1, t, p.2.2)
    | (false, true,  true ), p => ∫ s in p.1..1, F₃ (s, p.2.1, p.2.2)
    | (true,  true,  true ), p => -F₃ p
  -- Generic continuity helper for `r ↦ ∫ t in r..1, G (p, t)`
  have hcont_right1 : ∀ {α : Type} [PseudoMetricSpace α] [ProperSpace α]
      {G : α → ℝ → ℝ}, Continuous (Function.uncurry G) →
      Continuous (fun q : α × ℝ => ∫ t in q.2..1, G q.1 t) := fun {α} _ _ {G} hG => by
    have heq : (fun q : α × ℝ => ∫ t in q.2..1, G q.1 t) =
        fun q => (1 - q.2) * ∫ s in (0 : ℝ)..1, G q.1 (q.2 + (1 - q.2) * s) := by
      ext ⟨a, r⟩
      have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun t => G a (r + t)) (1 - r)
      have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := 1 - r) (G a) r
      simp only [mul_zero, mul_one, smul_eq_mul] at h1
      rw [h2, add_zero, show r + (1 - r) = 1 by ring] at h1
      exact h1.symm
    rw [heq]
    exact (continuous_const.sub continuous_snd).mul
      (continuous_intervalIntegral_param
        (hG.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).add
            ((continuous_const.sub (continuous_snd.comp continuous_fst)).mul continuous_snd)))))
  have hh_base_cont : ∀ b, Continuous (h_base b) := by
    rintro ⟨b₀, b₁, b₂⟩
    have hc_u : Continuous (fun p : ℝ × ℝ × ℝ => ∫ u in p.2.2..1, F₃ (p.1, p.2.1, u)) :=
      (hcont_right1 (G := fun (q : ℝ × ℝ) u => F₃ (q.1, q.2, u))
        (hF₃_c.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
    have hc_t : Continuous (fun p : ℝ × ℝ × ℝ => ∫ t in p.2.1..1, F₃ (p.1, t, p.2.2)) :=
      (hcont_right1 (G := fun (q : ℝ × ℝ) t => F₃ (q.1, t, q.2))
        (hF₃_c.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))).comp
        ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.comp continuous_snd))
    have hc_s : Continuous (fun p : ℝ × ℝ × ℝ => ∫ s in p.1..1, F₃ (s, p.2.1, p.2.2)) :=
      (hcont_right1 (G := fun (q : ℝ × ℝ) s => F₃ (s, q.1, q.2))
        (hF₃_c.comp (continuous_snd.prodMk continuous_fst))).comp (continuous_snd.prodMk continuous_fst)
    have hc_tu : Continuous (fun p : ℝ × ℝ × ℝ => ∫ t in p.2.1..1, ∫ u in p.2.2..1, F₃ (p.1, t, u)) :=
      (hcont_right1 (G := fun (q : ℝ × ℝ) t => ∫ u in q.2..1, F₃ (q.1, t, u))
        (hc_u.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))).comp
        ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.comp continuous_snd))
    have hc_su : Continuous (fun p : ℝ × ℝ × ℝ => ∫ s in p.1..1, ∫ u in p.2.2..1, F₃ (s, p.2.1, u)) :=
      (hcont_right1 (G := fun (q : ℝ × ℝ) s => ∫ u in q.2..1, F₃ (s, q.1, u))
        (hc_u.comp (continuous_snd.prodMk continuous_fst))).comp (continuous_snd.prodMk continuous_fst)
    have hc_st : Continuous (fun p : ℝ × ℝ × ℝ => ∫ s in p.1..1, ∫ t in p.2.1..1, F₃ (s, t, p.2.2)) :=
      (hcont_right1 (G := fun (q : ℝ × ℝ) s => ∫ t in q.1..1, F₃ (s, t, q.2))
        (hc_t.comp (continuous_snd.prodMk continuous_fst))).comp (continuous_snd.prodMk continuous_fst)
    have hc_stu : Continuous (fun p : ℝ × ℝ × ℝ =>
        ∫ s in p.1..1, ∫ t in p.2.1..1, ∫ u in p.2.2..1, F₃ (s, t, u)) :=
      (hcont_right1 (G := fun (q : ℝ × ℝ) s => ∫ t in q.1..1, ∫ u in q.2..1, F₃ (s, t, u))
        (hc_tu.comp (continuous_snd.prodMk continuous_fst))).comp (continuous_snd.prodMk continuous_fst)
    cases b₀ <;> cases b₁ <;> cases b₂
    · exact hc_stu
    · exact hc_st.neg
    · exact hc_su.neg
    · exact hc_s
    · exact hc_tu.neg
    · exact hc_t
    · exact hc_u
    · exact hF₃_c.neg
  -- Partial derivatives of `h_base`
  have hsec : ∀ b (y z : ℝ), Continuous (fun s => h_base b (s, y, z)) := fun b y z =>
    (hh_base_cont b).comp
      (continuous_id.prodMk continuous_const : Continuous (fun s : ℝ => (s, (y, z))))
  have hh_base_dx : ∀ b₁ b₂ x y z,
      HasDerivAt (fun s => h_base (false, b₁, b₂) (s, y, z)) (h_base (true, b₁, b₂) (x, y, z)) x := by
    intro b₁ b₂ x y z
    cases b₁ <;> cases b₂ <;> dsimp [h_base]
    · exact hasDerivAt_integral_right_one (g := fun s => ∫ t in y..1, ∫ u in z..1, F₃ (s, t, u))
        ((hsec (true, false, false) y z).neg.congr fun s => by simp [h_base, Pi.neg_apply]) x
    · have := (hasDerivAt_integral_right_one (g := fun s => ∫ t in y..1, F₃ (s, t, z))
        (by simpa [h_base] using hsec (true, false, true) y z) x).neg
      rw [neg_neg] at this; exact this
    · have := (hasDerivAt_integral_right_one (g := fun s => ∫ u in z..1, F₃ (s, y, u))
        (by simpa [h_base] using hsec (true, true, false) y z) x).neg
      rw [neg_neg] at this; exact this
    · exact hasDerivAt_integral_right_one (g := fun s => F₃ (s, y, z))
        (show Continuous (fun s => F₃ (s, y, z)) by fun_prop) x
  -- Helper: symmetry of `h_base` under swapping coords (1,2) and (2,3)
  have hswap_int : ∀ {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G)) (a b c d : ℝ),
      (∫ s in a..b, ∫ t in c..d, G s t) = ∫ t in c..d, ∫ s in a..b, G s t := fun hG a b c d =>
    intervalIntegral_swap_of_continuous hG a b c d
  have hh_base_swap12 : ∀ b₀ b₁ b₂ x y z,
      h_base (b₀, b₁, b₂) (x, y, z) = h_base (b₁, b₀, b₂) (y, x, z) := by
    intro b₀ b₁ b₂ x y z
    cases b₀ <;> cases b₁ <;> cases b₂ <;> dsimp [h_base]
    · calc ∫ s in x..1, ∫ t in y..1, ∫ u in z..1, F₃ (s, t, u)
          = ∫ t in y..1, ∫ s in x..1, ∫ u in z..1, F₃ (s, t, u) :=
            hswap_int (G := fun s t => ∫ u in z..1, F₃ (s, t, u))
              (continuous_intervalIntegral_param (f := fun p : ℝ × ℝ => fun u => F₃ (p.1, p.2, u))
                (show Continuous (fun q : (ℝ × ℝ) × ℝ => F₃ (q.1.1, q.1.2, q.2)) by fun_prop)) x 1 y 1
        _ = ∫ t in y..1, ∫ s in x..1, ∫ u in z..1, F₃ (t, s, u) := by
            congr 1; ext t; congr 1; ext s; congr 1; ext u; exact hF₃_swap12 t s u
    · rw [neg_inj]
      calc ∫ s in x..1, ∫ t in y..1, F₃ (s, t, z)
          = ∫ t in y..1, ∫ s in x..1, F₃ (s, t, z) :=
            hswap_int (G := fun s t => F₃ (s, t, z))
              (show Continuous (fun p : ℝ × ℝ => F₃ (p.1, p.2, z)) by fun_prop) x 1 y 1
        _ = ∫ t in y..1, ∫ s in x..1, F₃ (t, s, z) := by
            congr 1; ext t; congr 1; ext s; exact hF₃_swap12 t s z
    · rw [neg_inj]; congr 1; ext s; congr 1; ext u; exact hF₃_swap12 y s u
    · congr 1; ext s; exact hF₃_swap12 y s z
    · rw [neg_inj]; congr 1; ext t; congr 1; ext u; exact hF₃_swap12 t x u
    · congr 1; ext t; exact hF₃_swap12 t x z
    · congr 1; ext u; exact hF₃_swap12 y x u
    · rw [neg_inj]; exact hF₃_swap12 y x z
  have hh_base_swap23 : ∀ b₀ b₁ b₂ x y z,
      h_base (b₀, b₁, b₂) (x, y, z) = h_base (b₀, b₂, b₁) (x, z, y) := by
    intro b₀ b₁ b₂ x y z
    cases b₀ <;> cases b₁ <;> cases b₂ <;> dsimp [h_base]
    · congr 1; ext s
      calc ∫ t in y..1, ∫ u in z..1, F₃ (s, t, u)
          = ∫ u in z..1, ∫ t in y..1, F₃ (s, t, u) :=
            hswap_int (G := fun t u => F₃ (s, t, u))
              (show Continuous (fun p : ℝ × ℝ => F₃ (s, p.1, p.2)) by fun_prop) y 1 z 1
        _ = ∫ u in z..1, ∫ t in y..1, F₃ (s, u, t) := by
            congr 1; ext u; congr 1; ext t; exact hF₃_swap23 s u t
    · rw [neg_inj]; congr 1; ext s; congr 1; ext t; exact (hF₃_swap23 s t z).symm
    · rw [neg_inj]; congr 1; ext s; congr 1; ext u; exact (hF₃_swap23 s y u).symm
    · congr 1; ext s; exact hF₃_swap23 s z y
    · rw [neg_inj]
      calc ∫ t in y..1, ∫ u in z..1, F₃ (x, t, u)
          = ∫ u in z..1, ∫ t in y..1, F₃ (x, t, u) :=
            hswap_int (G := fun t u => F₃ (x, t, u))
              (show Continuous (fun p : ℝ × ℝ => F₃ (x, p.1, p.2)) by fun_prop) y 1 z 1
        _ = ∫ u in z..1, ∫ t in y..1, F₃ (x, u, t) := by
            congr 1; ext u; congr 1; ext t; exact hF₃_swap23 x u t
    · congr 1; ext t; exact (hF₃_swap23 x t z).symm
    · congr 1; ext u; exact (hF₃_swap23 x y u).symm
    · rw [neg_inj]; exact hF₃_swap23 x z y
  have hh_base_dy : ∀ b₀ b₂ x y z,
      HasDerivAt (fun t => h_base (b₀, false, b₂) (x, t, z)) (h_base (b₀, true, b₂) (x, y, z)) y := by
    intro b₀ b₂ x y z
    have h := hh_base_dx b₀ b₂ y x z
    simp_rw [show ∀ t, h_base (false, b₀, b₂) (t, x, z) = h_base (b₀, false, b₂) (x, t, z) from
      fun t => hh_base_swap12 false b₀ b₂ t x z] at h
    rwa [hh_base_swap12 true b₀ b₂ y x z] at h
  have hh_base_dz : ∀ b₀ b₁ x y z,
      HasDerivAt (fun u => h_base (b₀, b₁, false) (x, y, u)) (h_base (b₀, b₁, true) (x, y, z)) z := by
    intro b₀ b₁ x y z
    have h := hh_base_dy b₀ b₁ x z y
    simp_rw [show ∀ u, h_base (b₀, false, b₁) (x, u, y) = h_base (b₀, b₁, false) (x, y, u) from
      fun u => hh_base_swap23 b₀ false b₁ x u y] at h
    rwa [hh_base_swap23 b₀ true b₁ x z y] at h
  -- Vanishing of `h_base` on the upper faces `x ≥ 1 ∨ y ≥ 1 ∨ z ≥ 1`
  have hh_base_vanish_hi : ∀ b (p : ℝ × ℝ × ℝ),
      (1 ≤ p.1 ∨ 1 ≤ p.2.1 ∨ 1 ≤ p.2.2) → h_base b p = 0 := by
    rintro ⟨b₀, b₁, b₂⟩ ⟨x, y, z⟩ hge
    have hF0 : ∀ a b c : ℝ, (1 ≤ a ∨ 1 ≤ b ∨ 1 ≤ c) → F₃ (a, b, c) = 0 := fun a b c h => by
      by_contra hne; have ⟨h1, h2, h3, h4⟩ := hF₃_supp (a, b, c) hne
      rcases h with ha | hb | hc <;> linarith
    have hint0 : ∀ (g : ℝ → ℝ) (r : ℝ), (∀ t, min r 1 ≤ t → g t = 0) → ∫ t in r..1, g t = 0 := by
      intro g r hg; rcases le_total r 1 with hr | hr
      · rw [intervalIntegral.integral_of_le hr]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg t (by rw [min_eq_left hr]; exact ht.1.le)
      · rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hr]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg t (by rw [min_eq_right hr]; exact ht.1.le)
    have h1 : ∀ r s : ℝ, 1 ≤ r → min r 1 ≤ s → 1 ≤ s := fun r s hr hs => by
      rwa [min_eq_right hr] at hs
    cases b₀ <;> cases b₁ <;> cases b₂ <;> dsimp [h_base]
    · exact hint0 _ x fun s hs => hint0 _ y fun t ht => hint0 _ z fun u hu =>
        hF0 s t u (hge.imp (h1 x s · hs) (Or.imp (h1 y t · ht) (h1 z u · hu)))
    · rw [neg_eq_zero]
      exact hint0 _ x fun s hs => hint0 _ y fun t ht =>
        hF0 s t z (hge.imp (h1 x s · hs) (Or.imp (h1 y t · ht) id))
    · rw [neg_eq_zero]
      exact hint0 _ x fun s hs => hint0 _ z fun u hu =>
        hF0 s y u (hge.imp (h1 x s · hs) (Or.imp id (h1 z u · hu)))
    · exact hint0 _ x fun s hs => hF0 s y z (hge.imp (h1 x s · hs) id)
    · rw [neg_eq_zero]
      exact hint0 _ y fun t ht => hint0 _ z fun u hu =>
        hF0 x t u (hge.imp id (Or.imp (h1 y t · ht) (h1 z u · hu)))
    · exact hint0 _ y fun t ht => hF0 x t z (hge.imp id (Or.imp (h1 y t · ht) id))
    · exact hint0 _ z fun u hu => hF0 x y u (hge.imp id (Or.imp id (h1 z u · hu)))
    · rw [hF0 x y z hge, neg_zero]
  -- Boundary values of `h_base` match `M`
  have hh_base_M0 : ∀ y z, h_base (false, true, true) (0, y, z) = M (y, z) := fun y z => by
    dsimp [h_base, M]
    refine intervalIntegral.integral_congr fun s _ => ?_
    calc F₃ (s, y, z) = F₃ (y, s, z) := (hF₃_swap12 s y z).symm
      _ = F₃ (y, z, s) := (hF₃_swap23 y s z).symm
  have hh_base_M1 : ∀ x z, h_base (true, false, true) (x, 0, z) = M (x, z) := fun x z => by
    dsimp [h_base, M]
    exact intervalIntegral.integral_congr fun t _ => (hF₃_swap23 x t z).symm
  have hh_base_M2 : ∀ x y, h_base (true, true, false) (x, y, 0) = M (x, y) := fun x y => rfl
  -- Vanishing of `h_base` outside the simplex and in the shifted vanishing-marginal zone
  have hh_base_vanish_sum : ∀ b (p : ℝ × ℝ × ℝ),
      0 ≤ p.1 → 0 ≤ p.2.1 → 0 ≤ p.2.2 → (3 / 2) * R₀ - δ₂ / 2 < p.1 + p.2.1 + p.2.2 →
      h_base b p = 0 := by
    rintro ⟨b₀, b₁, b₂⟩ ⟨x, y, z⟩ hx hy hz hsum
    have hF0 : ∀ a b c : ℝ, x ≤ a → y ≤ b → z ≤ c → F₃ (a, b, c) = 0 := fun a b c ha hb hc => by
      by_contra hne; have ⟨_, _, _, h4⟩ := hF₃_supp (a, b, c) hne; linarith
    have hi : ∀ (g : ℝ → ℝ) (r : ℝ), r ≤ 1 → (∀ t, r ≤ t → g t = 0) → ∫ t in r..1, g t = 0 :=
      fun g r hr hg => by
        rw [intervalIntegral.integral_of_le hr]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg t ht.1.le
    by_cases h1 : 1 ≤ x ∨ 1 ≤ y ∨ 1 ≤ z
    · exact hh_base_vanish_hi _ _ h1
    push Not at h1
    cases b₀ <;> cases b₁ <;> cases b₂ <;> dsimp [h_base]
    · exact hi _ x h1.1.le fun s hs => hi _ y h1.2.1.le fun t ht =>
        hi _ z h1.2.2.le fun u hu => hF0 s t u hs ht hu
    · rw [hi _ x h1.1.le fun s hs => hi _ y h1.2.1.le fun t ht => hF0 s t z hs ht le_rfl, neg_zero]
    · rw [hi _ x h1.1.le fun s hs => hi _ z h1.2.2.le fun u hu => hF0 s y u hs le_rfl hu, neg_zero]
    · exact hi _ x h1.1.le fun s hs => hF0 s y z hs le_rfl le_rfl
    · rw [hi _ y h1.2.1.le fun t ht => hi _ z h1.2.2.le fun u hu => hF0 x t u le_rfl ht hu, neg_zero]
    · exact hi _ y h1.2.1.le fun t ht => hF0 x t z le_rfl ht le_rfl
    · exact hi _ z h1.2.2.le fun u hu => hF0 x y u le_rfl le_rfl hu
    · simp [hF0 x y z le_rfl le_rfl le_rfl]
  have hh_base_vanish_face0 : ∀ b (p : ℝ × ℝ × ℝ),
      p.1 < δ₂ / 2 → (5 / 4) * R₀ - δ₂ / 2 ≤ p.2.1 + p.2.2 → h_base b p = 0 := by
    rintro ⟨b₀, b₁, b₂⟩ ⟨x, y, z⟩ hx hyz
    have hF0 : ∀ t u : ℝ, F₃ (x, t, u) = 0 := fun t u => by
      by_contra hne; have ⟨h1, _, _, _⟩ := hF₃_supp (x, t, u) hne; linarith
    have hint_s : ∀ t u : ℝ, y ≤ t → z ≤ u → ∫ s in x..1, F₃ (s, t, u) = 0 := fun t u ht hu => by
      have heq : ∫ s in x..1, F₃ (s, t, u) = ∫ s : ℝ, F₃ (t, u, s) := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        have hsym : F₃ (s, t, u) = F₃ (t, u, s) :=
          (hF₃_swap12 t s u).trans (hF₃_swap23 t s u).symm
        by_cases hs : s ∈ Set.Ioc x 1
        · rw [Set.indicator_of_mem hs, hsym]
        · rw [Set.indicator_of_notMem hs]; symm; by_contra hne
          dsimp only at hne
          rw [← hsym] at hne; have ⟨h1, _, _, h4⟩ := hF₃_supp (s, t, u) hne
          exact hs ⟨by linarith, by linarith⟩
      rw [heq]; exact hF₃_vanish t u (by linarith)
    have hhi : ∀ (g : ℝ → ℝ) (r : ℝ), (∀ t, min r 1 ≤ t → g t = 0) → ∫ t in r..1, g t = 0 := by
      intro g r hg; rcases le_total r 1 with hr | hr
      · rw [intervalIntegral.integral_of_le hr]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg t (by rw [min_eq_left hr]; exact ht.1.le)
      · rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hr]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg t (by rw [min_eq_right hr]; exact ht.1.le)
    by_cases h1 : 1 ≤ y ∨ 1 ≤ z
    · exact hh_base_vanish_hi _ _ (Or.inr h1)
    push Not at h1
    cases b₀ <;> cases b₁ <;> cases b₂ <;> dsimp [h_base]
    · have : ∀ s, (∫ t in y..1, ∫ u in z..1, F₃ (s, t, u)) =
          ∫ t in y..1, ∫ u in z..1, F₃ (s, t, u) := fun _ => rfl
      calc ∫ s in x..1, ∫ t in y..1, ∫ u in z..1, F₃ (s, t, u)
          = ∫ t in y..1, ∫ s in x..1, ∫ u in z..1, F₃ (s, t, u) :=
            hswap_int (G := fun s t => ∫ u in z..1, F₃ (s, t, u))
              (continuous_intervalIntegral_param (f := fun p : ℝ × ℝ => fun u => F₃ (p.1, p.2, u))
                (show Continuous (fun q : (ℝ × ℝ) × ℝ => F₃ (q.1.1, q.1.2, q.2)) by fun_prop)) x 1 y 1
        _ = ∫ t in y..1, ∫ u in z..1, ∫ s in x..1, F₃ (s, t, u) := by
            congr 1; ext t
            exact hswap_int (G := fun s u => F₃ (s, t, u))
              (show Continuous (fun p : ℝ × ℝ => F₃ (p.1, t, p.2)) by fun_prop) x 1 z 1
        _ = 0 := by
            rw [intervalIntegral.integral_of_le h1.1.le]
            exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
              rw [intervalIntegral.integral_of_le h1.2.le]
              exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => hint_s t u ht.1.le hu.1.le
    · rw [hswap_int (G := fun s t => F₃ (s, t, z))
          (show Continuous (fun p : ℝ × ℝ => F₃ (p.1, p.2, z)) by fun_prop) x 1 y 1,
        show (∫ t in y..1, ∫ s in x..1, F₃ (s, t, z)) = 0 by
          rw [intervalIntegral.integral_of_le h1.1.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hint_s t z ht.1.le le_rfl, neg_zero]
    · rw [hswap_int (G := fun s u => F₃ (s, y, u))
          (show Continuous (fun p : ℝ × ℝ => F₃ (p.1, y, p.2)) by fun_prop) x 1 z 1,
        show (∫ u in z..1, ∫ s in x..1, F₃ (s, y, u)) = 0 by
          rw [intervalIntegral.integral_of_le h1.2.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => hint_s y u le_rfl hu.1.le, neg_zero]
    · exact hint_s y z le_rfl le_rfl
    · simp [hF0]
    · simp [hF0]
    · simp [hF0]
    · simp [hF0]
  -- `leftCutoff`-modulated version `H_lc`
  let lcTerm : Bool → Bool → ℝ → ℝ
    | false, false, t => leftCutoff t
    | true,  false, t => leftCutoff t
    | true,  true,  t => deriv leftCutoff t
    | false, true,  _ => 0
  have hlcTerm_c : ∀ b c, Continuous (lcTerm b c) := fun b c => by
    cases b <;> cases c <;> dsimp [lcTerm]
    · exact leftCutoff_contDiff.continuous
    · exact continuous_const
    · exact leftCutoff_contDiff.continuous
    · exact leftCutoff_contDiff.continuous_deriv (by simp)
  have hlcTerm_m1 : ∀ b c, lcTerm b c (-1) = 0 := fun b c => by
    cases b <;> cases c <;> dsimp [lcTerm]
    · exact leftCutoff_zero le_rfl
    · exact leftCutoff_zero le_rfl
    · have hdiff := leftCutoff_contDiff.differentiable (by simp) (-1)
      have hleft : HasDerivWithinAt leftCutoff 0 (Set.Iic (-1)) (-1) :=
        (hasDerivWithinAt_const (-1) (Set.Iic (-1)) (0 : ℝ)).congr
          (fun t ht => leftCutoff_zero ht) (leftCutoff_zero le_rfl)
      have hright := hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iic (-1))
      exact (uniqueDiffWithinAt_Iic (-1 : ℝ)).eq_deriv _ hright hleft
  have hlcTerm_nonneg_t : ∀ b c t, 0 ≤ t → lcTerm b c t = if c then 0 else 1 := fun b c t ht => by
    have hd0 : deriv leftCutoff t = 0 := by
      have hev : leftCutoff =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < t)] with r hr
        exact leftCutoff_one hr.le
      rw [hev.deriv_eq, deriv_const]
    cases b <;> cases c <;> simp [lcTerm, leftCutoff_one (by linarith : (-1 / 2 : ℝ) ≤ t), hd0]
  let H_lc : Bool × Bool × Bool → ℝ × ℝ × ℝ → ℝ := fun b p =>
    ∑ c : Bool × Bool × Bool,
      lcTerm b.1 c.1 p.1 * lcTerm b.2.1 c.2.1 p.2.1 * lcTerm b.2.2 c.2.2 p.2.2 *
        h_base (b.1 && !c.1, b.2.1 && !c.2.1, b.2.2 && !c.2.2) p
  have hH_lc_mp : HasMixedPartials3 H_lc := by
    have hlc_dx : ∀ c x, HasDerivAt (lcTerm false c)
        (lcTerm true true x * (if c then 0 else 0) + if c then 0 else lcTerm true true x) x := by
      intro c x; cases c <;> dsimp [lcTerm]
      · simpa using (leftCutoff_contDiff.differentiable (by simp) x).hasDerivAt
      · simpa using hasDerivAt_const x (0 : ℝ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b; exact continuous_finsetSum _ fun c _ =>
        ((((hlcTerm_c _ _).comp continuous_fst).mul
          ((hlcTerm_c _ _).comp (continuous_fst.comp continuous_snd))).mul
          ((hlcTerm_c _ _).comp (continuous_snd.comp continuous_snd))).mul (hh_base_cont _)
    · intro b₁ b₂ x y z
      dsimp [H_lc]
      have hterm : ∀ c : Bool × Bool × Bool,
          HasDerivAt (fun s => lcTerm false c.1 s * lcTerm b₁ c.2.1 y * lcTerm b₂ c.2.2 z *
              h_base (false && !c.1, b₁ && !c.2.1, b₂ && !c.2.2) (s, y, z))
            ((if c.1 then 0 else
              lcTerm true true x * lcTerm b₁ c.2.1 y * lcTerm b₂ c.2.2 z *
                h_base (false, b₁ && !c.2.1, b₂ && !c.2.2) (x, y, z) +
              lcTerm true false x * lcTerm b₁ c.2.1 y * lcTerm b₂ c.2.2 z *
                h_base (true, b₁ && !c.2.1, b₂ && !c.2.2) (x, y, z))) x := by
        rintro ⟨c₀, c₁, c₂⟩; cases c₀
        · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
            lcTerm]
          have h1 := (leftCutoff_contDiff.differentiable (by simp) x).hasDerivAt
          have h2 := hh_base_dx (b₁ && !c₁) (b₂ && !c₂) x y z
          have hmul := (h1.mul_const (lcTerm b₁ c₁ y * lcTerm b₂ c₂ z)).mul h2
          refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
          · simp only [Pi.mul_apply]; ring
          · ring
        · simp only [lcTerm, zero_mul, ↓reduceIte]
          exact hasDerivAt_const x 0
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun c _ => hterm c).congr_deriv ?_
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false]
      ring
    · intro b₀ b₂ x y z
      dsimp [H_lc]
      have hterm : ∀ c : Bool × Bool × Bool,
          HasDerivAt (fun t => lcTerm b₀ c.1 x * lcTerm false c.2.1 t * lcTerm b₂ c.2.2 z *
              h_base (b₀ && !c.1, false && !c.2.1, b₂ && !c.2.2) (x, t, z))
            (if c.2.1 then 0 else
              lcTerm b₀ c.1 x * lcTerm true true y * lcTerm b₂ c.2.2 z *
                h_base (b₀ && !c.1, false, b₂ && !c.2.2) (x, y, z) +
              lcTerm b₀ c.1 x * lcTerm true false y * lcTerm b₂ c.2.2 z *
                h_base (b₀ && !c.1, true, b₂ && !c.2.2) (x, y, z)) y := by
        rintro ⟨c₀, c₁, c₂⟩; cases c₁
        · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
            lcTerm]
          have h1 := (leftCutoff_contDiff.differentiable (by simp) y).hasDerivAt
          have h2 := hh_base_dy (b₀ && !c₀) (b₂ && !c₂) x y z
          have hmul := (h1.mul_const (lcTerm b₀ c₀ x * lcTerm b₂ c₂ z)).mul h2
          refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
          · simp only [Pi.mul_apply]; ring
          · ring
        · simp only [lcTerm, mul_zero, zero_mul, ↓reduceIte]
          exact hasDerivAt_const y 0
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun c _ => hterm c).congr_deriv ?_
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false]
      ring
    · intro b₀ b₁ x y z
      dsimp [H_lc]
      have hterm : ∀ c : Bool × Bool × Bool,
          HasDerivAt (fun u => lcTerm b₀ c.1 x * lcTerm b₁ c.2.1 y * lcTerm false c.2.2 u *
              h_base (b₀ && !c.1, b₁ && !c.2.1, false && !c.2.2) (x, y, u))
            (if c.2.2 then 0 else
              lcTerm b₀ c.1 x * lcTerm b₁ c.2.1 y * lcTerm true true z *
                h_base (b₀ && !c.1, b₁ && !c.2.1, false) (x, y, z) +
              lcTerm b₀ c.1 x * lcTerm b₁ c.2.1 y * lcTerm true false z *
                h_base (b₀ && !c.1, b₁ && !c.2.1, true) (x, y, z)) z := by
        rintro ⟨c₀, c₁, c₂⟩; cases c₂
        · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
            lcTerm]
          have h1 := (leftCutoff_contDiff.differentiable (by simp) z).hasDerivAt
          have h2 := hh_base_dz (b₀ && !c₀) (b₁ && !c₁) x y z
          have hmul := (h1.mul_const (lcTerm b₀ c₀ x * lcTerm b₁ c₁ y)).mul h2
          refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
          · simp only [Pi.mul_apply]; ring
          · ring
        · simp only [lcTerm, mul_zero, zero_mul, ↓reduceIte]
          exact hasDerivAt_const z 0
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun c _ => hterm c).congr_deriv ?_
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false]
      try ring
  have hH_lc_eq : ∀ b p, 0 ≤ p.1 → 0 ≤ p.2.1 → 0 ≤ p.2.2 → H_lc b p = h_base b p := by
    intro b p hx hy hz; dsimp [H_lc]
    simp_rw [hlcTerm_nonneg_t _ _ p.1 hx, hlcTerm_nonneg_t _ _ p.2.1 hy, hlcTerm_nonneg_t _ _ p.2.2 hz]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]; simp
  have hH_lc_supp : ∀ b (p : ℝ × ℝ × ℝ),
      (p.1 ≤ -1 ∨ 1 ≤ p.1 ∨ p.2.1 ≤ -1 ∨ 1 ≤ p.2.1 ∨ p.2.2 ≤ -1 ∨ 1 ≤ p.2.2) → H_lc b p = 0 := by
    intro b p hp; dsimp [H_lc]
    have hlc_le : ∀ b₀ c₀ t, t ≤ -1 → lcTerm b₀ c₀ t = 0 := fun b₀ c₀ t ht => by
      rcases lt_or_eq_of_le ht with hlt | rfl
      · cases b₀ <;> cases c₀ <;> dsimp [lcTerm]
        · exact leftCutoff_zero hlt.le
        · exact leftCutoff_zero hlt.le
        · have hev : leftCutoff =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds hlt] with r hr; exact leftCutoff_zero hr.le
          rw [hev.deriv_eq, deriv_const]
      · exact hlcTerm_m1 b₀ c₀
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases hp with h | h | h | h | h | h
    · simp [hlc_le _ _ _ h]
    · simp [hh_base_vanish_hi _ _ (Or.inl h)]
    · simp [hlc_le _ _ _ h]
    · simp [hh_base_vanish_hi _ _ (Or.inr (Or.inl h))]
    · simp [hlc_le _ _ _ h]
    · simp [hh_base_vanish_hi _ _ (Or.inr (Or.inr h))]
  -- Step 3: Partition of unity `Φ` of fixed mesh `δ_f = δ₂ / 16`
  set δ_f : ℝ := δ₂ / 16 with hδ_f_def
  have hδ_f_pos : 0 < δ_f := by positivity
  set M_f : ℕ := Nat.ceil (2 / δ_f) + 2
  have hM_f_ge : 1 ≤ M_f := by omega
  have hM_f_cov : 1 ≤ (M_f : ℝ) * δ_f - δ_f / 4 := by
    have hceil : 2 / δ_f ≤ (Nat.ceil (2 / δ_f) : ℝ) := Nat.le_ceil _
    have hmul : 2 ≤ (Nat.ceil (2 / δ_f) : ℝ) * δ_f := (div_le_iff₀ hδ_f_pos).mp hceil
    have : (M_f : ℝ) = (Nat.ceil (2 / δ_f) : ℝ) + 2 := by push_cast [M_f]; ring
    rw [this]; nlinarith
  let φ_f : Fin M_f → ℝ → ℝ := partUnit δ_f M_f
  let kept_f : Finset (Fin M_f × Fin M_f × Fin M_f) := Finset.univ.filter fun q =>
    max ((q.1.val : ℝ) * δ_f - δ_f / 4) 0 +
      max ((q.2.1.val : ℝ) * δ_f - δ_f / 4) 0 +
      max ((q.2.2.val : ℝ) * δ_f - δ_f / 4) 0 < (3 / 2) * R₀ - δ₂ / 2 + δ_f ∧
    (q.1.val = 0 → max ((q.2.1.val : ℝ) * δ_f - δ_f / 4) 0 +
      max ((q.2.2.val : ℝ) * δ_f - δ_f / 4) 0 < (5 / 4) * R₀ - δ₂ / 2 + δ_f) ∧
    (q.2.1.val = 0 → max ((q.1.val : ℝ) * δ_f - δ_f / 4) 0 +
      max ((q.2.2.val : ℝ) * δ_f - δ_f / 4) 0 < (5 / 4) * R₀ - δ₂ / 2 + δ_f) ∧
    (q.2.2.val = 0 → max ((q.1.val : ℝ) * δ_f - δ_f / 4) 0 +
      max ((q.2.1.val : ℝ) * δ_f - δ_f / 4) 0 < (5 / 4) * R₀ - δ₂ / 2 + δ_f)
  let dφ : Bool → Fin M_f → ℝ → ℝ
    | false, a, t => φ_f a t
    | true,  a, t => deriv (φ_f a) t
  let dΦ : Bool × Bool × Bool → ℝ × ℝ × ℝ → ℝ := fun b p =>
    ∑ q ∈ kept_f, dφ b.1 q.1 p.1 * dφ b.2.1 q.2.1 p.2.1 * dφ b.2.2 q.2.2 p.2.2
  have hdφ_c : ∀ b a, Continuous (dφ b a) := fun b a => by
    cases b <;> dsimp [dφ, φ_f]
    · exact (partUnit_contDiff _ _ _).continuous
    · exact (partUnit_contDiff _ _ _).continuous_deriv (by simp)
  have hdΦ_c : ∀ b, Continuous (dΦ b) := fun b =>
    continuous_finsetSum _ fun q _ =>
      (((hdφ_c _ _).comp continuous_fst).mul
        ((hdφ_c _ _).comp (continuous_fst.comp continuous_snd))).mul
        ((hdφ_c _ _).comp (continuous_snd.comp continuous_snd))
  -- Uniform bound `C_Φ` on `|dΦ b p|` over `[0, 1]³`
  have hCΦ_ex : ∃ C_Φ : ℝ, 0 ≤ C_Φ ∧ ∀ b, ∀ p : ℝ × ℝ × ℝ,
      p.1 ∈ Set.Icc 0 1 → p.2.1 ∈ Set.Icc 0 1 → p.2.2 ∈ Set.Icc 0 1 → |dΦ b p| ≤ C_Φ := by
    let K3 : Set (ℝ × ℝ × ℝ) := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    have hK3 : IsCompact K3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hsum_c : Continuous (fun p : ℝ × ℝ × ℝ => ∑ b : Bool × Bool × Bool, |dΦ b p|) :=
      continuous_finsetSum _ fun b _ => (hdΦ_c b).abs
    obtain ⟨C, hC⟩ := hK3.exists_bound_of_continuousOn hsum_c.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun b p hx hy hz => ?_⟩
    have hle := Finset.single_le_sum (f := fun b' : Bool × Bool × Bool => |dΦ b' p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    have hb : ∑ b' : Bool × Bool × Bool, |dΦ b' p| ≤ C := by
      have := hC p ⟨hx, hy, hz⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at this
    exact hle.trans (hb.trans (le_max_left _ _))
  obtain ⟨C_Φ, hCΦ0, hCΦ⟩ := hCΦ_ex
  -- Uniform bound `CB` on `|F₃|`
  obtain ⟨CF₃, hCF₃⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
      hF₃_c.continuousOn
  have hCF₃0 : 0 ≤ CF₃ := (norm_nonneg _).trans
    (hCF₃ (0, 0, 0) ⟨⟨by norm_num, by norm_num⟩, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩)
  have hF₃_bdd : ∀ p : ℝ × ℝ × ℝ, |F₃ p| ≤ CF₃ := fun p => by
    by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    · simpa [Real.norm_eq_abs] using hCF₃ p hp
    · have h0 : F₃ p = 0 := by
        by_contra hne; have ⟨h1, h2, h3, h4⟩ := hF₃_supp p hne
        exact hp ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      simp [h0, hCF₃0]
  -- Pick `ε_f` small enough for both `alphaVal` and `betaVal`
  set A_err : ℝ := 8 * C_Φ + 1
  have hA_err_pos : 0 < A_err := by positivity
  -- the last term keeps the approximation of `∫ F₃²` positive
  set ε_f : ℝ := min (min (1 / A_err) (gap / (24 * A_err * (2 * CF₃ + 2 * CM + 4))))
    (I₃ / (2 * A_err * (2 * CF₃ + 1)))
  have hε_f_pos : 0 < ε_f :=
    lt_min (lt_min (by positivity) (by positivity)) (div_pos hI₃_pos (by positivity))
  -- Pick `n_f` so `conv3D n_f (H_lc b)` approximates `h_base b` within `ε_f` for ALL 8 `b`
  have hN_ex : ∀ b : Bool × Bool × Bool, ∃ N : ℕ, ∀ n ≥ N,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
        |conv3D n (H_lc b) x y z - h_base b (x, y, z)| ≤ ε_f := fun b => by
    obtain ⟨N, hN⟩ := conv3D_uniform_tendsto (hH_lc_mp.cont b) (hH_lc_supp b) hε_f_pos
    exact ⟨N, fun n hn x hx y hy z hz => by
      rw [← hH_lc_eq b (x, y, z) hx.1 hy.1 hz.1]; exact hN n hn x hx y hy z hz⟩
  choose N_b hN_b using hN_ex
  set n_f : ℕ := Finset.univ.sup N_b
  have hn_f : ∀ b, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |conv3D n_f (H_lc b) x y z - h_base b (x, y, z)| ≤ ε_f := fun b =>
    hN_b b n_f (Finset.le_sup (Finset.mem_univ b))
  -- Expand `conv3D n_f` via `landauKer_poly_expand`
  obtain ⟨L_f, coeff_f, degX_f, degS_f, hexp_f⟩ := landauKer_poly_expand n_f
  let Idx_f := kept_f × Fin L_f × Fin L_f × Fin L_f
  let e_f : Fin (Fintype.card Idx_f) ≃ Idx_f := (Fintype.equivFin Idx_f).symm
  let c : Fin (Fintype.card Idx_f) → ℝ := fun j =>
    let p := e_f j
    coeff_f p.2.1 * coeff_f p.2.2.1 * coeff_f p.2.2.2 *
      ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
        H_lc (false, false, false) (s, t, u) *
          s ^ degS_f p.2.1 * t ^ degS_f p.2.2.1 * u ^ degS_f p.2.2.2
  let f : Fin (Fintype.card Idx_f) → Fin 3 → ℝ → ℝ := fun j i t =>
    let p := e_f j
    match i with
    | 0 => leftCutoff t * φ_f p.1.1.1 t * t ^ degX_f p.2.1
    | 1 => leftCutoff t * φ_f p.1.1.2.1 t * t ^ degX_f p.2.2.1
    | 2 => leftCutoff t * φ_f p.1.1.2.2 t * t ^ degX_f p.2.2.2
  let S : Fin (Fintype.card Idx_f) → Fin 3 → ℝ := fun j i =>
    let p := e_f j
    match i with
    | 0 => ((p.1.1.1.val + 1 : ℕ) : ℝ) * δ_f + δ_f / 4
    | 1 => ((p.1.1.2.1.val + 1 : ℕ) : ℝ) * δ_f + δ_f / 4
    | 2 => ((p.1.1.2.2.val + 1 : ℕ) : ℝ) * δ_f + δ_f / 4
  have hS_nn : ∀ j i, 0 ≤ S j i := fun j i => by fin_cases i <;> (dsimp [S]; positivity)
  have hS_bound : ∀ (a : Fin M_f),
      ((a.val + 1 : ℕ) : ℝ) * δ_f + δ_f / 4 ≤ max ((a.val : ℝ) * δ_f - δ_f / 4) 0 + (3 / 2) * δ_f := by
    intro a; by_cases ha : a.val = 0
    · have := le_max_right ((a.val : ℝ) * δ_f - δ_f / 4) 0
      rw [ha] at this ⊢
      push_cast at this ⊢
      linarith
    · have ha1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
      rw [max_eq_left (by nlinarith)]; push_cast; linarith
  have heq93 : ∀ j, S j 0 + S j 1 + S j 2 < (3 / 2) * R₀ := fun j => by
    have hmem := (Finset.mem_filter.mp (e_f j).1.2).2.1
    have h1 := hS_bound (e_f j).1.1.1
    have h2 := hS_bound (e_f j).1.1.2.1
    have h3 := hS_bound (e_f j).1.1.2.2
    dsimp [S]; linarith
  have heq94 : ∀ j i, f j i 0 ≠ 0 → ∑ l ∈ Finset.univ.erase i, S j l < (5 / 4) * R₀ := by
    intro j i hne
    have hmem := (Finset.mem_filter.mp (e_f j).1.2).2.2
    have ha0 : ∀ (a : Fin M_f), φ_f a 0 ≠ 0 → a.val = 0 := fun a h => by
      by_contra hne0
      have h1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
      exact h (partUnit_zero_of_le hδ_f_pos a (Nat.pos_of_ne_zero hne0) (by nlinarith))
    fin_cases i
    · have h0 : (e_f j).1.1.1.val = 0 := ha0 _ fun h => hne (by simp [f, h])
      show ∑ l ∈ Finset.univ.erase (0 : Fin 3), S j l < 5 / 4 * R₀
      have hsum : ∑ l ∈ Finset.univ.erase (0 : Fin 3), S j l = S j 1 + S j 2 := by
        rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
      rw [hsum]; dsimp [S]
      linarith [hmem.1 h0, hS_bound (e_f j).1.1.2.1, hS_bound (e_f j).1.1.2.2]
    · have h0 : (e_f j).1.1.2.1.val = 0 := ha0 _ fun h => hne (by simp [f, h])
      show ∑ l ∈ Finset.univ.erase (1 : Fin 3), S j l < 5 / 4 * R₀
      have hsum : ∑ l ∈ Finset.univ.erase (1 : Fin 3), S j l = S j 0 + S j 2 := by
        rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.sum_pair (by decide)]
      rw [hsum]; dsimp [S]
      linarith [hmem.2.1 h0, hS_bound (e_f j).1.1.1, hS_bound (e_f j).1.1.2.2]
    · have h0 : (e_f j).1.1.2.2.val = 0 := ha0 _ fun h => hne (by simp [f, h])
      show ∑ l ∈ Finset.univ.erase (2 : Fin 3), S j l < 5 / 4 * R₀
      have hsum : ∑ l ∈ Finset.univ.erase (2 : Fin 3), S j l = S j 0 + S j 1 := by
        rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)]
      rw [hsum]; dsimp [S]
      linarith [hmem.2.2 h0, hS_bound (e_f j).1.1.1, hS_bound (e_f j).1.1.2.1]
  have hf_smooth : ∀ j i, ContDiff ℝ ∞ (f j i) := fun j i => by
    fin_cases i <;> exact (leftCutoff_contDiff.mul (partUnit_contDiff _ _ _)).mul (contDiff_id.pow _)
  have hf_supp_le : ∀ j i t, S j i < t → f j i t = 0 := fun j i t ht => by
    fin_cases i <;> (dsimp [f, φ_f]; rw [partUnit_zero_of_ge hδ_f_pos _ ht.le]; ring)
  have hf_compact : ∀ j i, HasCompactSupport (f j i) := fun j i =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := S j i)) fun t ht => by
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt; apply ht
        fin_cases i <;> (dsimp [f]; rw [leftCutoff_zero hlt.le]; ring)
      · by_contra hgt; push Not at hgt; exact ht (hf_supp_le j i t hgt)
  -- Derivative formula for `f j i` on `[0, 1]`
  have hderiv_f : ∀ j i t, 0 ≤ t →
      deriv (f j i) t =
        let p := e_f j
        match i with
        | 0 => deriv (φ_f p.1.1.1) t * t ^ degX_f p.2.1 + φ_f p.1.1.1 t * deriv (fun r => r ^ degX_f p.2.1) t
        | 1 => deriv (φ_f p.1.1.2.1) t * t ^ degX_f p.2.2.1 + φ_f p.1.1.2.1 t * deriv (fun r => r ^ degX_f p.2.2.1) t
        | 2 => deriv (φ_f p.1.1.2.2) t * t ^ degX_f p.2.2.2 + φ_f p.1.1.2.2 t * deriv (fun r => r ^ degX_f p.2.2.2) t := by
    intro j i t ht
    have haux : ∀ (u : Fin M_f) (k : ℕ),
        deriv (fun r => leftCutoff r * φ_f u r * r ^ k) t =
          deriv (φ_f u) t * t ^ k + φ_f u t * deriv (fun r => r ^ k) t := fun u k => by
      have hev : (fun r => leftCutoff r * φ_f u r * r ^ k) =ᶠ[𝓝 t] fun r => φ_f u r * r ^ k := by
        filter_upwards [Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < t)] with r hr
        rw [leftCutoff_one hr.le, one_mul]
      rw [hev.deriv_eq]
      exact (((partUnit_contDiff δ_f M_f u).differentiable (by simp) t).hasDerivAt.mul
        (hasDerivAt_pow k t).differentiableAt.hasDerivAt).deriv
    fin_cases i
    · exact haux _ _
    · exact haux _ _
    · exact haux _ _
  -- Helper: polynomial derivatives of `conv3D n_f (H_lc (false, false, false))` match `conv3D n_f (H_lc b)`
  let dp : Bool → ℕ → ℝ → ℝ
    | false, k, t => t ^ k
    | true,  k, t => deriv (fun r => r ^ k) t
  have hconv_poly : ∀ (b : Bool × Bool × Bool) (x y z : ℝ),
      (∑ l₁ : Fin L_f, ∑ l₂ : Fin L_f, ∑ l₃ : Fin L_f,
        (coeff_f l₁ * coeff_f l₂ * coeff_f l₃ *
          ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            H_lc (false, false, false) (s, t, u) * s ^ degS_f l₁ * t ^ degS_f l₂ * u ^ degS_f l₃) *
        dp b.1 (degX_f l₁) x * dp b.2.1 (degX_f l₂) y * dp b.2.2 (degX_f l₃) z) =
      conv3D n_f (H_lc b) x y z := by
    have hK_dp : ∀ (bo : Bool) (r s : ℝ),
        (if bo then deriv (landauKer n_f) (r - s) else landauKer n_f (r - s)) =
          ∑ l : Fin L_f, coeff_f l * dp bo (degX_f l) r * s ^ degS_f l := fun bo r s => by
      cases bo
      · simpa [dp] using hexp_f r s
      · dsimp [dp]
        have h1 : HasDerivAt (fun w => landauKer n_f (w - s)) (deriv (landauKer n_f) (r - s)) r := by
          exact ((landauKer_contDiff n_f).differentiable (by simp) (r - s)).hasDerivAt.comp_sub_const r s
        have h2 : HasDerivAt (fun w => landauKer n_f (w - s))
            (∑ l : Fin L_f, coeff_f l * deriv (fun w => w ^ degX_f l) r * s ^ degS_f l) r := by
          rw [show (fun w => landauKer n_f (w - s)) = fun w => ∑ l : Fin L_f, coeff_f l * w ^ degX_f l * s ^ degS_f l
            from funext fun w => hexp_f w s]
          exact HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
            (((hasDerivAt_pow (degX_f l) r).differentiableAt.hasDerivAt).const_mul (coeff_f l)).mul_const (s ^ degS_f l)
        exact h1.unique h2
    -- Differentiating `conv3D` directly in `x`, `y`, `z`
    have hK_int : ∀ (b : Bool × Bool × Bool) (x y z : ℝ),
        conv3D n_f (H_lc b) x y z =
          ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            H_lc (false, false, false) (s, t, u) *
              (if b.1 then deriv (landauKer n_f) (x - s) else landauKer n_f (x - s)) *
              (if b.2.1 then deriv (landauKer n_f) (y - t) else landauKer n_f (y - t)) *
              (if b.2.2 then deriv (landauKer n_f) (z - u) else landauKer n_f (z - u)) := by
      have hconv_d_x : ∀ {h h' : ℝ × ℝ × ℝ → ℝ}, Continuous h → Continuous h' →
          (∀ s t u, HasDerivAt (fun r => h (r, t, u)) (h' (s, t, u)) s) →
          (∀ t u, h (-1, t, u) = 0) → (∀ t u, h (1, t, u) = 0) →
          ∀ (K₂ K₃ : ℝ → ℝ), Continuous K₂ → Continuous K₃ →
          ∀ x : ℝ, (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
              h' (s, t, u) * landauKer n_f (x - s) * K₂ t * K₃ u) =
            ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
              h (s, t, u) * deriv (landauKer n_f) (x - s) * K₂ t * K₃ u := by
        intro h h' hh hh' hd hm1 hp1 K₂ K₃ hK₂ hK₃ x
        let g : ℝ → ℝ := fun s => ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, h (s, t, u) * K₂ t * K₃ u
        let g' : ℝ → ℝ := fun s => ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, h' (s, t, u) * K₂ t * K₃ u
        have hdg : ∀ s, HasDerivAt g (g' s) s := fun s =>
          hasDerivAt_doubleIntegral_param hh hh' hd hK₂ hK₃ s
        have hg'_c : Continuous g' := by
          have hF' : Continuous (fun p : (ℝ × ℝ) × ℝ => h' (p.1.1, p.1.2, p.2) * K₂ p.1.2 * K₃ p.2) := by
            fun_prop
          exact continuous_intervalIntegral_param
            (f := fun s t => ∫ u in (-1 : ℝ)..1, h' (s, t, u) * K₂ t * K₃ u)
            (continuous_intervalIntegral_param hF')
        have hg_cd : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
          ⟨fun s => (hdg s).differentiableAt,
           by rw [show deriv g = g' from funext fun s => (hdg s).deriv]; exact hg'_c⟩
        have h1 : (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            h' (s, t, u) * landauKer n_f (x - s) * K₂ t * K₃ u) = conv1D n_f g' x := by
          unfold conv1D; congr 1; ext s; dsimp [g']
          rw [← intervalIntegral.integral_mul_const]; congr 1; ext t
          rw [← intervalIntegral.integral_mul_const]; congr 1; ext u; ring
        have h2 : (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            h (s, t, u) * deriv (landauKer n_f) (x - s) * K₂ t * K₃ u) =
            ∫ s in (-1 : ℝ)..1, g s * deriv (landauKer n_f) (x - s) := by
          congr 1; ext s; dsimp [g]
          rw [← intervalIntegral.integral_mul_const]; congr 1; ext t
          rw [← intervalIntegral.integral_mul_const]; congr 1; ext u; ring
        rw [h1, h2, ← show deriv g = g' from funext fun s => (hdg s).deriv,
          ← deriv_conv1D n_f hg_cd (by simp [g, hm1]) (by simp [g, hp1]) x,
          (conv1D_hasDerivAt n_f hg_cd.continuous x).deriv]
      have hK_c : Continuous (landauKer n_f) := (landauKer_contDiff n_f).continuous
      have hdK_c : Continuous (deriv (landauKer n_f)) := (landauKer_contDiff n_f).continuous_deriv (by simp)
      rintro ⟨b₀', b₁', b₂'⟩ x y z
      revert b₀' b₁' b₂'
      intro b₀ b₁ b₂
      have hstep_x : ∀ b₁ b₂ (K₂ K₃ : ℝ → ℝ), Continuous K₂ → Continuous K₃ →
          (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            H_lc (true, b₁, b₂) (s, t, u) * landauKer n_f (x - s) * K₂ t * K₃ u) =
          ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            H_lc (false, b₁, b₂) (s, t, u) * deriv (landauKer n_f) (x - s) * K₂ t * K₃ u :=
        fun b₁ b₂ K₂ K₃ hK₂ hK₃ => hconv_d_x (hH_lc_mp.cont _) (hH_lc_mp.cont _)
          (hH_lc_mp.derivX b₁ b₂)
          (fun t u => hH_lc_supp _ (-1, t, u) (Or.inl le_rfl))
          (fun t u => hH_lc_supp _ (1, t, u) (Or.inr (Or.inl le_rfl))) K₂ K₃ hK₂ hK₃ x
      have hstep_y : ∀ b₀ b₂ (K₁ K₃ : ℝ → ℝ), Continuous K₁ → Continuous K₃ →
          (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            H_lc (b₀, true, b₂) (s, t, u) * K₁ s * landauKer n_f (y - t) * K₃ u) =
          ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            H_lc (b₀, false, b₂) (s, t, u) * K₁ s * deriv (landauKer n_f) (y - t) * K₃ u := by
        intro b₀ b₂ K₁ K₃ hK₁ hK₃
        have hsw : ∀ (f' : ℝ × ℝ × ℝ → ℝ) (K₂ : ℝ → ℝ), Continuous f' → Continuous K₂ →
            (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, f' (s, t, u) * K₁ s * K₂ t * K₃ u) =
            ∫ t in (-1 : ℝ)..1, ∫ s in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, f' (s, t, u) * K₂ t * K₁ s * K₃ u := by
          intro f' K₂ hf' hK₂
          have hGc : Continuous (fun p : ℝ × ℝ => ∫ u in (-1 : ℝ)..1,
              f' (p.1, p.2, u) * K₁ p.1 * K₂ p.2 * K₃ u) :=
            continuous_intervalIntegral_param
              ((((hf'.comp ((continuous_fst.comp continuous_fst).prodMk
                ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).mul
                (hK₁.comp (continuous_fst.comp continuous_fst))).mul
                (hK₂.comp (continuous_snd.comp continuous_fst))).mul (hK₃.comp continuous_snd))
          refine (intervalIntegral_swap_of_continuous (G := fun s t => ∫ u in (-1 : ℝ)..1,
              f' (s, t, u) * K₁ s * K₂ t * K₃ u) hGc _ _ _ _).trans ?_
          congr 1; ext t; congr 1; ext s; congr 1; ext u; ring
        have hmain := hconv_d_x
          (h := fun p => H_lc (b₀, false, b₂) (p.2.1, p.1, p.2.2))
          (h' := fun p => H_lc (b₀, true, b₂) (p.2.1, p.1, p.2.2))
          ((hH_lc_mp.cont _).comp ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
          ((hH_lc_mp.cont _).comp ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
          (fun s t u => hH_lc_mp.derivY b₀ b₂ t s u)
          (fun t u => hH_lc_supp _ (t, -1, u) (Or.inr (Or.inr (Or.inl le_rfl))))
          (fun t u => hH_lc_supp _ (t, 1, u) (Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))))
          K₁ K₃ hK₁ hK₃ y
        exact (hsw (H_lc (b₀, true, b₂)) (fun t => landauKer n_f (y - t)) (hH_lc_mp.cont _)
            (show Continuous (fun t => landauKer n_f (y - t)) by fun_prop)).trans
          (hmain.trans (hsw (H_lc (b₀, false, b₂)) (fun t => deriv (landauKer n_f) (y - t)) (hH_lc_mp.cont _)
            (show Continuous (fun t => deriv (landauKer n_f) (y - t)) by fun_prop)).symm)
      have hstep_z : ∀ b₀ b₁ (K₁ K₂ : ℝ → ℝ), Continuous K₁ → Continuous K₂ →
          (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            H_lc (b₀, b₁, true) (s, t, u) * K₁ s * K₂ t * landauKer n_f (z - u)) =
          ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
            H_lc (b₀, b₁, false) (s, t, u) * K₁ s * K₂ t * deriv (landauKer n_f) (z - u) := by
        intro b₀ b₁ K₁ K₂ hK₁ hK₂
        refine intervalIntegral.integral_congr fun s _ =>
          intervalIntegral.integral_congr fun t _ => ?_
        have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (u := fun u => H_lc (b₀, b₁, false) (s, t, u))
          (v := fun u => -landauKer n_f (z - u))
          (u' := fun u => H_lc (b₀, b₁, true) (s, t, u))
          (v' := fun u => deriv (landauKer n_f) (z - u))
          (a := -1) (b := 1)
          (fun u _ => hH_lc_mp.derivZ b₀ b₁ s t u)
          (fun u _ => by
            have := (((landauKer_contDiff n_f).differentiable (by simp) (z - u)).hasDerivAt.comp_const_sub z u).neg
            rw [neg_neg] at this
            exact this)
          (((hH_lc_mp.cont _).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
          ((hdK_c.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
        have hm1 : H_lc (b₀, b₁, false) (s, t, -1) = 0 :=
          hH_lc_supp _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))))
        have hp1 : H_lc (b₀, b₁, false) (s, t, 1) = 0 :=
          hH_lc_supp _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))))
        simp only [hm1, hp1, zero_mul, sub_zero] at hIBP
        have h1 : (∫ u in (-1 : ℝ)..1, H_lc (b₀, b₁, true) (s, t, u) * K₁ s * K₂ t * landauKer n_f (z - u)) =
            (K₁ s * K₂ t) * ∫ u in (-1 : ℝ)..1, H_lc (b₀, b₁, true) (s, t, u) * landauKer n_f (z - u) := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
        have h2 : (∫ u in (-1 : ℝ)..1, H_lc (b₀, b₁, false) (s, t, u) * K₁ s * K₂ t * deriv (landauKer n_f) (z - u)) =
            (K₁ s * K₂ t) * ∫ u in (-1 : ℝ)..1, H_lc (b₀, b₁, false) (s, t, u) * deriv (landauKer n_f) (z - u) := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
        rw [h1, h2]; congr 1
        rw [hIBP]; simp [mul_neg, intervalIntegral.integral_neg]
      unfold conv3D
      have hK_c' : Continuous (fun s => landauKer n_f (x - s)) := hK_c.comp (continuous_const.sub continuous_id)
      have hdK_c' : Continuous (fun s => deriv (landauKer n_f) (x - s)) := hdK_c.comp (continuous_const.sub continuous_id)
      have hKy_c : Continuous (fun t => landauKer n_f (y - t)) := hK_c.comp (continuous_const.sub continuous_id)
      have hdKy_c : Continuous (fun t => deriv (landauKer n_f) (y - t)) := hdK_c.comp (continuous_const.sub continuous_id)
      have hKz_c : Continuous (fun u => landauKer n_f (z - u)) := hK_c.comp (continuous_const.sub continuous_id)
      have hdKz_c : Continuous (fun u => deriv (landauKer n_f) (z - u)) := hdK_c.comp (continuous_const.sub continuous_id)
      cases b₀ <;> cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hstep_z false false _ _ hK_c' hKy_c
      · exact hstep_y false false _ _ hK_c' hKz_c
      · exact (hstep_z false true _ _ hK_c' hKy_c).trans (hstep_y false false _ _ hK_c' hdKz_c)
      · exact hstep_x false false _ _ hKy_c hKz_c
      · exact (hstep_z true false _ _ hK_c' hKy_c).trans (hstep_x false false _ _ hKy_c hdKz_c)
      · exact (hstep_y true false _ _ hK_c' hKz_c).trans (hstep_x false false _ _ hdKy_c hKz_c)
      · exact ((hstep_z true true _ _ hK_c' hKy_c).trans
          (hstep_y true false _ _ hK_c' hdKz_c)).trans (hstep_x false false _ _ hdKy_c hdKz_c)
    intro b x y z
    rw [hK_int b x y z]
    have hker : ∀ s t u,
        H_lc (false, false, false) (s, t, u) *
          (if b.1 then deriv (landauKer n_f) (x - s) else landauKer n_f (x - s)) *
          (if b.2.1 then deriv (landauKer n_f) (y - t) else landauKer n_f (y - t)) *
          (if b.2.2 then deriv (landauKer n_f) (z - u) else landauKer n_f (z - u)) =
        ∑ l₁ : Fin L_f, ∑ l₂ : Fin L_f, ∑ l₃ : Fin L_f,
          (coeff_f l₁ * coeff_f l₂ * coeff_f l₃ *
            dp b.1 (degX_f l₁) x * dp b.2.1 (degX_f l₂) y * dp b.2.2 (degX_f l₃) z) *
          (H_lc (false, false, false) (s, t, u) *
            s ^ degS_f l₁ * t ^ degS_f l₂ * u ^ degS_f l₃) := by
      intro s t u
      rw [hK_dp b.1 x s, hK_dp b.2.1 y t, hK_dp b.2.2 z u]
      generalize H_lc (false, false, false) (s, t, u) = A
      rw [mul_sum_mul_sum_mul_sum]
      exact Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ =>
        Finset.sum_congr rfl fun l₃ _ => by ring
    simp_rw [hker]
    have hHc := hH_lc_mp.cont (false, false, false)
    have hiu : ∀ s t, (∫ u in (-1 : ℝ)..1, ∑ l₁ : Fin L_f, ∑ l₂ : Fin L_f, ∑ l₃ : Fin L_f,
        (coeff_f l₁ * coeff_f l₂ * coeff_f l₃ *
          dp b.1 (degX_f l₁) x * dp b.2.1 (degX_f l₂) y * dp b.2.2 (degX_f l₃) z) *
        (H_lc (false, false, false) (s, t, u) * s ^ degS_f l₁ * t ^ degS_f l₂ * u ^ degS_f l₃)) =
      ∑ l₁ : Fin L_f, ∑ l₂ : Fin L_f, ∑ l₃ : Fin L_f,
        (coeff_f l₁ * coeff_f l₂ * coeff_f l₃ *
          dp b.1 (degX_f l₁) x * dp b.2.1 (degX_f l₂) y * dp b.2.2 (degX_f l₃) z) *
        ∫ u in (-1 : ℝ)..1, H_lc (false, false, false) (s, t, u) * s ^ degS_f l₁ * t ^ degS_f l₂ * u ^ degS_f l₃ := by
      intro s t
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l₁ _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun l₂ _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun l₃ _ => intervalIntegral.integral_const_mul _ _
          · intro l₃ _; exact (continuous_const.mul ((((hHc.comp (continuous_const.prodMk
              (continuous_const.prodMk continuous_id))).mul continuous_const).mul continuous_const).mul
              (continuous_pow _))).intervalIntegrable _ _
        · intro l₂ _; exact (continuous_finsetSum _ fun l₃ _ => continuous_const.mul
            ((((hHc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
              continuous_const).mul continuous_const).mul (continuous_pow _))).intervalIntegrable _ _
      · intro l₁ _; exact (continuous_finsetSum _ fun l₂ _ => continuous_finsetSum _ fun l₃ _ =>
          continuous_const.mul ((((hHc.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).mul continuous_const).mul continuous_const).mul
            (continuous_pow _))).intervalIntegrable _ _
    simp_rw [hiu]
    have hit : ∀ s, (∫ t in (-1 : ℝ)..1, ∑ l₁ : Fin L_f, ∑ l₂ : Fin L_f, ∑ l₃ : Fin L_f,
        (coeff_f l₁ * coeff_f l₂ * coeff_f l₃ *
          dp b.1 (degX_f l₁) x * dp b.2.1 (degX_f l₂) y * dp b.2.2 (degX_f l₃) z) *
        ∫ u in (-1 : ℝ)..1, H_lc (false, false, false) (s, t, u) * s ^ degS_f l₁ * t ^ degS_f l₂ * u ^ degS_f l₃) =
      ∑ l₁ : Fin L_f, ∑ l₂ : Fin L_f, ∑ l₃ : Fin L_f,
        (coeff_f l₁ * coeff_f l₂ * coeff_f l₃ *
          dp b.1 (degX_f l₁) x * dp b.2.1 (degX_f l₂) y * dp b.2.2 (degX_f l₃) z) *
        ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
          H_lc (false, false, false) (s, t, u) * s ^ degS_f l₁ * t ^ degS_f l₂ * u ^ degS_f l₃ := by
      intro s
      have hc_l : ∀ l₁ l₂ l₃, Continuous (fun t => ∫ u in (-1 : ℝ)..1,
          H_lc (false, false, false) (s, t, u) * s ^ degS_f l₁ * t ^ degS_f l₂ * u ^ degS_f l₃) :=
        fun l₁ l₂ l₃ => continuous_intervalIntegral_param
          ((((hHc.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).mul
            continuous_const).mul ((continuous_pow _).comp continuous_fst)).mul
            ((continuous_pow _).comp continuous_snd))
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l₁ _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun l₂ _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun l₃ _ => intervalIntegral.integral_const_mul _ _
          · intro l₃ _; exact (continuous_const.mul (hc_l l₁ l₂ l₃)).intervalIntegrable _ _
        · intro l₂ _; exact (continuous_finsetSum _ fun l₃ _ =>
            continuous_const.mul (hc_l l₁ l₂ l₃)).intervalIntegrable _ _
      · intro l₁ _; exact (continuous_finsetSum _ fun l₂ _ => continuous_finsetSum _ fun l₃ _ =>
          continuous_const.mul (hc_l l₁ l₂ l₃)).intervalIntegrable _ _
    simp_rw [hit]
    have hc_s : ∀ l₁ l₂ l₃, Continuous (fun s => ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
        H_lc (false, false, false) (s, t, u) * s ^ degS_f l₁ * t ^ degS_f l₂ * u ^ degS_f l₃) :=
      fun l₁ l₂ l₃ => continuous_intervalIntegral_param (continuous_intervalIntegral_param
        ((((hHc.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).mul
          ((continuous_pow _).comp (continuous_fst.comp continuous_fst))).mul
          ((continuous_pow _).comp (continuous_snd.comp continuous_fst))).mul
          ((continuous_pow _).comp continuous_snd)))
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l₂ _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun l₃ _ => by
            rw [intervalIntegral.integral_const_mul]; ring
        · intro l₃ _; exact (continuous_const.mul (hc_s l₁ l₂ l₃)).intervalIntegrable _ _
      · intro l₂ _; exact (continuous_finsetSum _ fun l₃ _ =>
          continuous_const.mul (hc_s l₁ l₂ l₃)).intervalIntegrable _ _
    · intro l₁ _; exact (continuous_finsetSum _ fun l₂ _ => continuous_finsetSum _ fun l₃ _ =>
        continuous_const.mul (hc_s l₁ l₂ l₃)).intervalIntegrable _ _
  -- Step 4: Leibniz formulas and uniform approximation for `F₄` and `M₄ i` on `[0, 1]`
  let F₄ : ℝ × ℝ × ℝ → ℝ := fun p =>
    ∑ j : Fin (Fintype.card Idx_f), c j * deriv (f j 0) p.1 * deriv (f j 1) p.2.1 * deriv (f j 2) p.2.2
  let K : Fin L_f → Fin L_f → Fin L_f → ℝ := fun l₁ l₂ l₃ =>
    coeff_f l₁ * coeff_f l₂ * coeff_f l₃ *
      ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
        H_lc (false, false, false) (s, t, u) * s ^ degS_f l₁ * t ^ degS_f l₂ * u ^ degS_f l₃
  have hsep : ∀ (β₁ β₂ β₃ : Type) [Fintype β₁] [Fintype β₂] [Fintype β₃]
      (F : Fin (Fintype.card Idx_f) → ℝ)
      (a₁ : Fin M_f → β₁ → ℝ) (a₂ : Fin M_f → β₂ → ℝ) (a₃ : Fin M_f → β₃ → ℝ)
      (p₁ : ℕ → β₁ → ℝ) (p₂ : ℕ → β₂ → ℝ) (p₃ : ℕ → β₃ → ℝ),
      (∀ p : Idx_f, F (e_f.symm p) = K p.2.1 p.2.2.1 p.2.2.2 *
        (∑ b, a₁ p.1.1.1 b * p₁ (degX_f p.2.1) b) *
        (∑ b, a₂ p.1.1.2.1 b * p₂ (degX_f p.2.2.1) b) *
        (∑ b, a₃ p.1.1.2.2 b * p₃ (degX_f p.2.2.2) b)) →
      ∑ j, F j = ∑ b₁, ∑ b₂, ∑ b₃,
        (∑ q ∈ kept_f, a₁ q.1 b₁ * a₂ q.2.1 b₂ * a₃ q.2.2 b₃) *
        (∑ l₁, ∑ l₂, ∑ l₃,
          K l₁ l₂ l₃ * p₁ (degX_f l₁) b₁ * p₂ (degX_f l₂) b₂ * p₃ (degX_f l₃) b₃) := by
    intro β₁ β₂ β₃ _ _ _ F a₁ a₂ a₃ p₁ p₂ p₃ hF
    rw [← Equiv.sum_comp e_f.symm F]
    refine (Finset.sum_congr rfl fun p _ => hF p).trans ?_
    refine (sum_tensor_separate K (fun q : kept_f => a₁ q.1.1) (fun q : kept_f => a₂ q.1.2.1)
      (fun q : kept_f => a₃ q.1.2.2) (fun l => p₁ (degX_f l)) (fun l => p₂ (degX_f l))
      (fun l => p₃ (degX_f l))).trans ?_
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun b₃ _ => ?_
    rw [Finset.sum_coe_sort kept_f (fun q => a₁ q.1 b₁ * a₂ q.2.1 b₂ * a₃ q.2.2 b₃)]
  have hF₄_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      F₄ (x, y, z) =
        ∑ b : Bool × Bool × Bool, dΦ b (x, y, z) * conv3D n_f (H_lc (!b.1, !b.2.1, !b.2.2)) x y z := by
    intro x hx y hy z hz
    refine (hsep Bool Bool Bool (fun j => c j * deriv (f j 0) x * deriv (f j 1) y * deriv (f j 2) z)
      (fun m b => dφ b m x) (fun m b => dφ b m y) (fun m b => dφ b m z)
      (fun k b => dp (!b) k x) (fun k b => dp (!b) k y) (fun k b => dp (!b) k z) fun p => ?_).trans ?_
    · rw [hderiv_f _ 0 x hx.1, hderiv_f _ 1 y hy.1, hderiv_f _ 2 z hz.1]
      simp only [c, K, Equiv.apply_symm_apply, Fintype.sum_bool, Bool.not_true, Bool.not_false,
        dφ, dp]
    · simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
        Finset.sum_congr rfl fun b₃ _ => ?_
      exact congrArg (dΦ (b₁, b₂, b₃) (x, y, z) * ·) (hconv_poly (!b₁, !b₂, !b₃) x y z)
  -- Local `Φ = 1` on `Good` points and `h_base ≡ 0` outside `Good`
  let Good : ℝ × ℝ × ℝ → Prop := fun p =>
    p.1 + p.2.1 + p.2.2 < (3 / 2) * R₀ - δ₂ / 2 + δ_f / 2 ∧
    (p.1 < (3 / 2) * δ_f → p.2.1 + p.2.2 < (5 / 4) * R₀ - δ₂ / 2 + δ_f / 2) ∧
    (p.2.1 < (3 / 2) * δ_f → p.1 + p.2.2 < (5 / 4) * R₀ - δ₂ / 2 + δ_f / 2) ∧
    (p.2.2 < (3 / 2) * δ_f → p.1 + p.2.1 < (5 / 4) * R₀ - δ₂ / 2 + δ_f / 2)
  have hΦ_one_open : ∀ p : ℝ × ℝ × ℝ,
      p.1 ∈ Set.Icc 0 1 → p.2.1 ∈ Set.Icc 0 1 → p.2.2 ∈ Set.Icc 0 1 → Good p →
      ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ ∀ r ∈ U, dΦ (false, false, false) r = 1 := by
    intro p hx hy hz hG
    have hlt1 : p.1 < 1 := by linarith [hG.1, hy.1, hz.1]
    have hlt2 : p.2.1 < 1 := by linarith [hG.1, hx.1, hz.1]
    have hlt3 : p.2.2 < 1 := by linarith [hG.1, hx.1, hy.1]
    have hlt : ∀ {f g : ℝ × ℝ × ℝ → ℝ}, Continuous f → Continuous g → f p < g p →
        ∀ᶠ r in 𝓝 p, f r < g r := fun hf hg h => (isOpen_lt hf hg).mem_nhds h
    have himp : ∀ (P : Prop) {f g : ℝ × ℝ × ℝ → ℝ}, Continuous f → Continuous g →
        (P → f p < g p) → ∀ᶠ r in 𝓝 p, P → f r < g r := fun P f g hf hg h => by
      by_cases hP : P
      · exact (hlt hf hg (h hP)).mono fun r hr _ => hr
      · exact Filter.Eventually.of_forall fun r h' => absurd h' hP
    have hev : ∀ᶠ r in 𝓝 p, dΦ (false, false, false) r = 1 := by
      filter_upwards [
        hlt (f := fun _ => -δ_f / 6) (g := fun r => r.1) (by fun_prop) (by fun_prop)
          (by linarith [hx.1]),
        hlt (f := fun _ => -δ_f / 6) (g := fun r => r.2.1) (by fun_prop) (by fun_prop)
          (by linarith [hy.1]),
        hlt (f := fun _ => -δ_f / 6) (g := fun r => r.2.2) (by fun_prop) (by fun_prop)
          (by linarith [hz.1]),
        hlt (f := fun r => r.1) (g := fun _ => 1) (by fun_prop) (by fun_prop) hlt1,
        hlt (f := fun r => r.2.1) (g := fun _ => 1) (by fun_prop) (by fun_prop) hlt2,
        hlt (f := fun r => r.2.2) (g := fun _ => 1) (by fun_prop) (by fun_prop) hlt3,
        hlt (f := fun r => r.1 + r.2.1 + r.2.2)
          (g := fun _ => (3 / 2) * R₀ - δ₂ / 2 + δ_f / 2) (by fun_prop) (by fun_prop) hG.1,
        himp ((3 / 2) * δ_f ≤ p.1) (f := fun _ => (5 / 4) * δ_f) (g := fun r => r.1)
          (by fun_prop) (by fun_prop) (fun h => by linarith),
        himp (p.1 < (3 / 2) * δ_f) (f := fun r => r.2.1 + r.2.2)
          (g := fun _ => (5 / 4) * R₀ - δ₂ / 2 + δ_f / 2) (by fun_prop) (by fun_prop) hG.2.1,
        himp ((3 / 2) * δ_f ≤ p.2.1) (f := fun _ => (5 / 4) * δ_f) (g := fun r => r.2.1)
          (by fun_prop) (by fun_prop) (fun h => by linarith),
        himp (p.2.1 < (3 / 2) * δ_f) (f := fun r => r.1 + r.2.2)
          (g := fun _ => (5 / 4) * R₀ - δ₂ / 2 + δ_f / 2) (by fun_prop) (by fun_prop) hG.2.2.1,
        himp ((3 / 2) * δ_f ≤ p.2.2) (f := fun _ => (5 / 4) * δ_f) (g := fun r => r.2.2)
          (by fun_prop) (by fun_prop) (fun h => by linarith),
        himp (p.2.2 < (3 / 2) * δ_f) (f := fun r => r.1 + r.2.1)
          (g := fun _ => (5 / 4) * R₀ - δ₂ / 2 + δ_f / 2) (by fun_prop) (by fun_prop) hG.2.2.2]
        with r hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr13
      have hlow : ∀ (a : Fin M_f) (t : ℝ), -δ_f / 6 < t → φ_f a t ≠ 0 →
          max ((a.val : ℝ) * δ_f - δ_f / 4) 0 < t + δ_f / 6 := fun a t ht hne => by
        refine max_lt ?_ (by linarith)
        by_cases ha : a.val = 0
        · simp [ha]; linarith
        · by_contra hc; push Not at hc
          exact hne (partUnit_zero_of_le hδ_f_pos a (Nat.pos_of_ne_zero ha) (by linarith))
      have hsum : ∑ q ∈ kept_f, φ_f q.1 r.1 * φ_f q.2.1 r.2.1 * φ_f q.2.2 r.2.2 =
          ∑ q : Fin M_f × Fin M_f × Fin M_f, φ_f q.1 r.1 * φ_f q.2.1 r.2.1 * φ_f q.2.2 r.2.2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
        by_contra hne
        have h1ne : φ_f q.1 r.1 ≠ 0 := fun h => hne (by simp [h])
        have h2ne : φ_f q.2.1 r.2.1 ≠ 0 := fun h => hne (by simp [h])
        have h3ne : φ_f q.2.2 r.2.2 ≠ 0 := fun h => hne (by simp [h])
        have hl1 := hlow q.1 r.1 hr1 h1ne
        have hl2 := hlow q.2.1 r.2.1 hr2 h2ne
        have hl3 := hlow q.2.2 r.2.2 hr3 h3ne
        refine hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, ?_, ?_, ?_⟩)
        · intro h0
          have hp1 : p.1 < (3 / 2) * δ_f := by
            by_contra hc; push Not at hc
            have hgt := hr8 hc
            exact h1ne (partUnit_zero_of_ge hδ_f_pos q.1 (by simp [h0]; linarith))
          linarith [hr9 hp1]
        · intro h0
          have hp2 : p.2.1 < (3 / 2) * δ_f := by
            by_contra hc; push Not at hc
            have hgt := hr10 hc
            exact h2ne (partUnit_zero_of_ge hδ_f_pos q.2.1 (by simp [h0]; linarith))
          linarith [hr11 hp2]
        · intro h0
          have hp3 : p.2.2 < (3 / 2) * δ_f := by
            by_contra hc; push Not at hc
            have hgt := hr12 hc
            exact h3ne (partUnit_zero_of_ge hδ_f_pos q.2.2 (by simp [h0]; linarith))
          linarith [hr13 hp3]
      have hs1 : ∑ a, φ_f a r.1 = 1 := partUnit_sum_eq_one hδ_f_pos hM_f_ge hM_f_cov hr4.le
      have hs2 : ∑ a, φ_f a r.2.1 = 1 := partUnit_sum_eq_one hδ_f_pos hM_f_ge hM_f_cov hr5.le
      have hs3 : ∑ a, φ_f a r.2.2 = 1 := partUnit_sum_eq_one hδ_f_pos hM_f_ge hM_f_cov hr6.le
      show ∑ q ∈ kept_f, φ_f q.1 r.1 * φ_f q.2.1 r.2.1 * φ_f q.2.2 r.2.2 = 1
      rw [hsum, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.sum_mul_sum, hs1, hs2, hs3]
      ring
    obtain ⟨U, hU_one, hU_open, hpU⟩ := eventually_nhds_iff.mp hev
    exact ⟨U, hU_open, hpU, hU_one⟩
  have hh_base_zero_not_good : ∀ b (p : ℝ × ℝ × ℝ),
      0 ≤ p.1 → 0 ≤ p.2.1 → 0 ≤ p.2.2 → ¬Good p → h_base b p = 0 := by
    intro b p hx hy hz hng
    have hnot : (3 / 2) * R₀ - δ₂ / 2 < p.1 + p.2.1 + p.2.2 ∨
        (p.1 < (3 / 2) * δ_f ∧ (5 / 4) * R₀ - δ₂ / 2 ≤ p.2.1 + p.2.2) ∨
        (p.2.1 < (3 / 2) * δ_f ∧ (5 / 4) * R₀ - δ₂ / 2 ≤ p.1 + p.2.2) ∨
        (p.2.2 < (3 / 2) * δ_f ∧ (5 / 4) * R₀ - δ₂ / 2 ≤ p.1 + p.2.1) := by
      by_contra hc; push Not at hc; apply hng
      exact ⟨by linarith [hc.1], fun h => by linarith [hc.2.1 h],
             fun h => by linarith [hc.2.2.1 h], fun h => by linarith [hc.2.2.2 h]⟩
    rcases hnot with hs | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hh_base_vanish_sum b p hx hy hz hs
    · exact hh_base_vanish_face0 b p (by linarith) h2
    · rcases b with ⟨b₀, b₁, b₂⟩
      rw [hh_base_swap12 b₀ b₁ b₂ p.1 p.2.1 p.2.2]
      exact hh_base_vanish_face0 _ (p.2.1, p.1, p.2.2) (by linarith) h2
    · rcases b with ⟨b₀, b₁, b₂⟩
      rw [hh_base_swap23 b₀ b₁ b₂ p.1 p.2.1 p.2.2, hh_base_swap12 b₀ b₂ b₁ p.1 p.2.2 p.2.1]
      exact hh_base_vanish_face0 _ (p.2.2, p.1, p.2.1) (by linarith) h2
  -- Derivatives of `dΦ (false, false, false)` vanish on `Good` points
  have hdΦ_eq_one : ∀ b (p : ℝ × ℝ × ℝ),
      p.1 ∈ Set.Icc 0 1 → p.2.1 ∈ Set.Icc 0 1 → p.2.2 ∈ Set.Icc 0 1 → Good p →
      dΦ b p = if b = (false, false, false) then 1 else 0 := by
    intro b p hx hy hz hG
    obtain ⟨U, hU_open, hpU, hU_one⟩ := hΦ_one_open p hx hy hz hG
    have hdu : ∀ (q : Fin M_f) (t : ℝ), HasDerivAt (φ_f q) (deriv (φ_f q) t) t := fun q t =>
      ((partUnit_contDiff δ_f M_f q).differentiable (by simp) t).hasDerivAt
    have hd_x : ∀ c₁ c₂, ∀ r ∈ U,
        HasDerivAt (fun s => dΦ (false, c₁, c₂) (s, r.2.1, r.2.2)) (dΦ (true, c₁, c₂) r) r.1 :=
      fun c₁ c₂ r _ => HasDerivAt.fun_sum (u := kept_f) fun q _ =>
        ((hdu q.1 r.1).mul_const (dφ c₁ q.2.1 r.2.1)).mul_const (dφ c₂ q.2.2 r.2.2)
    have hd_y : ∀ c₀ c₂, ∀ r ∈ U,
        HasDerivAt (fun t => dΦ (c₀, false, c₂) (r.1, t, r.2.2)) (dΦ (c₀, true, c₂) r) r.2.1 :=
      fun c₀ c₂ r _ => HasDerivAt.fun_sum (u := kept_f) fun q _ =>
        ((hdu q.2.1 r.2.1).const_mul (dφ c₀ q.1 r.1)).mul_const (dφ c₂ q.2.2 r.2.2)
    have hd_z : ∀ c₀ c₁, ∀ r ∈ U,
        HasDerivAt (fun u => dΦ (c₀, c₁, false) (r.1, r.2.1, u)) (dΦ (c₀, c₁, true) r) r.2.2 :=
      fun c₀ c₁ r _ => HasDerivAt.fun_sum (u := kept_f) fun q _ =>
        (hdu q.2.2 r.2.2).const_mul (dφ c₀ q.1 r.1 * dφ c₁ q.2.1 r.2.1)
    have hev_const : ∀ (c : ℝ) (f' : ℝ × ℝ × ℝ → ℝ), (∀ r ∈ U, f' r = c) →
        ∀ r ∈ U, HasDerivAt (fun s => f' (s, r.2.1, r.2.2)) 0 r.1 := fun c f' hf' r hr => by
      have hsub : Filter.Tendsto (fun s => (s, r.2.1, r.2.2)) (𝓝 r.1) (𝓝 r) :=
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousAt
      have hev : (fun s => f' (s, r.2.1, r.2.2)) =ᶠ[𝓝 r.1] fun _ => c := by
        filter_upwards [hsub (hU_open.mem_nhds hr)] with s hs; exact hf' _ hs
      exact (hasDerivAt_const r.1 c).congr_of_eventuallyEq hev
    have hev_const_y : ∀ (c : ℝ) (f' : ℝ × ℝ × ℝ → ℝ), (∀ r ∈ U, f' r = c) →
        ∀ r ∈ U, HasDerivAt (fun t => f' (r.1, t, r.2.2)) 0 r.2.1 := fun c f' hf' r hr => by
      have hsub : Filter.Tendsto (fun t => (r.1, t, r.2.2)) (𝓝 r.2.1) (𝓝 r) :=
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
      have hev : (fun t => f' (r.1, t, r.2.2)) =ᶠ[𝓝 r.2.1] fun _ => c := by
        filter_upwards [hsub (hU_open.mem_nhds hr)] with t ht; exact hf' _ ht
      exact (hasDerivAt_const r.2.1 c).congr_of_eventuallyEq hev
    have hev_const_z : ∀ (c : ℝ) (f' : ℝ × ℝ × ℝ → ℝ), (∀ r ∈ U, f' r = c) →
        ∀ r ∈ U, HasDerivAt (fun u => f' (r.1, r.2.1, u)) 0 r.2.2 := fun c f' hf' r hr => by
      have hsub : Filter.Tendsto (fun u => (r.1, r.2.1, u)) (𝓝 r.2.2) (𝓝 r) :=
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
      have hev : (fun u => f' (r.1, r.2.1, u)) =ᶠ[𝓝 r.2.2] fun _ => c := by
        filter_upwards [hsub (hU_open.mem_nhds hr)] with u hu; exact hf' _ hu
      exact (hasDerivAt_const r.2.2 c).congr_of_eventuallyEq hev
    have h100 : ∀ r ∈ U, dΦ (true, false, false) r = 0 := fun r hr =>
      (hd_x false false r hr).unique (hev_const 1 _ hU_one r hr)
    have h010 : ∀ r ∈ U, dΦ (false, true, false) r = 0 := fun r hr =>
      (hd_y false false r hr).unique (hev_const_y 1 _ hU_one r hr)
    have h001 : ∀ r ∈ U, dΦ (false, false, true) r = 0 := fun r hr =>
      (hd_z false false r hr).unique (hev_const_z 1 _ hU_one r hr)
    have h110 : ∀ r ∈ U, dΦ (true, true, false) r = 0 := fun r hr =>
      (hd_x true false r hr).unique (hev_const 0 _ h010 r hr)
    have h101 : ∀ r ∈ U, dΦ (true, false, true) r = 0 := fun r hr =>
      (hd_x false true r hr).unique (hev_const 0 _ h001 r hr)
    have h011 : ∀ r ∈ U, dΦ (false, true, true) r = 0 := fun r hr =>
      (hd_y false true r hr).unique (hev_const_y 0 _ h001 r hr)
    have h111 : ∀ r ∈ U, dΦ (true, true, true) r = 0 := fun r hr =>
      (hd_x true true r hr).unique (hev_const 0 _ h011 r hr)
    rcases b with ⟨b₀, b₁, b₂⟩
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Prod.mk.injEq, reduceCtorEq, and_false, false_and]
    · exact hU_one p hpU
    · exact h001 p hpU
    · exact h010 p hpU
    · exact h011 p hpU
    · exact h100 p hpU
    · exact h101 p hpU
    · exact h110 p hpU
    · exact h111 p hpU
  -- Uniform error bound: `|F₄ p - (-F₃ p)| ≤ A_err * ε_f`
  have hF₄_approx : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |F₄ (x, y, z) - (-F₃ (x, y, z))| ≤ A_err * ε_f := by
    intro x hx y hy z hz
    rw [hF₄_eq x hx y hy z hz]
    by_cases hG : Good (x, y, z)
    · have hsum : (∑ b : Bool × Bool × Bool, dΦ b (x, y, z) * conv3D n_f (H_lc (!b.1, !b.2.1, !b.2.2)) x y z) =
          conv3D n_f (H_lc (true, true, true)) x y z := by
        simp_rw [hdΦ_eq_one _ (x, y, z) hx hy hz hG]; simp
      rw [hsum]
      exact (hn_f (true, true, true) x hx y hy z hz).trans
        (by nlinarith [hCΦ0, hε_f_pos])
    · have h0 : ∀ b, h_base b (x, y, z) = 0 := fun b =>
        hh_base_zero_not_good b (x, y, z) hx.1 hy.1 hz.1 hG
      have hF0 : -F₃ (x, y, z) = 0 := h0 (true, true, true)
      rw [hF0, sub_zero]
      calc |∑ b : Bool × Bool × Bool, dΦ b (x, y, z) * conv3D n_f (H_lc (!b.1, !b.2.1, !b.2.2)) x y z|
          ≤ ∑ b : Bool × Bool × Bool, |dΦ b (x, y, z)| * |conv3D n_f (H_lc (!b.1, !b.2.1, !b.2.2)) x y z| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by rw [abs_mul])
        _ ≤ ∑ _ : Bool × Bool × Bool, C_Φ * ε_f := Finset.sum_le_sum fun b _ =>
            mul_le_mul (hCΦ b (x, y, z) hx hy hz)
              (by simpa [h0] using hn_f (!b.1, !b.2.1, !b.2.2) x hx y hy z hz)
              (abs_nonneg _) hCΦ0
        _ = 8 * C_Φ * ε_f := by simp [Fintype.card_prod]; ring
        _ ≤ A_err * ε_f := by dsimp [A_err]; linarith [hε_f_pos]
  -- Marginal approximations `M₄ i (u, v)` matching `M (u, v)` uniformly on `[0, 1]²`
  let M₄ : Fin 3 → ℝ × ℝ → ℝ := fun i q =>
    let (l₁, l₂) := coordPair i
    ∑ j : Fin (Fintype.card Idx_f), c j * f j i 0 * deriv (f j l₁) q.1 * deriv (f j l₂) q.2
  have hM₄_approx : ∀ i : Fin 3, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |M₄ i (u, v) - M (u, v)| ≤ A_err * ε_f := by
    intro i u hu v hv
    have hlc0 : leftCutoff 0 = 1 := leftCutoff_one (by norm_num)
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hM₄_eq0 : M₄ 0 (u, v) =
        ∑ b₁ : Bool, ∑ b₂ : Bool,
          dΦ (false, b₁, b₂) (0, u, v) * conv3D n_f (H_lc (false, !b₁, !b₂)) 0 u v := by
      show ∑ j, c j * f j 0 0 * deriv (f j 1) u * deriv (f j 2) v = _
      refine (hsep Unit Bool Bool (fun j => c j * f j 0 0 * deriv (f j 1) u * deriv (f j 2) v)
        (fun m _ => dφ false m 0) (fun m b => dφ b m u) (fun m b => dφ b m v)
        (fun k _ => dp false k 0) (fun k b => dp (!b) k u) (fun k b => dp (!b) k v) fun p => ?_).trans ?_
      · rw [hderiv_f _ 1 u hu.1, hderiv_f _ 2 v hv.1]
        simp only [c, f, K, Equiv.apply_symm_apply, Fintype.sum_bool, Fintype.sum_unique,
          Bool.not_true, Bool.not_false, hlc0, dφ, dp]
        ring
      · rw [Fintype.sum_unique]
        refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₃ _ => ?_
        exact congrArg (dΦ (false, b₂, b₃) (0, u, v) * ·) (hconv_poly (false, !b₂, !b₃) 0 u v)
    have hM₄_eq1 : M₄ 1 (u, v) =
        ∑ b₀ : Bool, ∑ b₂ : Bool,
          dΦ (b₀, false, b₂) (u, 0, v) * conv3D n_f (H_lc (!b₀, false, !b₂)) u 0 v := by
      show ∑ j, c j * f j 1 0 * deriv (f j 0) u * deriv (f j 2) v = _
      refine (hsep Bool Unit Bool (fun j => c j * f j 1 0 * deriv (f j 0) u * deriv (f j 2) v)
        (fun m b => dφ b m u) (fun m _ => dφ false m 0) (fun m b => dφ b m v)
        (fun k b => dp (!b) k u) (fun k _ => dp false k 0) (fun k b => dp (!b) k v) fun p => ?_).trans ?_
      · rw [hderiv_f _ 0 u hu.1, hderiv_f _ 2 v hv.1]
        simp only [c, f, K, Equiv.apply_symm_apply, Fintype.sum_bool, Fintype.sum_unique,
          Bool.not_true, Bool.not_false, hlc0, dφ, dp]
        ring
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Fintype.sum_unique]
        refine Finset.sum_congr rfl fun b₃ _ => ?_
        exact congrArg (dΦ (b₁, false, b₃) (u, 0, v) * ·) (hconv_poly (!b₁, false, !b₃) u 0 v)
    have hM₄_eq2 : M₄ 2 (u, v) =
        ∑ b₀ : Bool, ∑ b₁ : Bool,
          dΦ (b₀, b₁, false) (u, v, 0) * conv3D n_f (H_lc (!b₀, !b₁, false)) u v 0 := by
      show ∑ j, c j * f j 2 0 * deriv (f j 0) u * deriv (f j 1) v = _
      refine (hsep Bool Bool Unit (fun j => c j * f j 2 0 * deriv (f j 0) u * deriv (f j 1) v)
        (fun m b => dφ b m u) (fun m b => dφ b m v) (fun m _ => dφ false m 0)
        (fun k b => dp (!b) k u) (fun k b => dp (!b) k v) (fun k _ => dp false k 0) fun p => ?_).trans ?_
      · rw [hderiv_f _ 0 u hu.1, hderiv_f _ 1 v hv.1]
        simp only [c, f, K, Equiv.apply_symm_apply, Fintype.sum_bool, Fintype.sum_unique,
          Bool.not_true, Bool.not_false, hlc0, dφ, dp]
        ring
      · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Fintype.sum_unique]
        exact congrArg (dΦ (b₁, b₂, false) (u, v, 0) * ·) (hconv_poly (!b₁, !b₂, false) u v 0)
    -- `t` indexes the derivative of the cutoff, `s` the derivative of the convolution
    have h4_bound : ∀ (p : ℝ × ℝ × ℝ) (t s : Bool → Bool → Bool × Bool × Bool),
        p.1 ∈ Set.Icc 0 1 → p.2.1 ∈ Set.Icc 0 1 → p.2.2 ∈ Set.Icc 0 1 →
        (∀ b₁ b₂, t b₁ b₂ = (false, false, false) ↔ b₁ = false ∧ b₂ = false) →
        h_base (s false false) p = M (u, v) →
        |(∑ b₁ : Bool, ∑ b₂ : Bool, dΦ (t b₁ b₂) p * conv3D n_f (H_lc (s b₁ b₂)) p.1 p.2.1 p.2.2) -
          M (u, v)| ≤ A_err * ε_f := by
      intro p t s hp1 hp2 hp3 htiff hM_eq
      have hn := fun b => hn_f b p.1 hp1 p.2.1 hp2 p.2.2 hp3
      by_cases hG : Good p
      · have hsum : (∑ b₁ : Bool, ∑ b₂ : Bool,
            dΦ (t b₁ b₂) p * conv3D n_f (H_lc (s b₁ b₂)) p.1 p.2.1 p.2.2) =
            conv3D n_f (H_lc (s false false)) p.1 p.2.1 p.2.2 := by
          simp only [hdΦ_eq_one _ p hp1 hp2 hp3 hG, htiff]
          simp
        rw [hsum, ← hM_eq]
        exact (hn _).trans (by nlinarith [hCΦ0, hε_f_pos])
      · have h0 : ∀ b, h_base b p = 0 := fun b =>
          hh_base_zero_not_good b p hp1.1 hp2.1 hp3.1 hG
        rw [← hM_eq, h0, sub_zero]
        have hterm : ∀ b₁ b₂,
            |dΦ (t b₁ b₂) p * conv3D n_f (H_lc (s b₁ b₂)) p.1 p.2.1 p.2.2| ≤ C_Φ * ε_f := by
          intro b₁ b₂
          rw [abs_mul]
          refine mul_le_mul (hCΦ _ p hp1 hp2 hp3) ?_ (abs_nonneg _) hCΦ0
          have := hn (s b₁ b₂)
          rwa [show (p.1, p.2.1, p.2.2) = p from rfl, h0, sub_zero] at this
        calc |∑ b₁ : Bool, ∑ b₂ : Bool,
              dΦ (t b₁ b₂) p * conv3D n_f (H_lc (s b₁ b₂)) p.1 p.2.1 p.2.2|
            ≤ ∑ b₁ : Bool, ∑ b₂ : Bool,
              |dΦ (t b₁ b₂) p * conv3D n_f (H_lc (s b₁ b₂)) p.1 p.2.1 p.2.2| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun b₁ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _ : Bool, ∑ _ : Bool, C_Φ * ε_f :=
              Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ => hterm b₁ b₂
          _ = 4 * C_Φ * ε_f := by simp; ring
          _ ≤ A_err * ε_f := by dsimp [A_err]; nlinarith [hCΦ0, hε_f_pos]
    fin_cases i
    · show |M₄ 0 (u, v) - M (u, v)| ≤ A_err * ε_f
      rw [hM₄_eq0]
      exact h4_bound (0, u, v) (fun b₁ b₂ => (false, b₁, b₂)) (fun b₁ b₂ => (false, !b₁, !b₂))
        h0_mem hu hv (fun b₁ b₂ => by simp) (hh_base_M0 u v)
    · show |M₄ 1 (u, v) - M (u, v)| ≤ A_err * ε_f
      rw [hM₄_eq1]
      exact h4_bound (u, 0, v) (fun b₀ b₂ => (b₀, false, b₂)) (fun b₀ b₂ => (!b₀, false, !b₂))
        hu h0_mem hv (fun b₀ b₂ => by simp) (hh_base_M1 u v)
    · show |M₄ 2 (u, v) - M (u, v)| ≤ A_err * ε_f
      rw [hM₄_eq2]
      exact h4_bound (u, v, 0) (fun b₀ b₁ => (b₀, b₁, false)) (fun b₀ b₁ => (!b₀, !b₁, false))
        hu hv h0_mem (fun b₀ b₁ => by simp) (hh_base_M2 u v)
  -- Step 5: Integral identities for `alphaVal` and `betaVal` and final strict inequalities
  have hfc : ∀ j i, Continuous (deriv (f j i)) := fun j i =>
    (hf_smooth j i).continuous_deriv (by simp)
  have hgc : ∀ a l, Continuous (deriv (g a l)) := fun a l =>
    (hg_smooth a l).continuous_deriv (by simp)
  have halpha_eq : alphaVal c f =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (F₄ (x, y, z)) ^ 2 :=
    (integral_sq_tensor₃ c (f := fun j i => deriv (f j i)) hfc).symm
  have hbeta_eq : ∀ i : Fin 3, betaVal c f d g i =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (2 * M₄ i (u, v) * M₁ (u, v) - (M₁ (u, v)) ^ 2) :=
    fun i => betaVal_eq_integral c f d g i hfc hgc
  -- Continuity helpers for `F₄`, `M₄ i`, `M₁`
  have hF₄_c : Continuous F₄ :=
    continuous_finsetSum _ fun j _ =>
      (((continuous_const.mul (((hf_smooth j 0).continuous_deriv (by simp)).comp continuous_fst)).mul
        (((hf_smooth j 1).continuous_deriv (by simp)).comp (continuous_fst.comp continuous_snd))).mul
        (((hf_smooth j 2).continuous_deriv (by simp)).comp (continuous_snd.comp continuous_snd)))
  have hM₄_c : ∀ i, Continuous (M₄ i) := fun i => by
    dsimp [M₄]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (((hf_smooth j (coordPair i).1).continuous_deriv (by simp)).comp continuous_fst)).mul
        (((hf_smooth j (coordPair i).2).continuous_deriv (by simp)).comp continuous_snd)
  have hM₁_c : Continuous M₁ :=
    continuous_finsetSum _ fun a _ =>
      (continuous_const.mul (((hg_smooth a 0).continuous_deriv (by simp)).comp continuous_fst)).mul
        (((hg_smooth a 1).continuous_deriv (by simp)).comp continuous_snd)
  -- Error bounds `|alphaVal - I₃| ≤ gap / 8` and `|∑ i, betaVal i - J₀| ≤ gap / 8`
  have hAεf_le_one : A_err * ε_f ≤ 1 := by
    have := (le_div_iff₀ hA_err_pos).mp
      (((min_le_left _ _).trans (min_le_left _ _) : ε_f ≤ 1 / A_err)); linarith
  have hAεf_gap : A_err * ε_f * (2 * CF₃ + 2 * CM + 4) ≤ gap / 24 := by
    have := (le_div_iff₀ (by positivity : 0 < 24 * A_err * (2 * CF₃ + 2 * CM + 4))).mp
      (((min_le_left _ _).trans (min_le_right _ _) :
        ε_f ≤ gap / (24 * A_err * (2 * CF₃ + 2 * CM + 4))))
    nlinarith
  have halpha_close : |alphaVal c f - I₃| ≤ A_err * ε_f * (2 * CF₃ + 1) := by
    rw [halpha_eq, hI₃_iter]
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
        |(F₄ (x, y, z)) ^ 2 - (F₃ (x, y, z)) ^ 2| ≤ A_err * ε_f * (2 * CF₃ + 1) := by
      intro x hx y hy z hz
      have hd := hF₄_approx x hx y hy z hz
      have hF := hF₃_bdd (x, y, z)
      have hsum : |F₄ (x, y, z) - F₃ (x, y, z)| ≤ 2 * CF₃ + 1 := by
        have := abs_add_le (F₄ (x, y, z) - (-F₃ (x, y, z))) (-2 * F₃ (x, y, z))
        rw [show F₄ (x, y, z) - -F₃ (x, y, z) + -2 * F₃ (x, y, z) = F₄ (x, y, z) - F₃ (x, y, z) by ring,
          abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)] at this
        linarith
      calc |(F₄ (x, y, z)) ^ 2 - (F₃ (x, y, z)) ^ 2|
          = |F₄ (x, y, z) + F₃ (x, y, z)| * |F₄ (x, y, z) - F₃ (x, y, z)| := by
            rw [← abs_mul]; congr 1; ring
        _ = |F₄ (x, y, z) - (-F₃ (x, y, z))| * |F₄ (x, y, z) - F₃ (x, y, z)| := by ring_nf
        _ ≤ (A_err * ε_f) * (2 * CF₃ + 1) := mul_le_mul hd hsum (abs_nonneg _) (by positivity)
    show |(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (F₄ (x, y, z)) ^ 2) -
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (F₃ (x, y, z)) ^ 2)| ≤
        A_err * ε_f * (2 * CF₃ + 1)
    have hcont : ∀ H : ℝ × ℝ × ℝ → ℝ, Continuous H →
        (∀ x, Continuous (fun y => ∫ z in (0 : ℝ)..1, (H (x, y, z)) ^ 2)) ∧
          Continuous (fun x => ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (H (x, y, z)) ^ 2) := by
      intro H hH
      refine ⟨fun x => continuous_intervalIntegral_param (f := fun y z => (H (x, y, z)) ^ 2)
        (by fun_prop), ?_⟩
      have h2 : Continuous (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..1, (H (p.1, p.2, z)) ^ 2) :=
        continuous_intervalIntegral_param (f := fun p : ℝ × ℝ => fun z => (H (p.1, p.2, z)) ^ 2)
          (by fun_prop)
      exact continuous_intervalIntegral_param
        (f := fun x y => ∫ z in (0 : ℝ)..1, (H (x, y, z)) ^ 2) h2
    obtain ⟨hc4_y, hc4_x⟩ := hcont F₄ hF₄_c
    obtain ⟨hc3_y, hc3_x⟩ := hcont F₃ hF₃_c
    rw [← intervalIntegral.integral_sub (hc4_x.intervalIntegrable _ _) (hc3_x.intervalIntegrable _ _)]
    calc _ ≤ ∫ x in (0 : ℝ)..1, |(∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (F₄ (x, y, z)) ^ 2) -
            (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (F₃ (x, y, z)) ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (A_err * ε_f * (2 * CF₃ + 1)) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hc4_x.sub hc3_x).abs.intervalIntegrable _ _) intervalIntegrable_const fun x hx => ?_
          rw [← intervalIntegral.integral_sub ((hc4_y x).intervalIntegrable _ _) ((hc3_y x).intervalIntegrable _ _)]
          calc _ ≤ ∫ y in (0 : ℝ)..1, |(∫ z in (0 : ℝ)..1, (F₄ (x, y, z)) ^ 2) -
                  (∫ z in (0 : ℝ)..1, (F₃ (x, y, z)) ^ 2)| :=
                intervalIntegral.abs_integral_le_integral_abs zero_le_one
            _ ≤ ∫ _ in (0 : ℝ)..1, (A_err * ε_f * (2 * CF₃ + 1)) := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  (((hc4_y x).sub (hc3_y x)).abs.intervalIntegrable _ _) intervalIntegrable_const fun y hy => ?_
                have hi4 : IntervalIntegrable (fun z => (F₄ (x, y, z)) ^ 2) volume 0 1 :=
                  Continuous.intervalIntegrable (by fun_prop) _ _
                have hi3 : IntervalIntegrable (fun z => (F₃ (x, y, z)) ^ 2) volume 0 1 :=
                  Continuous.intervalIntegrable (by fun_prop) _ _
                rw [← intervalIntegral.integral_sub hi4 hi3]
                calc _ ≤ ∫ z in (0 : ℝ)..1, |(F₄ (x, y, z)) ^ 2 - (F₃ (x, y, z)) ^ 2| :=
                      intervalIntegral.abs_integral_le_integral_abs zero_le_one
                  _ ≤ ∫ _ in (0 : ℝ)..1, (A_err * ε_f * (2 * CF₃ + 1)) :=
                      intervalIntegral.integral_mono_on zero_le_one
                        ((((hF₄_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)) |>.pow 2).sub
                          (hF₃_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)) |>.pow 2)).abs).intervalIntegrable _ _)
                        intervalIntegrable_const fun z hz => hpt x hx y hy z hz
                  _ = A_err * ε_f * (2 * CF₃ + 1) := by simp
            _ = A_err * ε_f * (2 * CF₃ + 1) := by simp
      _ = A_err * ε_f * (2 * CF₃ + 1) := by simp
  have halpha_err : |alphaVal c f - I₃| ≤ gap / 8 :=
    halpha_close.trans (by nlinarith [hAεf_gap, hCM0, hCF₃0, hε_f_pos, hA_err_pos])
  have hbeta_err : |(∑ i : Fin 3, betaVal c f d g i) - J₀| ≤ gap / 4 := by
    have hbi : ∀ i : Fin 3,
        |betaVal c f d g i - ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          (2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2)| ≤ gap / 12 := by
      intro i; rw [hbeta_eq i]
      have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
          |(2 * M₄ i (u, v) * M₁ (u, v) - (M₁ (u, v)) ^ 2) -
            (2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2)| ≤
            2 * A_err * ε_f * (CM + 1) + 4 * ε_g * (CM + 1) := by
        intro u hu v hv
        have hd4 := hM₄_approx i u hu v hv
        have hd1 := hM₁_approx u hu v hv
        have hM1b := hM₁_bdd u hu v hv
        have hMb := hM_bdd (u, v)
        have hM0b := hM₀_bdd (u, v)
        have h1 : |2 * M₄ i (u, v) * M₁ (u, v) - 2 * M (u, v) * M₁ (u, v)| ≤
            2 * A_err * ε_f * (CM + 1) := by
          rw [show 2 * M₄ i (u, v) * M₁ (u, v) - 2 * M (u, v) * M₁ (u, v) =
              2 * (M₄ i (u, v) - M (u, v)) * M₁ (u, v) by ring, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |M₄ i (u, v) - M (u, v)| * |M₁ (u, v)|
              ≤ 2 * (A_err * ε_f) * (CM + 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hd4 (by norm_num)) hM1b (abs_nonneg _) (by positivity)
            _ = 2 * A_err * ε_f * (CM + 1) := by ring
        have h2 : |2 * M (u, v) * M₁ (u, v) - 2 * M (u, v) * M₀ (u, v)| ≤
            2 * ε_g * (CM + 1) := by
          rw [show 2 * M (u, v) * M₁ (u, v) - 2 * M (u, v) * M₀ (u, v) =
              2 * M (u, v) * (M₁ (u, v) - M₀ (u, v)) by ring, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |M (u, v)| * |M₁ (u, v) - M₀ (u, v)|
              ≤ 2 * (CM + 1) * ε_g :=
                mul_le_mul (by linarith) hd1 (abs_nonneg _) (by positivity)
            _ = 2 * ε_g * (CM + 1) := by ring
        have h3 : |(M₁ (u, v)) ^ 2 - (M₀ (u, v)) ^ 2| ≤ 2 * ε_g * (CM + 1) := by
          rw [show (M₁ (u, v)) ^ 2 - (M₀ (u, v)) ^ 2 =
              (M₁ (u, v) - M₀ (u, v)) * (M₁ (u, v) + M₀ (u, v)) by ring, abs_mul]
          have hadd : |M₁ (u, v) + M₀ (u, v)| ≤ 2 * (CM + 1) :=
            (abs_add_le _ _).trans (by linarith)
          calc |M₁ (u, v) - M₀ (u, v)| * |M₁ (u, v) + M₀ (u, v)|
              ≤ ε_g * (2 * (CM + 1)) := mul_le_mul hd1 hadd (abs_nonneg _) hε_g_pos.le
            _ = 2 * ε_g * (CM + 1) := by ring
        have htri : |(2 * M₄ i (u, v) * M₁ (u, v) - (M₁ (u, v)) ^ 2) -
            (2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2)| ≤
            |2 * M₄ i (u, v) * M₁ (u, v) - 2 * M (u, v) * M₁ (u, v)| +
              |2 * M (u, v) * M₁ (u, v) - 2 * M (u, v) * M₀ (u, v)| +
              |(M₁ (u, v)) ^ 2 - (M₀ (u, v)) ^ 2| := by
          calc _ = |(2 * M₄ i (u, v) * M₁ (u, v) - 2 * M (u, v) * M₁ (u, v)) +
                    (2 * M (u, v) * M₁ (u, v) - 2 * M (u, v) * M₀ (u, v)) +
                    ((M₀ (u, v)) ^ 2 - (M₁ (u, v)) ^ 2)| := by ring_nf
            _ ≤ |(2 * M₄ i (u, v) * M₁ (u, v) - 2 * M (u, v) * M₁ (u, v)) +
                  (2 * M (u, v) * M₁ (u, v) - 2 * M (u, v) * M₀ (u, v))| +
                  |(M₀ (u, v)) ^ 2 - (M₁ (u, v)) ^ 2| := abs_add_le _ _
            _ ≤ _ := by
                linarith [abs_add_le (2 * M₄ i (u, v) * M₁ (u, v) - 2 * M (u, v) * M₁ (u, v))
                  (2 * M (u, v) * M₁ (u, v) - 2 * M (u, v) * M₀ (u, v)),
                  abs_sub_comm ((M₀ (u, v)) ^ 2) ((M₁ (u, v)) ^ 2)]
        linarith
      have hA_c : Continuous (fun q : ℝ × ℝ => 2 * M₄ i q * M₁ q - (M₁ q) ^ 2) :=
        ((continuous_const.mul (hM₄_c i)).mul hM₁_c).sub (hM₁_c.pow 2)
      have hB_c : Continuous (fun q : ℝ × ℝ => 2 * M q * M₀ q - (M₀ q) ^ 2) :=
        ((continuous_const.mul hM_c).mul hM₀_c).sub (hM₀_c.pow 2)
      have hAo : Continuous (fun u => ∫ v in (0 : ℝ)..1,
          (2 * M₄ i (u, v) * M₁ (u, v) - (M₁ (u, v)) ^ 2)) :=
        continuous_intervalIntegral_param
          (f := fun u v => 2 * M₄ i (u, v) * M₁ (u, v) - (M₁ (u, v)) ^ 2) hA_c
      have hBo : Continuous (fun u => ∫ v in (0 : ℝ)..1,
          (2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2)) :=
        continuous_intervalIntegral_param
          (f := fun u v => 2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2) hB_c
      have hbound : |(∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (2 * M₄ i (u, v) * M₁ (u, v) - (M₁ (u, v)) ^ 2)) -
          (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2))| ≤
          2 * A_err * ε_f * (CM + 1) + 4 * ε_g * (CM + 1) := by
        rw [← intervalIntegral.integral_sub (hAo.intervalIntegrable _ _) (hBo.intervalIntegrable _ _)]
        calc _ ≤ ∫ u in (0 : ℝ)..1, |(∫ v in (0 : ℝ)..1, (2 * M₄ i (u, v) * M₁ (u, v) - (M₁ (u, v)) ^ 2)) -
                (∫ v in (0 : ℝ)..1, (2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2))| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, (2 * A_err * ε_f * (CM + 1) + 4 * ε_g * (CM + 1)) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((hAo.sub hBo).abs.intervalIntegrable _ _) intervalIntegrable_const fun u hu => ?_
              have hiA : IntervalIntegrable
                  (fun v => 2 * M₄ i (u, v) * M₁ (u, v) - (M₁ (u, v)) ^ 2) volume 0 1 :=
                (hA_c.comp (continuous_const.prodMk continuous_id :
                  Continuous (fun v : ℝ => (u, v)))).intervalIntegrable _ _
              have hiB : IntervalIntegrable
                  (fun v => 2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2) volume 0 1 :=
                (hB_c.comp (continuous_const.prodMk continuous_id :
                  Continuous (fun v : ℝ => (u, v)))).intervalIntegrable _ _
              rw [← intervalIntegral.integral_sub hiA hiB]
              calc _ ≤ ∫ v in (0 : ℝ)..1, |(2 * M₄ i (u, v) * M₁ (u, v) - (M₁ (u, v)) ^ 2) -
                      (2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2)| :=
                    intervalIntegral.abs_integral_le_integral_abs zero_le_one
                _ ≤ ∫ _ in (0 : ℝ)..1, (2 * A_err * ε_f * (CM + 1) + 4 * ε_g * (CM + 1)) :=
                    intervalIntegral.integral_mono_on zero_le_one
                      (((hA_c.comp (continuous_const.prodMk continuous_id)).sub
                        (hB_c.comp (continuous_const.prodMk continuous_id))).abs.intervalIntegrable _ _)
                      intervalIntegrable_const fun v hv => hpt u hu v hv
                _ = 2 * A_err * ε_f * (CM + 1) + 4 * ε_g * (CM + 1) := by simp
          _ = 2 * A_err * ε_f * (CM + 1) + 4 * ε_g * (CM + 1) := by simp
      have hεg_gap : 4 * ε_g * (CM + 1) ≤ gap / 36 := by
        have := (le_div_iff₀ (by positivity : 0 < 144 * (CM + 1))).mp
          (min_le_right _ _ : ε_g ≤ gap / (144 * (CM + 1)))
        linarith
      have hεf_gap : 2 * A_err * ε_f * (CM + 1) ≤ gap / 24 := by
        nlinarith [hAεf_gap, hCF₃0, hCM0, hε_f_pos, hA_err_pos]
      linarith
    have hsum_eq : (∑ i : Fin 3, betaVal c f d g i) - J₀ =
        ∑ i : Fin 3, (betaVal c f d g i - ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          (2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [J₀]; try ring
    rw [hsum_eq]
    calc |∑ i : Fin 3, _| ≤ ∑ i : Fin 3, |betaVal c f d g i -
            ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (2 * M (u, v) * M₀ (u, v) - (M₀ (u, v)) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 3, (gap / 12) := Finset.sum_le_sum fun i _ => hbi i
      _ = gap / 4 := by simp; ring
  have halpha_pos : 0 < alphaVal c f := by
    have h1 : A_err * ε_f * (2 * CF₃ + 1) ≤ I₃ / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * A_err * (2 * CF₃ + 1))).mp
        (min_le_right _ _ : ε_f ≤ I₃ / (2 * A_err * (2 * CF₃ + 1)))
      linarith
    linarith [(abs_le.mp halpha_close).1]
  have hratio_lt : alphaVal c f < ∑ i : Fin 3, betaVal c f d g i := by
    linarith [abs_le.mp halpha_err, abs_le.mp hbeta_err, hJ₀_gt]
  exact ⟨{
    J := Fintype.card Idx_f
    c := c
    f := f
    S := S
    K := Fintype.card Idx_g
    d := d
    g := g
    Sg := Sg
    f_smooth := hf_smooth
    f_compact := hf_compact
    S_nonneg := hS_nn
    f_support_le := hf_supp_le
    eq93 := heq93
    eq94 := heq94
    g_smooth := hg_smooth
    g_compact := hg_compact
    Sg_nonneg := hSg_nn
    g_support_le := hg_supp_le
    g_support_sum := hSg_sum
    alpha_pos := halpha_pos
    ratio_lt := hratio_lt
  }⟩

end GEHPrimeGaps.Reduction
