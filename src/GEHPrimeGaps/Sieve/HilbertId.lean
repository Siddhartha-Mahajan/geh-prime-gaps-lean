/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.HilbertSimplex
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hilbert-space variance identity (Polymath8b §4.5, eqs. (66)–(72))

Formalizes the Hilbert-space variance identity from Polymath8b §4.5 Step 5:
- The functionals `hilbI`, `hilbJ`, `hilbK`, `hilbL`, and the polarized form `hilbKBilin`.
- Elementary variance identity:
  `hilbI a F = (1 / a) * hilbJ a F + (1 / a) * ∫ t in 0..a, hilbI (a - t) (diffOp t F)`.
- Exact telescoping identity (eq. (70)):
  `hilbI a F = (∑ r ∈ Finset.Icc 1 k, hilbK a r F) + hilbL a k F`.
- Non-negativity, `hilbK / hilbL ≤ hilbI`, and convergence `hilbL a k F → 0` as `k → ∞`
  for all `ContDiff ℝ 1 F` (via Polymath8b's recursive upper bound for `C^2` functions and
  Weierstrass polynomial approximation of `deriv F`).
- Series identity (eq. (69)): `HasSum (fun r => hilbK a (r + 1) F) (hilbI a F)`.
- Exact ordered-simplex integral representation (eq. (67)) via `HilbertSimplex.lean`,
  and the polarized bilinear identity (eq. (66)).
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal

namespace GEHPrimeGaps.Sieve

/-! ### 1. Definitions of `I_a`, `J_a`, `K_{a, r}`, `L_{a, k}` and `K^{bilin}_{a, r}` -/

section Defs

/-- `I_a(F) = ∫_0^a F'(t)^2 dt`. -/
noncomputable def hilbI (a : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..a, (deriv F t) ^ 2

/-- `J_a(F) = (F(a) - F(0))^2 = (Δ_a F(0))^2`. -/
noncomputable def hilbJ (a : ℝ) (F : ℝ → ℝ) : ℝ :=
  (F a - F 0) ^ 2

/-- Recursive functional `K_{a, r}(F)` (Polymath8b eq. (69)):
`K_{a, 0}(F) = 0`, `K_{a, 1}(F) = a⁻¹ J_a(F)`, and for `r ≥ 1`,
`K_{a, r + 1}(F) = a⁻¹ ∫_0^a K_{a - t, r}(Δ_t F) dt`. -/
noncomputable def hilbK (a : ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, _ => 0
  | 1, F => (1 / a) * hilbJ a F
  | r + 2, F => (1 / a) * ∫ t in (0 : ℝ)..a, hilbK (a - t) (r + 1) (diffOp t F)

/-- Recursive remainder functional `L_{a, k}(F)` (Polymath8b eq. (70)):
`L_{a, 0}(F) = I_a(F)` and `L_{a, k + 1}(F) = a⁻¹ ∫_0^a L_{a - t, k}(Δ_t F) dt`. -/
noncomputable def hilbL (a : ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, F => hilbI a F
  | k + 1, F => (1 / a) * ∫ t in (0 : ℝ)..a, hilbL (a - t) k (diffOp t F)

/-- Polarized bilinear version of `K_{a, r}`. -/
noncomputable def hilbKBilin (a : ℝ) (r : ℕ) (F G : ℝ → ℝ) : ℝ :=
  (hilbK a r (F + G) - hilbK a r (F - G)) / 4

@[simp] lemma hilbK_zero (a : ℝ) (F : ℝ → ℝ) : hilbK a 0 F = 0 := rfl
@[simp] lemma hilbK_one (a : ℝ) (F : ℝ → ℝ) : hilbK a 1 F = (1 / a) * hilbJ a F := rfl
@[simp] lemma hilbK_succ_succ (a : ℝ) (r : ℕ) (F : ℝ → ℝ) :
    hilbK a (r + 2) F = (1 / a) * ∫ t in (0 : ℝ)..a, hilbK (a - t) (r + 1) (diffOp t F) := rfl
@[simp] lemma hilbL_zero (a : ℝ) (F : ℝ → ℝ) : hilbL a 0 F = hilbI a F := rfl
@[simp] lemma hilbL_succ (a : ℝ) (k : ℕ) (F : ℝ → ℝ) :
    hilbL a (k + 1) F = (1 / a) * ∫ t in (0 : ℝ)..a, hilbL (a - t) k (diffOp t F) := rfl
@[simp] lemma hilbI_zero_left (F : ℝ → ℝ) : hilbI 0 F = 0 := by simp [hilbI]
@[simp] lemma hilbJ_zero_left (F : ℝ → ℝ) : hilbJ 0 F = 0 := by simp [hilbJ]
@[simp] lemma hilbK_zero_left (r : ℕ) (F : ℝ → ℝ) : hilbK 0 r F = 0 := by
  cases r with | zero => rfl | succ r => cases r <;> simp [hilbK]
@[simp] lemma hilbL_zero_left (k : ℕ) (F : ℝ → ℝ) : hilbL 0 k F = 0 := by
  cases k <;> simp [hilbL]

lemma hilbI_nonneg {a : ℝ} (ha : 0 ≤ a) (F : ℝ → ℝ) : 0 ≤ hilbI a F :=
  intervalIntegral.integral_nonneg ha fun _ _ => sq_nonneg _

lemma hilbJ_nonneg (a : ℝ) (F : ℝ → ℝ) : 0 ≤ hilbJ a F := sq_nonneg _

lemma hilbK_nonneg {a : ℝ} (ha : 0 ≤ a) (r : ℕ) (F : ℝ → ℝ) : 0 ≤ hilbK a r F := by
  induction r generalizing a F with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => exact mul_nonneg (div_nonneg zero_le_one ha) (hilbJ_nonneg a F)
    | succ r =>
      exact mul_nonneg (div_nonneg zero_le_one ha)
        (intervalIntegral.integral_nonneg ha fun t ht => ih (sub_nonneg.mpr ht.2) (diffOp t F))

lemma hilbL_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (F : ℝ → ℝ) : 0 ≤ hilbL a k F := by
  induction k generalizing a F with
  | zero => exact hilbI_nonneg ha F
  | succ k ih =>
    exact mul_nonneg (div_nonneg zero_le_one ha)
      (intervalIntegral.integral_nonneg ha fun t ht => ih (sub_nonneg.mpr ht.2) (diffOp t F))

end Defs

/-! ### 2. Generic parametric integral, triangle swap, and shear helpers -/

section Helpers

private lemma continuousOn_param_unit_integral {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {s : Set X}
    (hs : IsCompact s) {f : X × ℝ → ℝ} (hf : ContinuousOn f (s ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x : X => ∫ u in (0 : ℝ)..1, f (x, u)) s := by
  obtain ⟨B, hB⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hf
  intro x₀ hx₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ => B) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact ((hf.comp (continuous_const.prodMk continuous_id).continuousOn
      fun u hu => ⟨hx, hu⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards with u hu
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    exact hB (x, u) ⟨hx, ⟨hu.1.le, hu.2⟩⟩
  · filter_upwards with u hu
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    exact (hf (x₀, u) ⟨hx₀, ⟨hu.1.le, hu.2⟩⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact ⟨hx, ⟨hu.1.le, hu.2⟩⟩))

private lemma integral_scale_unit (b : ℝ) (g : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..b, g s) = b * ∫ u in (0 : ℝ)..1, g (b * u) := by
  by_cases hb : b = 0
  · simp [hb]
  · have hcv := intervalIntegral.integral_comp_mul_left g hb (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcv
    rw [hcv]; field_simp [hb]

private lemma isCompact_closedTriangle (a : ℝ) :
    IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a} :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
    fun ⟨_, _⟩ ⟨h1, h2, h3⟩ => ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

private lemma integral_triangle_swap_on {a : ℝ} (ha : 0 ≤ a) {h : ℝ → ℝ → ℝ}
    (hh : ContinuousOn (Function.uncurry h) {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a}) :
    (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..(a - t), h t s) =
      ∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..(a - s), h t s := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < a}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet)
  let f := S.indicator (Function.uncurry h)
  have hf_int : Integrable f (volume.prod volume) :=
    ((hh.integrableOn_compact (isCompact_closedTriangle a)).mono_set
      fun ⟨_, _⟩ ⟨h1, h2, h3⟩ => ⟨h1.le, h2.le, h3.le⟩).integrable_indicator hS_meas
  have hL : (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..(a - t), h t s) = ∫ t, ∫ s, f (t, s) := by
    rw [intervalIntegral.integral_of_le ha, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ t in Set.Ioo (0 : ℝ) a, ∫ s in (0 : ℝ)..(a - t), h t s) =
        ∫ t in Set.Ioo (0 : ℝ) a, ∫ s, f (t, s) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => by
        rw [intervalIntegral.integral_of_le (by linarith [ht.2]),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hf_t : (fun s : ℝ => f (t, s)) = (Set.Ioo (0 : ℝ) (a - t)).indicator (h t) := by
          ext s
          by_cases hs : s ∈ Set.Ioo (0 : ℝ) (a - t)
          · exact (Set.indicator_of_mem (show (t, s) ∈ S from ⟨ht.1, hs.1, by linarith [hs.2]⟩) _).trans
              (Set.indicator_of_mem hs _).symm
          · exact (Set.indicator_of_notMem (show (t, s) ∉ S from fun ⟨_, h1, h2⟩ => hs ⟨h1, by linarith⟩) _).trans
              (Set.indicator_of_notMem hs _).symm
        rw [hf_t, integral_indicator measurableSet_Ioo]
    rw [hcongr]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      have hf0 : (fun s : ℝ => f (t, s)) = 0 := by
        ext s; simp only [f, S, Pi.zero_apply, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff]
        rintro ⟨h1, h2, h3⟩; exact absurd ⟨h1, by linarith⟩ ht
      simp [hf0]
  have hR : (∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..(a - s), h t s) = ∫ s, ∫ t, f (t, s) := by
    rw [intervalIntegral.integral_of_le ha, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ s in Set.Ioo (0 : ℝ) a, ∫ t in (0 : ℝ)..(a - s), h t s) =
        ∫ s in Set.Ioo (0 : ℝ) a, ∫ t, f (t, s) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs => by
        rw [intervalIntegral.integral_of_le (by linarith [hs.2]),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hf_s : (fun t : ℝ => f (t, s)) = (Set.Ioo (0 : ℝ) (a - s)).indicator (fun t => h t s) := by
          ext t
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) (a - s)
          · exact (Set.indicator_of_mem (show (t, s) ∈ S from ⟨ht.1, hs.1, by linarith [ht.2]⟩)
              (Function.uncurry h)).trans
              (Set.indicator_of_mem ht (fun t => h t s)).symm
          · exact (Set.indicator_of_notMem (show (t, s) ∉ S from fun ⟨h1, _, h2⟩ => ht ⟨h1, by linarith⟩)
              (Function.uncurry h)).trans
              (Set.indicator_of_notMem ht (fun t => h t s)).symm
        rw [hf_s, integral_indicator measurableSet_Ioo]
    rw [hcongr]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      have hf0 : (fun t : ℝ => f (t, s)) = 0 := by
        ext t; simp only [f, S, Pi.zero_apply, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff]
        rintro ⟨h1, h2, h3⟩; exact absurd ⟨h2, by linarith⟩ hs
      simp [hf0]
  rw [hL, hR]; exact MeasureTheory.integral_integral_swap hf_int

private lemma integral_triangle_shear_on {a : ℝ} (ha : 0 ≤ a) {h : ℝ → ℝ → ℝ}
    (hh : ContinuousOn (Function.uncurry h) {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a}) :
    (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..(a - t), h t s) =
      ∫ u in (0 : ℝ)..a, ∫ t in (0 : ℝ)..u, h t (u - t) := by
  have h1 : ∀ t : ℝ, (∫ s in (0 : ℝ)..(a - t), h t s) = ∫ u in t..a, h t (u - t) := by
    intro t
    have := intervalIntegral.integral_comp_sub_right (fun s => h t s) t (a := t) (b := a)
    simp only [sub_self] at this
    exact this.symm
  simp_rw [h1]
  let S' : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a}
  have hS'_meas : MeasurableSet S' :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_fst continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_const).measurableSet)
  let f' := S'.indicator (fun p : ℝ × ℝ => h p.1 (p.2 - p.1))
  have hK' : IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ a} :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := a)).prod (isCompact_Icc (a := (0 : ℝ)) (b := a))).of_isClosed_subset
      ((isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
      fun ⟨_, _⟩ ⟨h1, h2, h3⟩ => ⟨⟨h1, by linarith⟩, ⟨by linarith, h3⟩⟩
  have hf'_cont : ContinuousOn (fun p : ℝ × ℝ => h p.1 (p.2 - p.1))
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ a} :=
    hh.comp (continuous_fst.prodMk (continuous_snd.sub continuous_fst)).continuousOn
      fun ⟨t, u⟩ ⟨h1, h2, h3⟩ => by
        change 0 ≤ t ∧ 0 ≤ u - t ∧ t + (u - t) ≤ a
        exact ⟨h1, sub_nonneg.mpr h2, by linarith⟩
  have hf'_int : Integrable f' (volume.prod volume) :=
    ((hf'_cont.integrableOn_compact hK').mono_set
      fun ⟨_, _⟩ ⟨h1, h2, h3⟩ => ⟨h1.le, h2.le, h3.le⟩).integrable_indicator hS'_meas
  have hL : (∫ t in (0 : ℝ)..a, ∫ u in t..a, h t (u - t)) = ∫ t, ∫ u, f' (t, u) := by
    rw [intervalIntegral.integral_of_le ha, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ t in Set.Ioo (0 : ℝ) a, ∫ u in t..a, h t (u - t)) =
        ∫ t in Set.Ioo (0 : ℝ) a, ∫ u, f' (t, u) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => by
        rw [intervalIntegral.integral_of_le ht.2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hf_t : (fun u : ℝ => f' (t, u)) = (Set.Ioo t a).indicator (fun u => h t (u - t)) := by
          ext u; by_cases hu : u ∈ Set.Ioo t a
          · exact (Set.indicator_of_mem (show (t, u) ∈ S' from ⟨ht.1, hu.1, hu.2⟩) (fun p => h p.1 (p.2 - p.1))).trans
              (Set.indicator_of_mem hu (fun u => h t (u - t))).symm
          · exact (Set.indicator_of_notMem (show (t, u) ∉ S' from fun ⟨_, h1, h2⟩ => hu ⟨h1, h2⟩) (fun p => h p.1 (p.2 - p.1))).trans
              (Set.indicator_of_notMem hu (fun u => h t (u - t))).symm
        rw [hf_t, integral_indicator measurableSet_Ioo]
    rw [hcongr]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      have hf0 : (fun u : ℝ => f' (t, u)) = 0 := by
        ext u; simp only [f', S', Pi.zero_apply, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff]
        rintro ⟨h1, h2, h3⟩; exact absurd ⟨h1, by linarith⟩ ht
      simp [hf0]
  have hR : (∫ u in (0 : ℝ)..a, ∫ t in (0 : ℝ)..u, h t (u - t)) = ∫ u, ∫ t, f' (t, u) := by
    rw [intervalIntegral.integral_of_le ha, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ u in Set.Ioo (0 : ℝ) a, ∫ t in (0 : ℝ)..u, h t (u - t)) =
        ∫ u in Set.Ioo (0 : ℝ) a, ∫ t, f' (t, u) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => by
        rw [intervalIntegral.integral_of_le hu.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hf_u : (fun t : ℝ => f' (t, u)) = (Set.Ioo (0 : ℝ) u).indicator (fun t => h t (u - t)) := by
          ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) u
          · exact (Set.indicator_of_mem (show (t, u) ∈ S' from ⟨ht.1, ht.2, hu.2⟩) (fun p => h p.1 (p.2 - p.1))).trans
              (Set.indicator_of_mem ht (fun t => h t (u - t))).symm
          · exact (Set.indicator_of_notMem (show (t, u) ∉ S' from fun ⟨h1, h2, _⟩ => ht ⟨h1, h2⟩) (fun p => h p.1 (p.2 - p.1))).trans
              (Set.indicator_of_notMem ht (fun t => h t (u - t))).symm
        rw [hf_u, integral_indicator measurableSet_Ioo]
    rw [hcongr]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      have hf0 : (fun t : ℝ => f' (t, u)) = 0 := by
        ext t; simp only [f', S', Pi.zero_apply, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff]
        rintro ⟨h1, h2, h3⟩; exact absurd ⟨by linarith, h3⟩ hu
      simp [hf0]
  rw [hL, hR]; exact MeasureTheory.integral_integral_swap hf'_int

private lemma integral_triangle_double_continuousOn {a : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a}) :
    ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..(a - t), g t s) (Set.Icc 0 a) := by
  have hdom : ContinuousOn (fun q : ℝ × ℝ => g q.1 ((a - q.1) * q.2))
      (Set.Icc 0 a ×ˢ Set.Icc 0 1) :=
    hg.comp (continuous_fst.prodMk ((continuous_const.sub continuous_fst).mul continuous_snd)).continuousOn
      fun ⟨t, u⟩ ⟨ht, hu⟩ => by
        change 0 ≤ t ∧ 0 ≤ (a - t) * u ∧ t + (a - t) * u ≤ a
        exact ⟨ht.1, mul_nonneg (sub_nonneg.mpr ht.2) hu.1,
          by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩
  exact ((continuous_const.sub continuous_id).continuousOn.mul
    (continuousOn_param_unit_integral isCompact_Icc hdom)).congr
    fun t _ => integral_scale_unit (a - t) (g t)

private lemma integral_triangle_split_symm {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s in (0 : ℝ)..a, ∫ t in (0 : ℝ)..(a - s), (g (s + t) - g s) ^ 2) =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..a, ∫ v in (0 : ℝ)..a, (g v - g s) ^ 2 := by
  have hshift : ∀ s : ℝ, (∫ t in (0 : ℝ)..(a - s), (g (s + t) - g s) ^ 2) =
      ∫ v in s..a, (g v - g s) ^ 2 := by
    intro s
    simpa using intervalIntegral.integral_comp_add_left (fun v => (g v - g s) ^ 2) s (a := 0) (b := a - s)
  simp_rw [hshift]
  have hsplit : ∀ s : ℝ, (∫ v in (0 : ℝ)..a, (g v - g s) ^ 2) =
      (∫ v in (0 : ℝ)..s, (g v - g s) ^ 2) + ∫ v in s..a, (g v - g s) ^ 2 := fun s =>
    (intervalIntegral.integral_add_adjacent_intervals
      (((hg.sub continuous_const).pow 2).intervalIntegrable 0 s)
      (((hg.sub continuous_const).pow 2).intervalIntegrable s a)).symm
  have hI1_cont : Continuous (fun s : ℝ => ∫ v in (0 : ℝ)..s, (g v - g s) ^ 2) := by
    have hcomp : ∀ s : ℝ, (∫ v in (0 : ℝ)..s, (g v - g s) ^ 2) =
        s * ∫ u in (0 : ℝ)..1, (g (s * u) - g s) ^ 2 := fun s => integral_scale_unit s _
    simp_rw [hcomp]
    exact continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((hg.comp (continuous_fst.mul continuous_snd)).sub (hg.comp continuous_fst)).pow 2)
      continuous_const)
  have hI2_cont : Continuous (fun s : ℝ => ∫ v in s..a, (g v - g s) ^ 2) := by
    have hcomp : ∀ s : ℝ, (∫ v in s..a, (g v - g s) ^ 2) =
        (a - s) * ∫ u in (0 : ℝ)..1, (g (s + (a - s) * u) - g s) ^ 2 := by
      intro s
      have h1 := intervalIntegral.integral_comp_add_left (fun v => (g v - g s) ^ 2) s (a := 0) (b := a - s)
      simp only [add_zero, add_sub_cancel] at h1
      rw [← h1, integral_scale_unit (a - s)]
    simp_rw [hcomp]
    exact (continuous_const.sub continuous_id).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (((hg.comp (continuous_fst.add ((continuous_const.sub continuous_fst).mul continuous_snd))).sub
          (hg.comp continuous_fst)).pow 2) continuous_const)
  have hsym : (∫ s in (0 : ℝ)..a, ∫ v in (0 : ℝ)..s, (g v - g s) ^ 2) =
      ∫ v in (0 : ℝ)..a, ∫ s in v..a, (g s - g v) ^ 2 := by
    have hrev := integral_triangle_shear_on ha (h := fun v t => (g v - g (v + t)) ^ 2)
      ((by
        exact (((hg.comp continuous_fst).sub
          (hg.comp (continuous_fst.add continuous_snd))).pow 2) :
          Continuous (Function.uncurry fun v t : ℝ => (g v - g (v + t)) ^ 2)).continuousOn)
    have hR : (∫ v in (0 : ℝ)..a, ∫ t in (0 : ℝ)..(a - v), (g v - g (v + t)) ^ 2) =
        ∫ v in (0 : ℝ)..a, ∫ s in v..a, (g s - g v) ^ 2 := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      have := intervalIntegral.integral_comp_add_left (fun s => (g s - g v) ^ 2) v (a := 0) (b := a - v)
      simp only [add_zero, add_sub_cancel] at this
      rw [← this]; exact intervalIntegral.integral_congr fun t _ => by ring
    have hshear : (∫ u in (0 : ℝ)..a, ∫ v in (0 : ℝ)..u, (g v - g (v + (u - v))) ^ 2) =
        ∫ u in (0 : ℝ)..a, ∫ v in (0 : ℝ)..u, (g v - g u) ^ 2 :=
      intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => by ring_nf
    linarith [hrev, hR, hshear]
  have hsum_int : (∫ s in (0 : ℝ)..a, ∫ v in (0 : ℝ)..a, (g v - g s) ^ 2) =
      (∫ s in (0 : ℝ)..a, ∫ v in (0 : ℝ)..s, (g v - g s) ^ 2) +
        ∫ s in (0 : ℝ)..a, ∫ v in s..a, (g v - g s) ^ 2 := by
    simp_rw [hsplit]
    exact intervalIntegral.integral_add (hI1_cont.intervalIntegrable 0 a) (hI2_cont.intervalIntegrable 0 a)
  linarith [hsum_int, hsym]

/-- Change of variables `t = a * u` for `hilbK`. -/
lemma hilbK_succ_succ_eq_unit (a : ℝ) (r : ℕ) (F : ℝ → ℝ) :
    hilbK a (r + 2) F = ∫ u in (0 : ℝ)..1, hilbK (a * (1 - u)) (r + 1) (diffOp (a * u) F) := by
  by_cases h0 : a = 0
  · simp [h0]
  · simp only [hilbK_succ_succ]
    rw [integral_scale_unit a (fun t => hilbK (a - t) (r + 1) (diffOp t F)),
      show (1 / a) * (a * ∫ u in (0 : ℝ)..1, hilbK (a - a * u) (r + 1) (diffOp (a * u) F)) =
        ∫ u in (0 : ℝ)..1, hilbK (a - a * u) (r + 1) (diffOp (a * u) F) by field_simp [h0]]
    exact intervalIntegral.integral_congr fun u _ => by congr 1; ring

/-- Change of variables `t = a * u` for `hilbL`. -/
lemma hilbL_succ_eq_unit (a : ℝ) (k : ℕ) (F : ℝ → ℝ) :
    hilbL a (k + 1) F = ∫ u in (0 : ℝ)..1, hilbL (a * (1 - u)) k (diffOp (a * u) F) := by
  by_cases h0 : a = 0
  · simp [h0]
  · simp only [hilbL_succ]
    rw [integral_scale_unit a (fun t => hilbL (a - t) k (diffOp t F)),
      show (1 / a) * (a * ∫ u in (0 : ℝ)..1, hilbL (a - a * u) k (diffOp (a * u) F)) =
        ∫ u in (0 : ℝ)..1, hilbL (a - a * u) k (diffOp (a * u) F) by field_simp [h0]]
    exact intervalIntegral.integral_congr fun u _ => by congr 1; ring

end Helpers

/-! ### 3. Elementary variance identity and parametric continuity -/

section VarianceAndContinuity

/-- **Elementary Hilbert-space variance identity**: for `a > 0` and `ContDiff ℝ 1 F`,
`I_a(F) = a⁻¹ J_a(F) + a⁻¹ ∫_0^a I_{a - t}(Δ_t F) dt`. -/
theorem hilbI_eq_hilbJ_add_int {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    hilbI a F = (1 / a) * hilbJ a F + (1 / a) * ∫ t in (0 : ℝ)..a, hilbI (a - t) (diffOp t F) := by
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hg : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hI_rw : ∀ t : ℝ, hilbI (a - t) (diffOp t F) =
      ∫ s in (0 : ℝ)..(a - t), (deriv F (s + t) - deriv F s) ^ 2 := fun t =>
    intervalIntegral.integral_congr fun s _ => by rw [diffOp_of_deriv hdiff t s]; rfl
  simp_rw [hI_rw]
  rw [integral_triangle_swap_on ha.le (h := fun t s => (deriv F (s + t) - deriv F s) ^ 2)
    ((by
      exact (((hg.comp (continuous_snd.add continuous_fst)).sub
        (hg.comp continuous_snd)).pow 2) :
        Continuous (Function.uncurry fun t s : ℝ => (deriv F (s + t) - deriv F s) ^ 2)).continuousOn)]
  rw [integral_triangle_split_symm ha.le hg]
  have hsq_int : IntervalIntegrable (fun v => (deriv F v) ^ 2) volume 0 a :=
    (hg.pow 2).intervalIntegrable 0 a
  have h1_int : IntervalIntegrable (deriv F) volume 0 a := hg.intervalIntegrable 0 a
  have hinner : ∀ s : ℝ, (∫ v in (0 : ℝ)..a, (deriv F v - deriv F s) ^ 2) =
      hilbI a F - 2 * deriv F s * (∫ v in (0 : ℝ)..a, deriv F v) + a * (deriv F s) ^ 2 := by
    intro s
    rw [show (fun v => (deriv F v - deriv F s) ^ 2) =
        fun v => ((deriv F v) ^ 2 - (2 * deriv F s) * deriv F v) + (deriv F s) ^ 2 by ext v; ring,
      intervalIntegral.integral_add (hsq_int.sub (h1_int.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hsq_int (h1_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rfl
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
        (intervalIntegrable_const.sub ((h1_int.const_mul _).mul_const _)) (hsq_int.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const ((h1_int.const_mul _).mul_const _),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hdiff x).hasDerivAt) h1_int]
  change hilbI a F = (1 / a) * (F a - F 0) ^ 2 +
    (1 / a) * ((1 / 2) * (a * hilbI a F - 2 * (F a - F 0) * (F a - F 0) + a * hilbI a F))
  field_simp [ne_of_gt ha]; ring

lemma hilbK_one_le_hilbI {a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    hilbK a 1 F ≤ hilbI a F := by
  by_cases h0 : a = 0
  · simp [h0]
  · have hnn : 0 ≤ (1 / a) * ∫ t in (0 : ℝ)..a, hilbI (a - t) (diffOp t F) :=
      mul_nonneg (div_nonneg zero_le_one ha)
        (intervalIntegral.integral_nonneg ha fun t ht => hilbI_nonneg (sub_nonneg.mpr ht.2) _)
    rw [hilbK_one]
    linarith [hilbI_eq_hilbJ_add_int (lt_of_le_of_ne ha (Ne.symm h0)) hF, hnn]

/-- Jointly `C^1` parametric family of functions `ℝ → ℝ`. -/
private structure ContDiff1Family {P : Type*} [TopologicalSpace P] (G : P → ℝ → ℝ) : Prop where
  contDiff : ∀ p, ContDiff ℝ 1 (G p)
  cont : Continuous (Function.uncurry G)
  cont_deriv : Continuous (fun q : P × ℝ => deriv (G q.1) q.2)

private lemma contDiff1Family_diffOp {P : Type*} [TopologicalSpace P] {G : P → ℝ → ℝ}
    (hG : ContDiff1Family G) :
    ContDiff1Family (fun q : P × ℝ × ℝ => diffOp (q.2.1 * q.2.2) (G q.1)) := by
  have hsh : Continuous (fun q : (P × ℝ × ℝ) × ℝ => (q.1.1, q.2 + q.1.2.1 * q.1.2.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.add (((continuous_fst.comp continuous_snd).comp continuous_fst).mul
        ((continuous_snd.comp continuous_snd).comp continuous_fst)))
  have hbase : Continuous (fun q : (P × ℝ × ℝ) × ℝ => (q.1.1, q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun q => contDiff_diffOp (hG.contDiff q.1) _, (hG.cont.comp hsh).sub (hG.cont.comp hbase), ?_⟩
  have heq : (fun q : (P × ℝ × ℝ) × ℝ => deriv (diffOp (q.1.2.1 * q.1.2.2) (G q.1.1)) q.2) =
      fun q => deriv (G q.1.1) (q.2 + q.1.2.1 * q.1.2.2) - deriv (G q.1.1) q.2 := by
    ext q; rw [diffOp_of_deriv ((hG.contDiff q.1.1).differentiable one_ne_zero)]; rfl
  rw [heq]; exact (hG.cont_deriv.comp hsh).sub (hG.cont_deriv.comp hbase)

private lemma contDiff1Family_shift {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ContDiff1Family (fun t : ℝ => fun x : ℝ => G (x + t)) :=
  ⟨fun _ => ContDiff.comp hG (contDiff_id.add contDiff_const),
    hG.continuous.comp (continuous_snd.add continuous_fst),
    by
      have heq : (fun q : ℝ × ℝ => deriv (fun x => G (x + q.1)) q.2) =
          fun q => deriv G (q.2 + q.1) := by
        ext ⟨t, x⟩
        have hc := ((hG.differentiable one_ne_zero) (x + t)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const t)
        change HasDerivAt (fun y => G (y + t)) (deriv G (x + t) * 1) x at hc
        simpa only [mul_one] using hc.deriv
      rw [heq]; exact (hG.continuous_deriv le_rfl).comp (continuous_snd.add continuous_fst)⟩

private lemma continuousOn_hilbI_family {P : Type*} [TopologicalSpace P] {G : P → ℝ → ℝ}
    (hG : ContDiff1Family G) :
    ContinuousOn (fun q : P × ℝ => hilbI q.2 (G q.1)) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  have hcont : Continuous (fun q : P × ℝ =>
      q.2 * ∫ u in (0 : ℝ)..1, (deriv (G q.1) (q.2 * u)) ^ 2) :=
    continuous_snd.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      ((hG.cont_deriv.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).mul continuous_snd))).pow 2) continuous_const)
  exact (hcont.congr fun ⟨p, s⟩ => (integral_scale_unit s (fun t => (deriv (G p) t) ^ 2)).symm).continuousOn

private lemma local_deriv_bound {P : Type*} [TopologicalSpace P] {G : P → ℝ → ℝ}
    (hG : ContDiff1Family G) (p₀ : P) (s₀ : ℝ) :
    ∃ U ∈ 𝓝 p₀, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ U, ∀ x ∈ Set.Icc (0 : ℝ) (s₀ + 1),
      |deriv (G p) x| ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hG.cont_deriv.comp (continuous_const.prodMk continuous_id)).abs.continuousOn (s := Set.Icc 0 (s₀ + 1)))
  let M : ℝ := max B 0 + 1
  have hsub : ({p₀} : Set P) ×ˢ Set.Icc (0 : ℝ) (s₀ + 1) ⊆ {q : P × ℝ | |deriv (G q.1) q.2| < M} := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have hpe : p = p₀ := Set.mem_singleton_iff.mp hp
    have := hB x hx; rw [Real.norm_of_nonneg (abs_nonneg _)] at this
    change |deriv (G p) x| < max B 0 + 1; rw [hpe]; exact lt_of_le_of_lt this (by linarith [le_max_left B 0])
  obtain ⟨U, V, hU_open, _, hp₀U, hIccV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc
      (isOpen_lt hG.cont_deriv.abs continuous_const) hsub
  exact ⟨U, hU_open.mem_nhds (hp₀U rfl), M, by linarith [le_max_right B 0],
    fun p hp x hx => le_of_lt (hUV (Set.mk_mem_prod hp (hIccV hx)))⟩

private lemma hilbI_diffOp_le_of_bound {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {s t A M : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ A) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) A, |deriv F x| ≤ M) :
    hilbI s (diffOp t F) ≤ 4 * M ^ 2 * s := by
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  calc hilbI s (diffOp t F)
      = ∫ x in (0 : ℝ)..s, (deriv F (x + t) - deriv F x) ^ 2 :=
        intervalIntegral.integral_congr fun x _ => by rw [diffOp_of_deriv hdiff t x]; rfl
    _ ≤ ∫ _ in (0 : ℝ)..s, (4 * M ^ 2 : ℝ) := by
        refine intervalIntegral.integral_mono_on hs
          ((((hF.continuous_deriv le_rfl).comp (continuous_id.add continuous_const)).sub
            (hF.continuous_deriv le_rfl)).pow 2 |>.intervalIntegrable 0 s)
          intervalIntegrable_const fun x hx => ?_
        have hsub : |deriv F (x + t) - deriv F x| ≤ 2 * M :=
          calc |deriv F (x + t) - deriv F x|
              ≤ |deriv F (x + t)| + |deriv F x| := abs_sub _ _
            _ ≤ M + M := add_le_add (hbound _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
                (hbound _ ⟨hx.1, by linarith [hx.2]⟩)
            _ = 2 * M := by ring
        nlinarith [abs_le.mp hsub, sq_nonneg (deriv F (x + t) - deriv F x - 2 * M)]
    _ = 4 * M ^ 2 * s := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Helper: inductive step for joint continuity of any functional `T` satisfying
`0 ≤ T s G ≤ I_s(G)` and `T s G = ∫ u in 0..1, T' (s * (1 - u)) (diffOp (s * u) G)`. -/
private lemma continuousOn_unit_step {P : Type} [TopologicalSpace P] [FirstCountableTopology P]
    {G : P → ℝ → ℝ}
    (hG : ContDiff1Family G) {T : ℝ → (ℝ → ℝ) → ℝ}
    (hT_nn : ∀ {s : ℝ} {F : ℝ → ℝ}, 0 ≤ s → 0 ≤ T s F)
    (hT_le : ∀ {s : ℝ} {F : ℝ → ℝ}, 0 ≤ s → ContDiff ℝ 1 F → T s F ≤ hilbI s F)
    (hT_cont : ContinuousOn (fun q : (P × ℝ × ℝ) × ℝ => T q.2 (diffOp (q.1.2.1 * q.1.2.2) (G q.1.1)))
      (Set.univ ×ˢ Set.Ici (0 : ℝ))) :
    ContinuousOn (fun q : P × ℝ =>
      ∫ u in (0 : ℝ)..1, T (q.2 * (1 - u)) (diffOp (q.2 * u) (G q.1)))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  have hdom : ContinuousOn (fun q : (P × ℝ) × ℝ =>
      T (q.1.2 * (1 - q.2)) (diffOp (q.1.2 * q.2) (G q.1.1)))
      ((Set.univ ×ˢ Set.Ici (0 : ℝ)) ×ˢ Set.Icc (0 : ℝ) 1) := by
    let φ : (P × ℝ) × ℝ → (P × ℝ × ℝ) × ℝ :=
      fun q => ((q.1.1, q.1.2, q.2), q.1.2 * (1 - q.2))
    refine hT_cont.comp ((((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).mul (continuous_const.sub continuous_snd)))).continuousOn ?_
    rintro ⟨⟨_, s⟩, u⟩ ⟨⟨_, hs⟩, ⟨_, hu1⟩⟩
    exact ⟨trivial, mul_nonneg hs (sub_nonneg.mpr hu1)⟩
  intro ⟨p₀, s₀⟩ hq₀
  obtain ⟨U, hU, M, hM, hbound⟩ := local_deriv_bound hG p₀ s₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ => 4 * M ^ 2 * (s₀ + 1)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact ((hdom.comp (continuous_const.prodMk continuous_id).continuousOn
      fun u hu => ⟨hq, hu⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds hU (isOpen_Iio.mem_nhds (show s₀ < s₀ + 1 by linarith))),
      self_mem_nhdsWithin] with q hqU hq
    filter_upwards with u hu
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hs' : 0 ≤ q.2 * (1 - u) := mul_nonneg hq.2 (sub_nonneg.mpr hu'.2)
    rw [Real.norm_of_nonneg (hT_nn hs')]
    calc T (q.2 * (1 - u)) (diffOp (q.2 * u) (G q.1))
        ≤ hilbI (q.2 * (1 - u)) (diffOp (q.2 * u) (G q.1)) :=
          hT_le hs' (contDiff_diffOp (hG.contDiff q.1) _)
      _ ≤ 4 * M ^ 2 * (q.2 * (1 - u)) :=
          hilbI_diffOp_le_of_bound (hG.contDiff q.1) hs' (mul_nonneg hq.2 hu'.1)
            (by have hlt : q.2 < s₀ + 1 := hqU.2; linarith [show q.2 * (1 - u) + q.2 * u = q.2 by ring])
            hM (hbound q.1 hqU.1)
      _ ≤ 4 * M ^ 2 * (s₀ + 1) := by
          have hq0 : 0 ≤ q.2 := hq.2
          have hlt : q.2 < s₀ + 1 := hqU.2
          have h1 : q.2 * (1 - u) ≤ s₀ + 1 := by nlinarith [hu'.1, hu'.2]
          nlinarith [sq_nonneg M]
  · filter_upwards with u hu
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    exact (hdom ((p₀, s₀), u) ⟨hq₀, hu'⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto
        (by filter_upwards [self_mem_nhdsWithin] with q hq; exact ⟨hq, hu'⟩))

private lemma continuousOn_and_le_hilbK :
    ∀ r : ℕ,
      (∀ {P : Type} [TopologicalSpace P] [FirstCountableTopology P] {G : P → ℝ → ℝ},
        ContDiff1Family G →
        ContinuousOn (fun q : P × ℝ => hilbK q.2 r (G q.1)) (Set.univ ×ˢ Set.Ici (0 : ℝ))) ∧
      (∀ {a : ℝ} {F : ℝ → ℝ}, 0 ≤ a → ContDiff ℝ 1 F → hilbK a r F ≤ hilbI a F)
  | 0 => ⟨fun _ => by simpa [hilbK] using continuousOn_const, fun ha _ => hilbI_nonneg ha _⟩
  | 1 => ⟨fun {P} _ _ {G} hG ⟨p₀, s₀⟩ hs₀ => by
      by_cases hpos : 0 < s₀
      · exact (((continuous_const.continuousAt).div continuous_snd.continuousAt (ne_of_gt hpos)).mul
          ((hG.cont.continuousAt.sub
            (hG.cont.comp (continuous_fst.prodMk continuous_const)).continuousAt).pow 2)).continuousWithinAt
      · have hs0 : s₀ = 0 := le_antisymm (not_lt.mp hpos) hs₀.2
        subst hs0
        have hI := continuousOn_hilbI_family hG (p₀, 0) ⟨trivial, Set.mem_Ici.mpr le_rfl⟩
        rw [ContinuousWithinAt] at hI ⊢; simp only [hilbI_zero_left, hilbK_zero_left] at hI ⊢
        refine squeeze_zero_norm' ?_ hI
        filter_upwards [self_mem_nhdsWithin] with q hq
        rw [Real.norm_of_nonneg (hilbK_nonneg hq.2 1 _)]
        exact hilbK_one_le_hilbI hq.2 (hG.contDiff q.1),
    fun ha hF => hilbK_one_le_hilbI ha hF⟩
  | r + 2 =>
    let ⟨ih_cont, ih_le⟩ := continuousOn_and_le_hilbK (r + 1)
    ⟨fun hG => (continuousOn_unit_step hG (fun hs => hilbK_nonneg hs (r + 1) _)
        (fun hs hF => ih_le hs hF) (ih_cont (contDiff1Family_diffOp hG))).congr
        fun q _ => hilbK_succ_succ_eq_unit q.2 r _,
     fun {a F} ha hF => by
       by_cases h0 : a = 0
       · simp [h0]
       · have hfam : ContDiff1Family (fun _ : Unit => F) :=
           ⟨fun _ => hF, hF.continuous.comp continuous_snd,
             (hF.continuous_deriv le_rfl).comp continuous_snd⟩
         let ψ : ℝ → (Unit × ℝ × ℝ) × ℝ := fun t => (((), 1, t), a - t)
         have hψ : Continuous ψ :=
           (continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk
             (continuous_const.sub continuous_id)
         have hKc : ContinuousOn (fun t : ℝ => hilbK (a - t) (r + 1) (diffOp t F)) (Set.Icc 0 a) :=
           ((ih_cont (contDiff1Family_diffOp hfam)).comp hψ.continuousOn
             fun (t : ℝ) (ht : t ∈ Set.Icc 0 a) =>
               ⟨trivial, Set.mem_Ici.mpr (sub_nonneg.mpr ht.2)⟩).congr
             fun t _ => by
               change hilbK (a - t) (r + 1) (diffOp t F) = hilbK (a - t) (r + 1) (diffOp (1 * t) F)
               rw [one_mul]
         have hIc : ContinuousOn (fun t : ℝ => hilbI (a - t) (diffOp t F)) (Set.Icc 0 a) :=
           ((continuousOn_hilbI_family (contDiff1Family_diffOp hfam)).comp hψ.continuousOn
             fun (t : ℝ) (ht : t ∈ Set.Icc 0 a) =>
               ⟨trivial, Set.mem_Ici.mpr (sub_nonneg.mpr ht.2)⟩).congr
             fun t _ => by
               change hilbI (a - t) (diffOp t F) = hilbI (a - t) (diffOp (1 * t) F)
               rw [one_mul]
         have hmono := intervalIntegral.integral_mono_on ha
           (hKc.intervalIntegrable_of_Icc (μ := volume) ha)
           (hIc.intervalIntegrable_of_Icc (μ := volume) ha)
           fun t ht => ih_le (sub_nonneg.mpr ht.2) (contDiff_diffOp hF t)
         rw [hilbK_succ_succ]
         linarith [hilbI_eq_hilbJ_add_int (lt_of_le_of_ne ha (Ne.symm h0)) hF,
           mul_le_mul_of_nonneg_left hmono (div_nonneg zero_le_one ha),
           mul_nonneg (div_nonneg zero_le_one ha) (hilbJ_nonneg a F)]⟩

private lemma continuousOn_and_le_hilbL :
    ∀ k : ℕ,
      (∀ {P : Type} [TopologicalSpace P] [FirstCountableTopology P] {G : P → ℝ → ℝ},
        ContDiff1Family G →
        ContinuousOn (fun q : P × ℝ => hilbL q.2 k (G q.1)) (Set.univ ×ˢ Set.Ici (0 : ℝ))) ∧
      (∀ {a : ℝ} {F : ℝ → ℝ}, 0 ≤ a → ContDiff ℝ 1 F → hilbL a k F ≤ hilbI a F)
  | 0 => ⟨fun hG => continuousOn_hilbI_family hG, fun _ _ => le_rfl⟩
  | k + 1 =>
    let ⟨ih_cont, ih_le⟩ := continuousOn_and_le_hilbL k
    ⟨fun hG => (continuousOn_unit_step hG (fun hs => hilbL_nonneg hs k _)
        (fun hs hF => ih_le hs hF) (ih_cont (contDiff1Family_diffOp hG))).congr
        fun q _ => hilbL_succ_eq_unit q.2 k _,
     fun {a F} ha hF => by
       by_cases h0 : a = 0
       · simp [h0]
       · have hfam : ContDiff1Family (fun _ : Unit => F) :=
           ⟨fun _ => hF, hF.continuous.comp continuous_snd,
             (hF.continuous_deriv le_rfl).comp continuous_snd⟩
         let ψ : ℝ → (Unit × ℝ × ℝ) × ℝ := fun t => (((), 1, t), a - t)
         have hψ : Continuous ψ :=
           (continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk
             (continuous_const.sub continuous_id)
         have hLc : ContinuousOn (fun t : ℝ => hilbL (a - t) k (diffOp t F)) (Set.Icc 0 a) :=
           ((ih_cont (contDiff1Family_diffOp hfam)).comp hψ.continuousOn
             fun (t : ℝ) (ht : t ∈ Set.Icc 0 a) =>
               ⟨trivial, Set.mem_Ici.mpr (sub_nonneg.mpr ht.2)⟩).congr
             fun t _ => by
               change hilbL (a - t) k (diffOp t F) = hilbL (a - t) k (diffOp (1 * t) F)
               rw [one_mul]
         have hIc : ContinuousOn (fun t : ℝ => hilbI (a - t) (diffOp t F)) (Set.Icc 0 a) :=
           ((continuousOn_hilbI_family (contDiff1Family_diffOp hfam)).comp hψ.continuousOn
             fun (t : ℝ) (ht : t ∈ Set.Icc 0 a) =>
               ⟨trivial, Set.mem_Ici.mpr (sub_nonneg.mpr ht.2)⟩).congr
             fun t _ => by
               change hilbI (a - t) (diffOp t F) = hilbI (a - t) (diffOp (1 * t) F)
               rw [one_mul]
         have hmono := intervalIntegral.integral_mono_on ha
           (hLc.intervalIntegrable_of_Icc (μ := volume) ha)
           (hIc.intervalIntegrable_of_Icc (μ := volume) ha)
           fun t ht => ih_le (sub_nonneg.mpr ht.2) (contDiff_diffOp hF t)
         rw [hilbL_succ]
         linarith [hilbI_eq_hilbJ_add_int (lt_of_le_of_ne ha (Ne.symm h0)) hF,
           mul_le_mul_of_nonneg_left hmono (div_nonneg zero_le_one ha),
           mul_nonneg (div_nonneg zero_le_one ha) (hilbJ_nonneg a F)]⟩

lemma hilbK_le_hilbI {a : ℝ} (ha : 0 ≤ a) (r : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    hilbK a r F ≤ hilbI a F := (continuousOn_and_le_hilbK r).2 ha hF

lemma hilbL_le_hilbI {a : ℝ} (ha : 0 ≤ a) (k : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    hilbL a k F ≤ hilbI a F := (continuousOn_and_le_hilbL k).2 ha hF

lemma continuousOn_hilbK_diffOp {a : ℝ} (r : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    ContinuousOn (fun t : ℝ => hilbK (a - t) r (diffOp t F)) (Set.Icc 0 a) := by
  have hfam : ContDiff1Family (fun _ : Unit => F) :=
    ⟨fun _ => hF, hF.continuous.comp continuous_snd, (hF.continuous_deriv le_rfl).comp continuous_snd⟩
  let ψ : ℝ → (Unit × ℝ × ℝ) × ℝ := fun t => (((), 1, t), a - t)
  have hψ : Continuous ψ :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk
      (continuous_const.sub continuous_id)
  have h1 := ((continuousOn_and_le_hilbK r).1 (contDiff1Family_diffOp hfam)).comp hψ.continuousOn
    (fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) a) =>
      ⟨trivial, Set.mem_Ici.mpr (sub_nonneg.mpr ht.2)⟩)
  exact h1.congr fun t _ => by dsimp only [Function.comp_apply, ψ]; rw [one_mul]

lemma continuousOn_hilbL_diffOp {a : ℝ} (k : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    ContinuousOn (fun t : ℝ => hilbL (a - t) k (diffOp t F)) (Set.Icc 0 a) := by
  have hfam : ContDiff1Family (fun _ : Unit => F) :=
    ⟨fun _ => hF, hF.continuous.comp continuous_snd, (hF.continuous_deriv le_rfl).comp continuous_snd⟩
  let ψ : ℝ → (Unit × ℝ × ℝ) × ℝ := fun t => (((), 1, t), a - t)
  have hψ : Continuous ψ :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk
      (continuous_const.sub continuous_id)
  have h1 := ((continuousOn_and_le_hilbL k).1 (contDiff1Family_diffOp hfam)).comp hψ.continuousOn
    (fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) a) =>
      ⟨trivial, Set.mem_Ici.mpr (sub_nonneg.mpr ht.2)⟩)
  exact h1.congr fun t _ => by dsimp only [Function.comp_apply, ψ]; rw [one_mul]

lemma continuousOn_hilbK_shift (r : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ContinuousOn (fun p : ℝ × ℝ => hilbK p.2 r (fun x => G (x + p.1)))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
  (continuousOn_and_le_hilbK r).1 (contDiff1Family_shift hG)

lemma continuousOn_hilbI_shift {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ContinuousOn (fun p : ℝ × ℝ => hilbI p.2 (fun x => G (x + p.1)))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
  @continuousOn_hilbI_family ℝ _ (fun t x => G (x + t)) (contDiff1Family_shift hG)

end VarianceAndContinuity

/-! ### 4. Telescoping (eq. (70)), `C^2` bound, Weierstrass approximation, and `HasSum` (eq. (69)) -/

section Convergence

private lemma hilbL_step_eq (k : ℕ) {a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    hilbL a k F = hilbK a (k + 1) F + hilbL a (k + 1) F := by
  induction k generalizing a F with
  | zero =>
    by_cases h0 : a = 0
    · simp [h0]
    · exact hilbI_eq_hilbJ_add_int (lt_of_le_of_ne ha (Ne.symm h0)) hF
  | succ k ih =>
    conv_lhs => rw [hilbL_succ]
    conv_rhs => rw [hilbK_succ_succ, hilbL_succ]
    have hcongr : (∫ t in (0 : ℝ)..a, hilbL (a - t) k (diffOp t F)) =
        ∫ t in (0 : ℝ)..a,
          (hilbK (a - t) (k + 1) (diffOp t F) + hilbL (a - t) (k + 1) (diffOp t F)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le ha] at ht
        exact ih (sub_nonneg.mpr ht.2) (contDiff_diffOp hF t)
    have hKint := (continuousOn_hilbK_diffOp (k + 1) hF).intervalIntegrable_of_Icc (μ := volume) ha
    have hLint := (continuousOn_hilbL_diffOp (k + 1) hF).intervalIntegrable_of_Icc (μ := volume) ha
    rw [hcongr, intervalIntegral.integral_add hKint hLint, mul_add]

/-- **Exact telescoping identity (Polymath8b eq. (70))**: for `a ≥ 0`, `k : ℕ`, and `ContDiff ℝ 1 F`,
`I_a(F) = (∑ r ∈ Finset.Icc 1 k, K_{a, r}(F)) + L_{a, k}(F)`. -/
theorem hilbI_eq_sum_hilbK_add_hilbL {a : ℝ} (ha : 0 ≤ a) (k : ℕ) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) :
    hilbI a F = (∑ r ∈ Finset.Icc 1 k, hilbK a r F) + hilbL a k F := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∑ r ∈ Finset.Icc 1 (k + 1), hilbK a r F =
        (∑ r ∈ Finset.Icc 1 k, hilbK a r F) + hilbK a (k + 1) F := by
      have : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by ext x; simp; omega
      rw [this, Finset.sum_insert (by simp)]; ring
    linarith [ih, hilbL_step_eq k ha hF, hsplit]

/-- **Lower bound (Polymath8b eq. (71))**: for `a ≥ 0`, `N : ℕ`, and `ContDiff ℝ 1 F`,
`∑ r ∈ Finset.Icc 1 N, K_{a, r}(F) ≤ I_a(F)`. -/
theorem sum_hilbK_le_hilbI {a : ℝ} (ha : 0 ≤ a) (N : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    ∑ r ∈ Finset.Icc 1 N, hilbK a r F ≤ hilbI a F := by
  linarith [hilbI_eq_sum_hilbK_add_hilbL ha N hF, hilbL_nonneg ha N F]

/-- Quadratic subadditivity of `hilbL`: `L_{a, k}(F + G) ≤ 2 L_{a, k}(F) + 2 L_{a, k}(G)`. -/
lemma hilbL_add_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    hilbL a k (F + G) ≤ 2 * hilbL a k F + 2 * hilbL a k G := by
  induction k generalizing a F G with
  | zero =>
    have hf : IntervalIntegrable (fun t => (deriv F t) ^ 2) volume 0 a :=
      ((hF.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 a
    have hg : IntervalIntegrable (fun t => (deriv G t) ^ 2) volume 0 a :=
      ((hG.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 a
    calc hilbI a (F + G)
        ≤ ∫ t in (0 : ℝ)..a, (2 * (deriv F t) ^ 2 + 2 * (deriv G t) ^ 2) :=
          intervalIntegral.integral_mono_on ha
            ((((hF.add hG).continuous_deriv le_rfl).pow 2).intervalIntegrable 0 a)
            ((hf.const_mul 2).add (hg.const_mul 2)) fun t _ => by
              rw [deriv_add (hF.differentiable one_ne_zero t) (hG.differentiable one_ne_zero t)]
              nlinarith [sq_nonneg (deriv F t - deriv G t)]
      _ = 2 * hilbI a F + 2 * hilbI a G := by
          rw [intervalIntegral.integral_add (hf.const_mul 2) (hg.const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
  | succ k ih =>
    have hmono := intervalIntegral.integral_mono_on ha
      ((continuousOn_hilbL_diffOp k (hF.add hG)).intervalIntegrable_of_Icc (μ := volume) ha)
      ((((continuousOn_hilbL_diffOp k hF).intervalIntegrable_of_Icc (μ := volume) ha).const_mul 2).add
        (((continuousOn_hilbL_diffOp k hG).intervalIntegrable_of_Icc (μ := volume) ha).const_mul 2))
      fun t ht => by
        rw [show diffOp t (fun x => F x + G x) = diffOp t F + diffOp t G from diffOp_add t F G]
        exact ih (sub_nonneg.mpr ht.2) (contDiff_diffOp hF t) (contDiff_diffOp hG t)
    calc hilbL a (k + 1) (F + G)
        ≤ (1 / a) * ∫ t in (0 : ℝ)..a,
            (2 * hilbL (a - t) k (diffOp t F) + 2 * hilbL (a - t) k (diffOp t G)) :=
          mul_le_mul_of_nonneg_left hmono (div_nonneg zero_le_one ha)
      _ = 2 * hilbL a (k + 1) F + 2 * hilbL a (k + 1) G := by
          rw [intervalIntegral.integral_add
            (((continuousOn_hilbL_diffOp k hF).intervalIntegrable_of_Icc ha).const_mul 2)
            (((continuousOn_hilbL_diffOp k hG).intervalIntegrable_of_Icc ha).const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          simp only [hilbL_succ]; ring

/-- **Polymath8b's recursive upper bound on `L_{a, k}`** for `C^2` functions:
`L_{a, k}(F) ≤ ∫_0^a ∫_0^{a - t} K_{s, k}(x ↦ F'(x + t)) ds dt` for `k ≥ 1`. -/
lemma hilbL_le_int_hilbK_deriv {a : ℝ} (ha : 0 ≤ a) :
    ∀ k : ℕ, 1 ≤ k → ∀ {F : ℝ → ℝ}, ContDiff ℝ 2 F →
      hilbL a k F ≤
        ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..(a - t), hilbK s k (fun x => deriv F (x + t))
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, F, hF2 => by
    by_cases h0 : a = 0
    · simp [h0]
    · have hF1 : ContDiff ℝ 1 F := hF2.of_le (by norm_num)
      have hd1 : ContDiff ℝ 1 (deriv F) := hF2.deriv'
      have hdiff : Differentiable ℝ F := hF1.differentiable one_ne_zero
      have hI_rw : ∀ t₁ : ℝ, hilbI (a - t₁) (diffOp t₁ F) =
          ∫ t in (0 : ℝ)..(a - t₁), (deriv F (t + t₁) - deriv F t) ^ 2 := fun t₁ =>
        intervalIntegral.integral_congr fun t _ => by rw [diffOp_of_deriv hdiff t₁ t]; rfl
      have hL_cont : Continuous (Function.uncurry fun t s : ℝ =>
          (1 / a) * (deriv F (t + s) - deriv F t) ^ 2) :=
        continuous_const.mul
          (((hd1.continuous.comp (continuous_fst.add continuous_snd)).sub
            (hd1.continuous.comp continuous_fst)).pow 2)
      have hK_cont : ContinuousOn (Function.uncurry fun t s : ℝ =>
          hilbK s 1 (fun x => deriv F (x + t)))
          {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a} :=
        (continuousOn_hilbK_shift 1 hd1).mono fun _ hp => ⟨trivial, hp.2.1⟩
      calc hilbL a 1 F
          = (1 / a) * ∫ t₁ in (0 : ℝ)..a,
              ∫ t in (0 : ℝ)..(a - t₁), (deriv F (t + t₁) - deriv F t) ^ 2 := by
            simp only [hilbL_succ, hilbL_zero, hI_rw]
        _ = (1 / a) * ∫ t in (0 : ℝ)..a,
              ∫ s in (0 : ℝ)..(a - t), (deriv F (t + s) - deriv F t) ^ 2 := by
            congr 1; exact integral_triangle_swap_on ha
              ((((hd1.continuous.comp (continuous_snd.add continuous_fst)).sub
                (hd1.continuous.comp continuous_snd)).pow 2).continuousOn)
        _ = ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..(a - t),
              (1 / a) * (deriv F (t + s) - deriv F t) ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun t _ =>
              (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..(a - t),
              hilbK s 1 (fun x => deriv F (x + t)) :=
            intervalIntegral.integral_mono_on ha
              ((integral_triangle_double_continuousOn hL_cont.continuousOn).intervalIntegrable_of_Icc ha)
              ((integral_triangle_double_continuousOn hK_cont).intervalIntegrable_of_Icc ha)
              fun t ht => intervalIntegral.integral_mono_on (sub_nonneg.mpr ht.2)
                ((hL_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (a - t))
                (((continuousOn_hilbK_shift 1 hd1).comp
                  (continuous_const.prodMk continuous_id).continuousOn
                  fun s (hs : s ∈ Set.Icc 0 (a - t)) => ⟨trivial, hs.1⟩).intervalIntegrable_of_Icc (sub_nonneg.mpr ht.2))
                fun s hs => by
                  by_cases hs0 : s = 0
                  · simp [hs0]
                  · simp only [hilbK_one, hilbJ, zero_add, show s + t = t + s by ring]
                    exact mul_le_mul_of_nonneg_right
                      (one_div_le_one_div_of_le (lt_of_le_of_ne hs.1 (Ne.symm hs0))
                        (by linarith [hs.2, ht.1])) (sq_nonneg _)
  | k + 2, _, F, hF2 => by
    by_cases h0 : a = 0
    · simp [h0]
    · have hF1 : ContDiff ℝ 1 F := hF2.of_le (by norm_num)
      have hd1 : ContDiff ℝ 1 (deriv F) := hF2.deriv'
      have hdiff : Differentiable ℝ F := hF1.differentiable one_ne_zero
      have hfam : ContDiff1Family (fun p : ℝ × ℝ => diffOp p.1 (fun x => deriv F (x + p.2))) :=
        ⟨fun p => contDiff_diffOp (ContDiff.comp hd1 (contDiff_id.add contDiff_const)) p.1,
          (hd1.continuous.comp ((continuous_snd.add (continuous_fst.comp continuous_fst)).add
            (continuous_snd.comp continuous_fst))).sub
            (hd1.continuous.comp (continuous_snd.add (continuous_snd.comp continuous_fst))),
          by
            have hd2 : Continuous (deriv (deriv F)) := hd1.continuous_deriv le_rfl
            have heq : (fun q : (ℝ × ℝ) × ℝ =>
                deriv (diffOp q.1.1 (fun x => deriv F (x + q.1.2))) q.2) =
                fun q => deriv (deriv F) (q.2 + q.1.1 + q.1.2) - deriv (deriv F) (q.2 + q.1.2) := by
              ext ⟨⟨t₁, t⟩, x⟩
              have hsh : Differentiable ℝ (fun y : ℝ => deriv F (y + t)) :=
                (hd1.differentiable one_ne_zero).comp (differentiable_id.add_const t)
              have hd_sh : ∀ y, deriv (fun z => deriv F (z + t)) y = deriv (deriv F) (y + t) := by
                intro y
                have hc := ((hd1.differentiable one_ne_zero) (y + t)).hasDerivAt.comp y
                  ((hasDerivAt_id y).add_const t)
                change HasDerivAt (fun z => deriv F (z + t)) (deriv (deriv F) (y + t) * 1) y at hc
                simpa only [mul_one] using hc.deriv
              have := diffOp_of_deriv hsh t₁ x
              simpa only [diffOp, hd_sh] using this
            rw [heq]
            exact (hd2.comp ((continuous_snd.add (continuous_fst.comp continuous_fst)).add
              (continuous_snd.comp continuous_fst))).sub
              (hd2.comp (continuous_snd.add (continuous_snd.comp continuous_fst)))⟩
      have hK_cont := (continuousOn_and_le_hilbK (k + 1)).1 hfam
      let G : ℝ → ℝ → ℝ := fun t₁ t =>
        ∫ s in (0 : ℝ)..(a - t₁ - t), hilbK s (k + 1) (diffOp t₁ (fun x => deriv F (x + t)))
      let T := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a}
      have hG_cont : ContinuousOn (Function.uncurry G) T := by
        have hdom : ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
            hilbK ((a - q.1.1 - q.1.2) * q.2) (k + 1)
              (diffOp q.1.1 (fun x => deriv F (x + q.1.2)))) (T ×ˢ Set.Icc (0 : ℝ) 1) :=
          hK_cont.comp (continuous_fst.prodMk
            (((continuous_const.sub (continuous_fst.comp continuous_fst)).sub
              (continuous_snd.comp continuous_fst)).mul continuous_snd)).continuousOn
            fun ⟨⟨t₁, t⟩, u⟩ ⟨⟨_, _, h12⟩, ⟨hu0, _⟩⟩ => by
              change True ∧ 0 ≤ (a - t₁ - t) * u
              exact ⟨trivial, mul_nonneg (by linarith) hu0⟩
        exact (((continuous_const.sub continuous_fst).sub continuous_snd).continuousOn.mul
          (continuousOn_param_unit_integral (isCompact_closedTriangle a) hdom)).congr
          fun ⟨t₁, t⟩ _ => integral_scale_unit (a - t₁ - t) _
      have hstep1 : hilbL a (k + 2) F ≤
          (1 / a) * ∫ t₁ in (0 : ℝ)..a, ∫ t in (0 : ℝ)..(a - t₁), G t₁ t :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on ha
            ((continuousOn_hilbL_diffOp (k + 1) hF1).intervalIntegrable_of_Icc ha)
            ((integral_triangle_double_continuousOn hG_cont).intervalIntegrable_of_Icc ha)
            fun t₁ ht₁ =>
              (hilbL_le_int_hilbK_deriv (sub_nonneg.mpr ht₁.2) (k + 1) (Nat.succ_pos k)
                (contDiff_diffOp hF2 t₁)).trans_eq
                (intervalIntegral.integral_congr fun t _ =>
                  intervalIntegral.integral_congr fun s _ => by
                    have hfn : (fun x => deriv (diffOp t₁ F) (x + t)) =
                        diffOp t₁ (fun x => deriv F (x + t)) := by
                      ext x; rw [diffOp_of_deriv hdiff t₁ (x + t)]
                      simp only [diffOp]; congr 1; congr 1; ring
                    rw [hfn]))
          (div_nonneg zero_le_one ha)
      have hG_swap_cont : ContinuousOn (Function.uncurry fun t t₁ => G t₁ t) T :=
        show ContinuousOn (Function.uncurry G ∘ Prod.swap) T from
          hG_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
            fun ⟨t, t₁⟩ ⟨h1, h2, h3⟩ => by
              change 0 ≤ t₁ ∧ 0 ≤ t ∧ t₁ + t ≤ a
              exact ⟨h2, h1, by linarith⟩
      have hRHS_cont : ContinuousOn (Function.uncurry fun t u =>
          hilbK u (k + 2) (fun x => deriv F (x + t))) T :=
        (continuousOn_hilbK_shift (k + 2) hd1).mono fun _ hp => ⟨trivial, hp.2.1⟩
      calc hilbL a (k + 2) F
          ≤ (1 / a) * ∫ t₁ in (0 : ℝ)..a, ∫ t in (0 : ℝ)..(a - t₁), G t₁ t := hstep1
        _ = ∫ t in (0 : ℝ)..a, (1 / a) * ∫ t₁ in (0 : ℝ)..(a - t), G t₁ t := by
            rw [integral_triangle_swap_on ha hG_cont, intervalIntegral.integral_const_mul]
        _ ≤ ∫ t in (0 : ℝ)..a, ∫ u in (0 : ℝ)..(a - t),
              hilbK u (k + 2) (fun x => deriv F (x + t)) := by
            refine intervalIntegral.integral_mono_on ha
              ((continuousOn_const.mul (integral_triangle_double_continuousOn hG_swap_cont)).intervalIntegrable_of_Icc ha)
              ((integral_triangle_double_continuousOn hRHS_cont).intervalIntegrable_of_Icc ha)
              fun t ht => ?_
            let H : ℝ → ℝ → ℝ := fun t₁ s => hilbK s (k + 1) (diffOp t₁ (fun x => deriv F (x + t)))
            have hlen : 0 ≤ a - t := sub_nonneg.mpr ht.2
            have hH_cont : ContinuousOn (Function.uncurry H)
                {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a - t} :=
              hK_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
                fun _ hp => ⟨trivial, hp.2.1⟩
            have hG_eq : (∫ t₁ in (0 : ℝ)..(a - t), G t₁ t) =
                ∫ u in (0 : ℝ)..(a - t), ∫ t₁ in (0 : ℝ)..u, H t₁ (u - t₁) := by
              rw [show (∫ t₁ in (0 : ℝ)..(a - t), G t₁ t) =
                  ∫ t₁ in (0 : ℝ)..(a - t), ∫ s in (0 : ℝ)..(a - t - t₁), H t₁ s from
                intervalIntegral.integral_congr fun t₁ _ => by
                  dsimp only [G, H]; congr 1; ring]
              exact integral_triangle_shear_on hlen hH_cont
            rw [hG_eq, ← intervalIntegral.integral_const_mul]
            have hLHS_inner : ContinuousOn
                (fun u => (1 / a) * ∫ t₁ in (0 : ℝ)..u, H t₁ (u - t₁)) (Set.Icc 0 (a - t)) := by
              have hdom : ContinuousOn (fun q : ℝ × ℝ => H (q.1 * q.2) (q.1 * (1 - q.2)))
                  (Set.Icc 0 (a - t) ×ˢ Set.Icc 0 1) :=
                hH_cont.comp ((continuous_fst.mul continuous_snd).prodMk
                  (continuous_fst.mul (continuous_const.sub continuous_snd))).continuousOn
                  fun ⟨u, v⟩ ⟨hu, hv⟩ =>
                    ⟨mul_nonneg hu.1 hv.1, mul_nonneg hu.1 (sub_nonneg.mpr hv.2),
                      by change u * v + u * (1 - v) ≤ a - t; linarith [hu.2]⟩
              have hpi := continuousOn_param_unit_integral isCompact_Icc hdom
              have hmul : ContinuousOn
                  (fun u => (1 / a) * (u * ∫ v in (0 : ℝ)..1, H (u * v) (u * (1 - v))))
                  (Set.Icc 0 (a - t)) :=
                continuousOn_const.mul (continuousOn_id.mul hpi)
              refine hmul.congr fun u _ => ?_
              congr 1; rw [integral_scale_unit u (fun t₁ => H t₁ (u - t₁))]
              congr 1; exact intervalIntegral.integral_congr fun v _ => by
                congr 1; ring
            exact intervalIntegral.integral_mono_on hlen
              (hLHS_inner.intervalIntegrable_of_Icc hlen)
              (((continuousOn_hilbK_shift (k + 2) hd1).comp
                (continuous_const.prodMk continuous_id).continuousOn
                fun u (hu : u ∈ Set.Icc 0 (a - t)) => ⟨trivial, hu.1⟩).intervalIntegrable_of_Icc hlen)
              fun u hu => by
                by_cases hu0 : u = 0
                · simp [hu0]
                · exact mul_le_mul_of_nonneg_right
                    (one_div_le_one_div_of_le (lt_of_le_of_ne hu.1 (Ne.symm hu0))
                      (by linarith [hu.2, ht.1]))
                    (intervalIntegral.integral_nonneg hu.1 fun t₁ ht₁ =>
                      hilbK_nonneg (sub_nonneg.mpr ht₁.2) _ _)

/-- Convergence `hilbL a k F → 0` for `ContDiff ℝ 2 F`. -/
lemma tendsto_hilbL_zero_of_contDiff2 {a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Tendsto (fun k => hilbL a k F) atTop (𝓝 0) := by
  have hd1 : ContDiff ℝ 1 (deriv F) := hF.deriv'
  let T := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a}
  have hKc : ∀ k : ℕ, ContinuousOn (Function.uncurry fun t s => hilbK s k (fun x => deriv F (x + t))) T :=
    fun k => (continuousOn_hilbK_shift k hd1).mono fun _ hp => ⟨trivial, hp.2.1⟩
  have hIc : ContinuousOn (Function.uncurry fun t s => hilbI s (fun x => deriv F (x + t))) T :=
    (continuousOn_hilbI_shift hd1).mono fun _ hp => ⟨trivial, hp.2.1⟩
  let C : ℝ := ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..(a - t), hilbI s (fun x => deriv F (x + t))
  have hsum_bd : ∀ N : ℕ, ∑ k ∈ Finset.range N, hilbL a (k + 1) F ≤ C := fun N => by
    have hK_int : ∀ k ∈ Finset.range N,
        IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..(a - t), hilbK s (k + 1) (fun x => deriv F (x + t)))
          volume 0 a := fun k _ => (integral_triangle_double_continuousOn (hKc (k + 1))).intervalIntegrable_of_Icc ha
    have hsum_int_K : IntervalIntegrable
        (fun t => ∑ k ∈ Finset.range N,
          ∫ s in (0 : ℝ)..(a - t), hilbK s (k + 1) (fun x => deriv F (x + t))) volume 0 a := by
      have : IntervalIntegrable
          (∑ k ∈ Finset.range N,
            fun t => ∫ s in (0 : ℝ)..(a - t), hilbK s (k + 1) (fun x => deriv F (x + t)))
          volume 0 a := IntervalIntegrable.sum (Finset.range N) hK_int
      exact this.congr fun t _ => by simp only [Finset.sum_apply]
    calc ∑ k ∈ Finset.range N, hilbL a (k + 1) F
        ≤ ∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..(a - t),
            hilbK s (k + 1) (fun x => deriv F (x + t)) :=
          Finset.sum_le_sum fun k _ => hilbL_le_int_hilbK_deriv ha (k + 1) (Nat.succ_pos k) hF
      _ = ∫ t in (0 : ℝ)..a, ∑ k ∈ Finset.range N,
            ∫ s in (0 : ℝ)..(a - t), hilbK s (k + 1) (fun x => deriv F (x + t)) :=
          (intervalIntegral.integral_finsetSum hK_int).symm
      _ ≤ C := intervalIntegral.integral_mono_on ha hsum_int_K
          ((integral_triangle_double_continuousOn hIc).intervalIntegrable_of_Icc ha) fun t ht => by
            have hin : ∀ k ∈ Finset.range N,
                IntervalIntegrable (fun s => hilbK s (k + 1) (fun x => deriv F (x + t))) volume 0 (a - t) :=
              fun k _ => ((continuousOn_hilbK_shift (k + 1) hd1).comp
                (continuous_const.prodMk continuous_id).continuousOn
                fun s (hs : s ∈ Set.Icc 0 (a - t)) => ⟨trivial, hs.1⟩).intervalIntegrable_of_Icc (sub_nonneg.mpr ht.2)
            have hsum_in : IntervalIntegrable
                (fun s => ∑ k ∈ Finset.range N, hilbK s (k + 1) (fun x => deriv F (x + t)))
                volume 0 (a - t) :=
              (IntervalIntegrable.sum (Finset.range N) hin).congr fun s _ => by
                simp only [Finset.sum_apply]
            rw [← intervalIntegral.integral_finsetSum hin]
            refine intervalIntegral.integral_mono_on (sub_nonneg.mpr ht.2) hsum_in
              (((continuousOn_hilbI_shift hd1).comp (continuous_const.prodMk continuous_id).continuousOn
                fun s (hs : s ∈ Set.Icc 0 (a - t)) => ⟨trivial, hs.1⟩).intervalIntegrable_of_Icc (sub_nonneg.mpr ht.2))
              fun s hs => ?_
            rw [show ∑ k ∈ Finset.range N, hilbK s (k + 1) (fun x => deriv F (x + t)) =
                ∑ r ∈ Finset.Icc 1 N, hilbK s r (fun x => deriv F (x + t)) from
              Finset.sum_bij (fun k _ => k + 1)
                (fun k hk => by rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                (fun _ _ _ _ h => by omega)
                (fun r hr => by
                  rw [Finset.mem_Icc] at hr
                  exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩)
                (fun _ _ => rfl)]
            exact sum_hilbK_le_hilbI hs.1 N (ContDiff.comp hd1 (contDiff_id.add contDiff_const))
  exact (tendsto_add_atTop_iff_nat 1).mp
    (summable_of_sum_range_le (fun k => hilbL_nonneg ha (k + 1) F) hsum_bd).tendsto_atTop_zero

/-- Convergence `hilbL a k F → 0` for **every** `ContDiff ℝ 1 F` (via Weierstrass polynomial
approximation of `deriv F` on `[0, a]`). -/
theorem tendsto_hilbL_zero {a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Tendsto (fun k => hilbL a k F) atTop (𝓝 0) := by
  by_cases h0 : a = 0
  · subst h0; simp [hilbL_zero_left]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := Real.sqrt (ε / (4 * a))
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 a (deriv F)
      (hF.continuous_deriv le_rfl).continuousOn δ (Real.sqrt_pos.mpr (div_pos hε (by linarith)))
    let q : Polynomial ℝ := p.sum fun n c => Polynomial.monomial (n + 1) (c / (n + 1 : ℝ))
    have hq_deriv : Polynomial.derivative q = p := by
      dsimp only [q, Polynomial.sum]
      rw [map_sum]
      ext k
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.derivative_monomial, Polynomial.coeff_monomial, Nat.add_sub_cancel]
      by_cases hk : k ∈ p.support
      · rw [Finset.sum_eq_single k (fun n _ hne => by simp [hne]) (fun h => absurd hk h)]
        simp [show (k : ℝ) + 1 ≠ 0 by positivity]
      · rw [Finset.sum_eq_zero (fun n hn => by
          have : n ≠ k := fun h => hk (h ▸ hn); simp [this])]
        exact (Polynomial.notMem_support_iff.mp hk).symm
    let G : ℝ → ℝ := fun x => Polynomial.eval x q
    have hG2 : ContDiff ℝ 2 G := by
      change ContDiff ℝ 2 (fun x : ℝ => q.eval x)
      induction q using Polynomial.induction_on' with
      | add r s hr hs =>
        simpa only [Polynomial.eval_add] using hr.add hs
      | monomial n c =>
        have h1 : ContDiff ℝ 2 (fun x : ℝ => c * x ^ n) :=
          contDiff_const.mul (contDiff_id.pow n)
        simpa only [Polynomial.eval_monomial] using h1
    have hG1 : ContDiff ℝ 1 G := hG2.of_le (by norm_num)
    have hI_err : hilbI a (F - G) ≤ ε / 4 := by
      calc hilbI a (F - G)
          = ∫ x in (0 : ℝ)..a, (deriv F x - Polynomial.eval x p) ^ 2 :=
            intervalIntegral.integral_congr fun x _ => by
              rw [deriv_sub (hF.differentiable one_ne_zero x) (hG1.differentiable one_ne_zero x),
                show deriv G x = p.eval x by change deriv (fun y => q.eval y) x = _; rw [Polynomial.deriv, hq_deriv]]
        _ ≤ ∫ _ in (0 : ℝ)..a, δ ^ 2 :=
            intervalIntegral.integral_mono_on ha
              (((hF.continuous_deriv le_rfl).sub p.continuous).pow 2 |>.intervalIntegrable 0 a)
              intervalIntegrable_const fun x hx => by
                have := abs_lt.mp (hp x hx); nlinarith
        _ = a * δ ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ = ε / 4 := by rw [Real.sq_sqrt (div_pos hε (by linarith)).le]; field_simp [ne_of_gt ha_pos]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_hilbL_zero_of_contDiff2 ha hG2) (ε / 4) (by linarith)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hilbL_nonneg ha k F)]
    have hGk : hilbL a k G < ε / 4 := by
      simpa [Real.dist_eq, abs_of_nonneg (hilbL_nonneg ha k G)] using hN k hk
    have htri : hilbL a k F ≤ 2 * hilbI a (F - G) + 2 * hilbL a k G := by
      calc hilbL a k F = hilbL a k ((F - G) + G) := by congr 1; ext x; simp
        _ ≤ 2 * hilbL a k (F - G) + 2 * hilbL a k G := hilbL_add_le ha k (hF.sub hG1) hG1
        _ ≤ 2 * hilbI a (F - G) + 2 * hilbL a k G :=
            add_le_add_left (mul_le_mul_of_nonneg_left (hilbL_le_hilbI ha k (hF.sub hG1)) (by norm_num)) _
    linarith [htri, hI_err, hGk]

/-- **Hilbert-space variance identity (Polymath8b eq. (69))**: for any `a ≥ 0` and
`ContDiff ℝ 1 F`, `HasSum (fun r => K_{a, r + 1}(F)) (I_a(F))`. -/
theorem hasSum_hilbK {a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    HasSum (fun r => hilbK a (r + 1) F) (hilbI a F) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun r => hilbK_nonneg ha (r + 1) F)]
  have hsum_eq : ∀ N : ℕ, ∑ r ∈ Finset.range N, hilbK a (r + 1) F = hilbI a F - hilbL a N F := by
    intro N
    rw [show ∑ r ∈ Finset.range N, hilbK a (r + 1) F = ∑ r ∈ Finset.Icc 1 N, hilbK a r F from
      Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => by rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun r hr => by
          rw [Finset.mem_Icc] at hr
          exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ => rfl)]
    linarith [hilbI_eq_sum_hilbK_add_hilbL ha N hF]
  simp_rw [hsum_eq]
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_hilbL_zero ha hF)

/-- Specialization of `hasSum_hilbK` to `a = 1`. -/
theorem hasSum_hilbK_one {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    HasSum (fun r => hilbK 1 (r + 1) F) (hilbI 1 F) :=
  hasSum_hilbK zero_le_one hF

end Convergence

/-! ### 5. Connection to the ordered simplex integral (Polymath8b eq. (67)) -/

section OrderedSimplex

private lemma prod_tail_sum_cons (a t : ℝ) {m : ℕ} (y : Fin m → ℝ) :
    ∏ i : Fin (m + 2), (∑ j : Fin (m + 2) with i ≤ j, simplexExtend a (Fin.cons t y) j)⁻¹ =
      (1 / a) * ∏ i : Fin (m + 1), (∑ j : Fin (m + 1) with i ≤ j, simplexExtend (a - t) y j)⁻¹ := by
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [show Finset.univ.filter (fun j : Fin (m + 2) => (0 : Fin (m + 2)) ≤ j) = Finset.univ by
      ext j; simp, sum_simplexExtend, one_div]
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; rw [simplexExtend_cons]
    refine Finset.sum_bij (fun (j : Fin (m + 2)) hj => Fin.pred j (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ne_of_gt (lt_of_lt_of_le (Fin.succ_pos i) hj)))
      (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                      rw [← Fin.succ_le_succ_iff, Fin.succ_pred]; exact hj)
      (fun _ _ _ _ heq => by simpa [Fin.succ_pred] using congrArg Fin.succ heq)
      (fun j' hj' => ⟨j'.succ, by simp_all [Fin.succ_le_succ_iff], by simp⟩)
      (fun j hj => by
        have hjne : j ≠ 0 := ne_of_gt (lt_of_lt_of_le (Fin.succ_pos i) (by simp_all))
        conv_lhs => rw [← Fin.succ_pred j hjne]
        rw [Fin.cons_succ])

private lemma measurableSet_cons_fullSimplex (a : ℝ) (m : ℕ) :
    MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ioo (0 : ℝ) a ∧ p.2 ∈ fullSimplex (a - p.1) m} := by
  have heq : {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ioo (0 : ℝ) a ∧ p.2 ∈ fullSimplex (a - p.1) m} =
      {p | 0 < p.1} ∩ ({p | p.1 < a} ∩ {p | p.2 ∈ fullSimplex (a - p.1) m}) := by
    ext p; simp [Set.mem_Ioo, and_assoc]
  rw [heq]
  refine (isOpen_lt (continuous_const (y := (0 : ℝ)))
      (continuous_fst (X := ℝ) (Y := Fin m → ℝ))).measurableSet.inter
    ((isOpen_lt (continuous_fst (X := ℝ) (Y := Fin m → ℝ))
      (continuous_const (y := a))).measurableSet.inter ?_)
  rw [show {p : ℝ × (Fin m → ℝ) | p.2 ∈ fullSimplex (a - p.1) m} =
      ⋂ j : Fin (m + 1), {p | 0 < simplexExtend (a - p.1) p.2 j} by
    ext ⟨t, y⟩; simp [mem_fullSimplex_iff_pos]]
  refine MeasurableSet.iInter fun j => ?_
  have hcont_j : Continuous (fun p : ℝ × (Fin m → ℝ) => simplexExtend (a - p.1) p.2 j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [simplexExtend_last]
      exact (continuous_const.sub continuous_fst).sub
        (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd)
    · simp only [simplexExtend_castSucc]
      exact (continuous_apply i).comp continuous_snd
  exact (isOpen_lt continuous_const hcont_j).measurableSet

private lemma lintegral_fullSimplex_eq_hilbK :
    ∀ {a : ℝ}, 0 < a → ∀ (n : ℕ) {F : ℝ → ℝ}, ContDiff ℝ 1 F →
      ∫⁻ y in fullSimplex a n,
          ENNReal.ofReal ((iterDiffOp (List.ofFn (simplexExtend a y)) F 0) ^ 2) *
            ENNReal.ofReal
              (∏ i : Fin (n + 1), (∑ j : Fin (n + 1) with i ≤ j, simplexExtend a y j)⁻¹) =
        ENNReal.ofReal (hilbK a (n + 1) F)
  | a, ha, 0, F, _ => by
    rw [show fullSimplex a 0 = Set.univ by ext y; simp [fullSimplex, ha], Measure.restrict_univ]
    have hconst : ∀ y : Fin 0 → ℝ,
        ENNReal.ofReal ((iterDiffOp (List.ofFn (simplexExtend a y)) F 0) ^ 2) *
            ENNReal.ofReal (∏ i : Fin 1, (∑ j : Fin 1 with i ≤ j, simplexExtend a y j)⁻¹) =
          ENNReal.ofReal (hilbK a 1 F) := fun y => by
      have hs : simplexExtend a y 0 = a := by
        simpa [simplexExtend_last] using (simplexExtend_last a y)
      rw [show List.ofFn (simplexExtend a y) = [a] by simp [List.ofFn_succ, hs]]
      simp only [iterDiffOp_cons, iterDiffOp_nil, diffOp, zero_add, Fin.prod_univ_one, hilbK_one, hilbJ]
      rw [show Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) ≤ j) = Finset.univ by ext j; simp,
        Fin.sum_univ_one, hs, ← ENNReal.ofReal_mul (sq_nonneg _), one_div, mul_comm]
    simp_rw [hconst, lintegral_const]
    have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by simp,
        MeasureTheory.volume_pi_pi]; simp
    simp [hvol]
  | a, ha, m + 1, F, hF => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    let D := {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ioo (0 : ℝ) a ∧ p.2 ∈ fullSimplex (a - p.1) m}
    have hpre : e ⁻¹' fullSimplex a (m + 1) = D := by
      ext ⟨t, y⟩
      simp only [D, Set.mem_preimage, mem_fullSimplex_iff_pos, Set.mem_ofPred_eq, Set.mem_Ioo]
      have he_eq : e (t, y) = Fin.cons t y := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [e]
      rw [he_eq, simplexExtend_cons]
      constructor
      · intro h
        have hrest : ∀ j : Fin (m + 1), 0 < simplexExtend (a - t) y j := fun j => by simpa using h j.succ
        have hlast := hrest (Fin.last m); simp only [simplexExtend_last] at hlast
        exact ⟨⟨by simpa using h 0,
          by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ =>
            (show 0 < y i by simpa using hrest i.castSucc).le]⟩, hrest⟩
      · rintro ⟨⟨ht0, _⟩, hy⟩ j
        refine Fin.cases (by simpa using ht0) (fun i => by simpa using hy i) j
    let Φ : ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun p =>
      ENNReal.ofReal ((iterDiffOp (List.ofFn (simplexExtend a (e p))) F 0) ^ 2) *
        ENNReal.ofReal (∏ i : Fin (m + 2), (∑ j : Fin (m + 2) with i ≤ j, simplexExtend a (e p) j)⁻¹)
    have hΦ_meas : Measurable Φ := by
      have he_cont : Continuous e :=
        continuous_pi fun j => Fin.cases continuous_fst
          (fun i => (continuous_apply i).comp continuous_snd) j
      exact (ENNReal.measurable_ofReal.comp
        (((continuous_iterDiffOp_ofFn hF.continuous).comp
          (((continuous_simplexExtend a (m + 1)).comp he_cont).prodMk
            continuous_const)).measurable.pow_const 2)).mul
        (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
          (Finset.measurable_sum _ fun j _ =>
            (measurable_pi_apply j).comp
              ((continuous_simplexExtend a (m + 1)).measurable.comp e.measurable)).inv))
    rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding, hpre,
      ← lintegral_indicator (measurableSet_cons_fullSimplex a m),
      lintegral_prod _ (hΦ_meas.indicator (measurableSet_cons_fullSimplex a m)).aemeasurable]
    have hinner : ∀ t : ℝ, (∫⁻ y : Fin m → ℝ, D.indicator Φ (t, y)) =
        (Set.Ioo (0 : ℝ) a).indicator
          (fun t => ENNReal.ofReal ((1 / a) * hilbK (a - t) (m + 1) (diffOp t F))) t := by
      intro t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) a
      · simp only [Set.indicator_of_mem ht]
        have hind : (fun y : Fin m → ℝ => D.indicator Φ (t, y)) =
            (fullSimplex (a - t) m).indicator (fun y =>
              ENNReal.ofReal (1 / a) *
                (ENNReal.ofReal ((iterDiffOp (List.ofFn (simplexExtend (a - t) y)) (diffOp t F) 0) ^ 2) *
                  ENNReal.ofReal (∏ i : Fin (m + 1), (∑ j : Fin (m + 1) with i ≤ j, simplexExtend (a - t) y j)⁻¹))) := by
          ext y
          by_cases hy : y ∈ fullSimplex (a - t) m
          · simp only [Set.indicator_of_mem (show (t, y) ∈ D from ⟨ht, hy⟩), Set.indicator_of_mem hy, Φ]
            have he_eq : e (t, y) = Fin.cons t y := by
              ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [e]
            rw [he_eq, prod_tail_sum_cons, ENNReal.ofReal_mul (div_nonneg zero_le_one ha.le),
              simplexExtend_cons, List.ofFn_succ, iterDiffOp_cons, Fin.cons_zero]
            have htail : (List.ofFn fun i : Fin (m + 1) =>
                Fin.cons (α := fun _ => ℝ) t (simplexExtend (a - t) y) i.succ) =
                List.ofFn (simplexExtend (a - t) y) := by
              congr 1
            rw [htail]
            ring
          · simp [Set.indicator_of_notMem (show (t, y) ∉ D from fun h => hy h.2), Set.indicator_of_notMem hy]
        have hinner_meas : Measurable (fun y : Fin m → ℝ =>
            ENNReal.ofReal ((iterDiffOp (List.ofFn (simplexExtend (a - t) y)) (diffOp t F) 0) ^ 2) *
              ENNReal.ofReal (∏ i : Fin (m + 1),
                (∑ j : Fin (m + 1) with i ≤ j, simplexExtend (a - t) y j)⁻¹)) :=
          (ENNReal.measurable_ofReal.comp
            (((continuous_iterDiffOp_ofFn (contDiff_diffOp hF t).continuous).comp
              ((continuous_simplexExtend (a - t) m).prodMk continuous_const)).measurable.pow_const 2)).mul
            (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
              (Finset.measurable_sum _ fun j _ =>
                (measurable_pi_apply j).comp (continuous_simplexExtend (a - t) m).measurable).inv))
        rw [hind, lintegral_indicator (isOpen_fullSimplex (a - t) m).measurableSet,
          lintegral_const_mul _ hinner_meas,
          lintegral_fullSimplex_eq_hilbK (sub_pos.mpr ht.2) m (contDiff_diffOp hF t),
          ← ENNReal.ofReal_mul (div_nonneg zero_le_one ha.le)]
      · simp only [Set.indicator_of_notMem ht]
        have hz : (fun y : Fin m → ℝ => D.indicator Φ (t, y)) = 0 := by
          ext y; exact Set.indicator_of_notMem (show (t, y) ∉ D from fun h => ht h.1) _
        rw [hz]; exact lintegral_zero
    rw [show (fun t : ℝ => ∫⁻ y : Fin m → ℝ, D.indicator Φ (t, y)) =
        (Set.Ioo (0 : ℝ) a).indicator
          (fun t => ENNReal.ofReal ((1 / a) * hilbK (a - t) (m + 1) (diffOp t F))) from
        funext hinner]
    rw [lintegral_indicator measurableSet_Ioo,
      show volume.restrict (Set.Ioo (0 : ℝ) a) = volume.restrict (Set.Ioc (0 : ℝ) a) from
        MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (f := fun t => (1 / a) * hilbK (a - t) (m + 1) (diffOp t F))
        (((continuousOn_const.mul (continuousOn_hilbK_diffOp (m + 1) hF)).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self)
        (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun t ht =>
          mul_nonneg (div_nonneg zero_le_one ha.le) (hilbK_nonneg (sub_nonneg.mpr ht.2) _ _)),
      ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const_mul]
    rfl

/-- Exact `ENNReal` equality between `hilbK a (n + 1) F` and the ordered-simplex integral. -/
theorem lintegral_orderedSimplex_eq_hilbK {a : ℝ} (ha : 0 < a) (n : ℕ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    ∫⁻ x in orderedSimplex a n,
        ENNReal.ofReal ((iterDiffOp (List.ofFn (simplexExtend a x)) F 0) ^ 2 /
          ∏ i : Fin (n + 1), simplexExtend a x i) =
      ENNReal.ofReal (hilbK a (n + 1) F) := by
  let g : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal ((iterDiffOp (List.ofFn t) F 0) ^ 2)
  calc ∫⁻ x in orderedSimplex a n,
          ENNReal.ofReal ((iterDiffOp (List.ofFn (simplexExtend a x)) F 0) ^ 2 /
            ∏ i : Fin (n + 1), simplexExtend a x i)
      = ∫⁻ x in orderedSimplex a n,
          g (simplexExtend a x) * ENNReal.ofReal (∏ i : Fin (n + 1), simplexExtend a x i)⁻¹ :=
        setLIntegral_congr_fun (isOpen_orderedSimplex a n).measurableSet fun x _ => by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ∫⁻ y in fullSimplex a n,
          g (simplexExtend a y) *
            ENNReal.ofReal (∏ i : Fin (n + 1), (∑ j : Fin (n + 1) with i ≤ j, simplexExtend a y j)⁻¹) :=
        lintegral_orderedSimplex_eq_fullSimplex ha n
          (ENNReal.measurable_ofReal.comp
            (((continuous_iterDiffOp_ofFn hF.continuous).comp
              (continuous_id.prodMk continuous_const)).measurable.pow_const 2))
          (fun t σ => by simp only [g, iterDiffOp_ofFn_comp_perm])
    _ = ENNReal.ofReal (hilbK a (n + 1) F) := lintegral_fullSimplex_eq_hilbK ha n hF

/-- Integrability of the ordered-simplex integrand for every `ContDiff ℝ 1 F`. -/
theorem integrableOn_orderedSimplex {a : ℝ} (ha : 0 < a) (n : ℕ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    IntegrableOn
      (fun x : Fin n → ℝ =>
        (iterDiffOp (List.ofFn (simplexExtend a x)) F 0) ^ 2 /
          ∏ i : Fin (n + 1), simplexExtend a x i)
      (orderedSimplex a n) volume := by
  have hf_meas : Measurable (fun x : Fin n → ℝ =>
      (iterDiffOp (List.ofFn (simplexExtend a x)) F 0) ^ 2 /
        ∏ i : Fin (n + 1), simplexExtend a x i) :=
    (((continuous_iterDiffOp_ofFn hF.continuous).comp
      ((continuous_simplexExtend a n).prodMk continuous_const)).measurable.pow_const 2).div
      (Finset.measurable_prod _ fun i _ =>
        (measurable_pi_apply i).comp (continuous_simplexExtend a n).measurable)
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.eventually_of_mem
    (self_mem_ae_restrict (isOpen_orderedSimplex a n).measurableSet) fun x hx =>
      div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => (hx.1 i).le)),
    lintegral_orderedSimplex_eq_hilbK ha n hF]
  exact ENNReal.ofReal_lt_top

/-- **Exact ordered-simplex integral representation of `hilbK a (n + 1) F`
(Polymath8b eq. (67))**. -/
theorem hilbK_eq_orderedSimplex_integral {a : ℝ} (ha : 0 < a) (n : ℕ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    hilbK a (n + 1) F =
      ∫ x in orderedSimplex a n,
        (iterDiffOp (List.ofFn (simplexExtend a x)) F 0) ^ 2 /
          ∏ i : Fin (n + 1), simplexExtend a x i := by
  have hnn : 0 ≤ᶠ[ae (volume.restrict (orderedSimplex a n))] fun x : Fin n → ℝ =>
      (iterDiffOp (List.ofFn (simplexExtend a x)) F 0) ^ 2 /
        ∏ i : Fin (n + 1), simplexExtend a x i :=
    Filter.eventually_of_mem (self_mem_ae_restrict (isOpen_orderedSimplex a n).measurableSet)
      fun x hx => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => (hx.1 i).le)
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn
      (integrableOn_orderedSimplex ha n hF).aestronglyMeasurable,
    lintegral_orderedSimplex_eq_hilbK ha n hF,
    ENNReal.toReal_ofReal (hilbK_nonneg ha.le (n + 1) F)]

/-- **Polymath8b eq. (67)**: ordered-simplex series equals `∫_0^1 F'(t)^2 dt`. -/
theorem hasSum_orderedSimplex_integral {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    HasSum
      (fun n : ℕ =>
        ∫ x in orderedSimplex 1 n,
          (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0) ^ 2 /
            ∏ i : Fin (n + 1), simplexExtend 1 x i)
      (∫ t in (0 : ℝ)..1, (deriv F t) ^ 2) :=
  (hasSum_hilbK_one hF).congr_fun fun n => (hilbK_eq_orderedSimplex_integral zero_lt_one n hF).symm

end OrderedSimplex

/-! ### 6. Polarized bilinear identity (Polymath8b eq. (66)) -/

section Polarized

/-- **Polarized Hilbert-space variance identity** at `a = 1`:
`HasSum (fun r => hilbKBilin 1 (r + 1) F G) (∫ t in 0..1, deriv F t * deriv G t)`. -/
theorem hasSum_hilbKBilin_one {F G : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    HasSum (fun r : ℕ => hilbKBilin 1 (r + 1) F G)
      (∫ t in (0 : ℝ)..1, deriv F t * deriv G t) := by
  have hFG_add : ContDiff ℝ 1 (F + G) := hF.add hG
  have hFG_sub : ContDiff ℝ 1 (F - G) := hF.sub hG
  have hdiff := ((hasSum_hilbK_one hFG_add).sub (hasSum_hilbK_one hFG_sub)).div_const 4
  have hpol : (hilbI 1 (F + G) - hilbI 1 (F - G)) / 4 =
      ∫ t in (0 : ℝ)..1, deriv F t * deriv G t := by
    unfold hilbI
    rw [← intervalIntegral.integral_sub
      (f := fun t => (deriv (F + G) t) ^ 2) (g := fun t => (deriv (F - G) t) ^ 2)
      ((hFG_add.continuous_deriv le_rfl).pow 2 |>.intervalIntegrable 0 1)
      ((hFG_sub.continuous_deriv le_rfl).pow 2 |>.intervalIntegrable 0 1),
      ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t _ => by
      rw [deriv_add (hF.differentiable one_ne_zero t) (hG.differentiable one_ne_zero t),
        deriv_sub (hF.differentiable one_ne_zero t) (hG.differentiable one_ne_zero t)]; ring
  rwa [hpol] at hdiff

/-- Exact ordered-simplex integral representation of `hilbKBilin a (n + 1) F G`. -/
theorem hilbKBilin_eq_orderedSimplex_integral {a : ℝ} (ha : 0 < a) (n : ℕ)
    {F G : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    hilbKBilin a (n + 1) F G =
      ∫ x in orderedSimplex a n,
        (iterDiffOp (List.ofFn (simplexExtend a x)) F 0 *
          iterDiffOp (List.ofFn (simplexExtend a x)) G 0) /
          ∏ i : Fin (n + 1), simplexExtend a x i := by
  have hFG_add : ContDiff ℝ 1 (F + G) := hF.add hG
  have hFG_sub : ContDiff ℝ 1 (F - G) := hF.sub hG
  unfold hilbKBilin
  rw [hilbK_eq_orderedSimplex_integral ha n hFG_add,
    hilbK_eq_orderedSimplex_integral ha n hFG_sub,
    ← MeasureTheory.integral_sub (integrableOn_orderedSimplex ha n hFG_add)
      (integrableOn_orderedSimplex ha n hFG_sub),
    ← MeasureTheory.integral_div]
  exact MeasureTheory.setIntegral_congr_fun (isOpen_orderedSimplex a n).measurableSet fun x _ => by
    rw [iterDiffOp_add, iterDiffOp_sub]; ring

/-- **Polymath8b eq. (66)**: polarized ordered-simplex series equals `∫_0^1 F'(t) G'(t) dt`. -/
theorem hasSum_orderedSimplex_bilinear {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    HasSum
      (fun n : ℕ =>
        ∫ x in orderedSimplex 1 n,
          (iterDiffOp (List.ofFn (simplexExtend 1 x)) F 0 *
            iterDiffOp (List.ofFn (simplexExtend 1 x)) G 0) /
            ∏ i : Fin (n + 1), simplexExtend 1 x i)
      (∫ t in (0 : ℝ)..1, deriv F t * deriv G t) :=
  (hasSum_hilbKBilin_one hF hG).congr_fun fun n =>
    (hilbKBilin_eq_orderedSimplex_integral zero_lt_one n hF hG).symm

end Polarized

end GEHPrimeGaps.Sieve
