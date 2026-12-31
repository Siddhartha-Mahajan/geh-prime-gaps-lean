/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.HilbertSimplex
public import GEHPrimeGaps.Sieve.Weights
public import GEHPrimeGaps.Sieve.PrimePNTBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Prime ordered-simplex asymptotics (Polymath8b §4.5 Step 5)

Deduces from `PrimeNumberTheoremAnd.MediumPNT`:
1. `tendsto_theta_div_self`: `θ(x) / x → 1` as `x → ∞`.
2. `sum_primes_Ioc_log_mul_eq`: exact 1D partial summation for `∑_{a < p ≤ b} f(p) log p`.
3. `tendsto_prime_dyadic_count`: `(log y / y) * #{p prime : y < p ≤ 2y} → 1`.
4. `tendsto_sum_inv_prime_rpow`: `∑_{x^a < p ≤ x^b} 1 / p → log (b / a)` for `0 < a ≤ b`.
5. `tendsto_prime_orderedSimplex_sum`: for fixed `r ≥ 1`, `0 < ε < 1`, and continuous
   `f : (Fin r → ℝ) → ℝ`,
   `(log x / x) * ∑_{x^ε < p_1 < ... < p_r, x ≤ ∏ p_i ≤ 2x} f(log_x p_1, ..., log_x p_r)`
   converges as `x → ∞` to the ordered-simplex integral
   `∫_{y ∈ orderedSimplex 1 (r - 1), ε ≤ simplexExtend 1 y 0} f(simplexExtend 1 y) / ∏ t_i`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped Chebyshev ENNReal

namespace GEHPrimeGaps.Sieve

/-! ### 2. Grid-cube Riemann sum for prime reciprocals -/

/-- Prime tuples `x^ε < p_0 < ... < p_{r-1}` with `x ≤ ∏ p_i ≤ 2x`. -/
noncomputable def primeOrderedTuples (x ε : ℝ) (r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => (Finset.Ioc ⌊x ^ ε⌋₊ ⌊2 * x⌋₊).filter Nat.Prime).filter
    fun p => StrictMono p ∧ x ≤ (∏ i : Fin r, (p i : ℝ)) ∧ (∏ i : Fin r, (p i : ℝ)) ≤ 2 * x

/-- Grid point `t_j = ε + j * ((1 - ε) / N)`. -/
private noncomputable def gridPt (ε : ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  ε + (j : ℝ) * ((1 - ε) / (N : ℝ))

private lemma gridPt_mono {ε : ℝ} (hε1 : ε < 1) {N : ℕ} {i j : ℕ} (hij : i ≤ j) :
    gridPt ε N i ≤ gridPt ε N j := by
  unfold gridPt
  have hstep : 0 ≤ (1 - ε) / (N : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg N)
  nlinarith [show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij]

private lemma gridPt_strictMono {ε : ℝ} (hε1 : ε < 1) {N : ℕ} (hN : 0 < N) {i j : ℕ} (hij : i < j) :
    gridPt ε N i < gridPt ε N j := by
  unfold gridPt
  have hstep : 0 < (1 - ε) / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  nlinarith [show (i : ℝ) < (j : ℝ) by exact_mod_cast hij]

private lemma gridPt_zero (ε : ℝ) (N : ℕ) : gridPt ε N 0 = ε := by simp [gridPt]

private lemma gridPt_self (ε : ℝ) {N : ℕ} (hN : 0 < N) : gridPt ε N N = 1 := by
  unfold gridPt
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]; ring

private lemma gridPt_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (N j : ℕ) :
    0 < gridPt ε N j :=
  lt_of_lt_of_le hε (by simpa [gridPt_zero] using gridPt_mono hε1 (Nat.zero_le j))

private lemma gridPt_le_one {ε : ℝ} (hε1 : ε < 1) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j ≤ N) :
    gridPt ε N j ≤ 1 :=
  (gridPt_mono hε1 hj).trans_eq (gridPt_self ε hN)

/-- The `m`-dimensional half-open grid cube `∏ i, (gridPt (α i), gridPt (α i + 1)]`. -/
private noncomputable def gridCube (ε : ℝ) (N m : ℕ) (α : Fin m → Fin N) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i => Set.Ioc (gridPt ε N (α i).val) (gridPt ε N ((α i).val + 1))

/-- Mass of a grid cube under the measure `∏ t_i⁻¹ dt_i`. -/
private noncomputable def gridCubeMass (ε : ℝ) (N m : ℕ) (α : Fin m → Fin N) : ℝ :=
  ∏ i : Fin m, Real.log (gridPt ε N ((α i).val + 1) / gridPt ε N (α i).val)

/-- Prime box corresponding to a grid cube `α`. -/
private noncomputable def primeGridBox (x ε : ℝ) (N m : ℕ) (α : Fin m → Fin N) :
    Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i =>
    (Finset.Ioc ⌊x ^ gridPt ε N (α i).val⌋₊ ⌊x ^ gridPt ε N ((α i).val + 1)⌋₊).filter Nat.Prime

private lemma sum_inv_primeGridBox_eq (x ε : ℝ) (N m : ℕ) (α : Fin m → Fin N) :
    ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹ =
      ∏ i : Fin m,
        ∑ p ∈ (Finset.Ioc ⌊x ^ gridPt ε N (α i).val⌋₊ ⌊x ^ gridPt ε N ((α i).val + 1)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) := by
  have h1 : ∀ q : Fin m → ℕ, (∏ i : Fin m, (q i : ℝ))⁻¹ = ∏ i : Fin m, (1 : ℝ) / (q i : ℝ) := by
    intro q; simp [one_div, Finset.prod_inv_distrib]
  simp_rw [h1]
  unfold primeGridBox
  rw [Finset.prod_univ_sum]

private lemma tendsto_sum_inv_primeGridBox {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (N m : ℕ)
    (α : Fin m → Fin N) :
    Tendsto (fun x : ℝ => ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹)
      atTop (𝓝 (gridCubeMass ε N m α)) := by
  simp_rw [sum_inv_primeGridBox_eq]
  exact tendsto_finsetProd _ fun i _ =>
    tendsto_sum_inv_prime_rpow (gridPt_pos hε hε1 N (α i).val)
      (gridPt_mono hε1 (Nat.le_succ _))

private lemma integral_gridCube_inv_prod {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (N m : ℕ)
    (α : Fin m → Fin N) :
    ∫ t in gridCube ε N m α, (∏ i : Fin m, t i)⁻¹ = gridCubeMass ε N m α := by
  have hmeas : ∀ i : Fin m,
      ∫ s in Set.Ioc (gridPt ε N (α i).val) (gridPt ε N ((α i).val + 1)), s⁻¹ =
        Real.log (gridPt ε N ((α i).val + 1) / gridPt ε N (α i).val) := by
    intro i
    have ha := gridPt_pos hε hε1 N (α i).val
    have hab := gridPt_mono (N := N) hε1 (Nat.le_succ (α i).val)
    rw [← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]
  have hprod : ∫ t in gridCube ε N m α, (∏ i : Fin m, t i)⁻¹ =
      ∏ i : Fin m, ∫ s in Set.Ioc (gridPt ε N (α i).val) (gridPt ε N ((α i).val + 1)), s⁻¹ := by
    have hinv : ∀ t : Fin m → ℝ, (∏ i : Fin m, t i)⁻¹ = ∏ i : Fin m, (t i)⁻¹ :=
      fun t => by rw [Finset.prod_inv_distrib]
    simp_rw [hinv]
    rw [gridCube, volume_pi, Measure.restrict_pi_pi]
    exact MeasureTheory.integral_fintype_prod_eq_prod (fun _ s => s⁻¹)
  rw [hprod]
  exact Finset.prod_congr rfl fun i _ => hmeas i

private lemma gridCube_disjoint {ε : ℝ} (hε1 : ε < 1) {N m : ℕ}
    {α₁ α₂ : Fin m → Fin N} (hne : α₁ ≠ α₂) :
    Disjoint (gridCube ε N m α₁) (gridCube ε N m α₂) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  apply hne
  ext i
  have h1 := ht₁ i (Set.mem_univ i)
  have h2 := ht₂ i (Set.mem_univ i)
  by_contra hval
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have : (α₁ i).val + 1 ≤ (α₂ i).val := hlt
    linarith [h1.2, h2.1, gridPt_mono (N := N) hε1 this]
  · have : (α₂ i).val + 1 ≤ (α₁ i).val := hgt
    linarith [h2.2, h1.1, gridPt_mono (N := N) hε1 this]

private lemma primeGridBox_disjoint {ε : ℝ} (hε1 : ε < 1) {N m : ℕ}
    {α₁ α₂ : Fin m → Fin N} (hne : α₁ ≠ α₂) {x : ℝ} (hx : 1 < x) :
    Disjoint (primeGridBox x ε N m α₁) (primeGridBox x ε N m α₂) := by
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  apply hne
  ext i
  have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq₁ i)).1
  have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq₂ i)).1
  by_contra hval
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hle : ⌊x ^ gridPt ε N ((α₁ i).val + 1)⌋₊ ≤ ⌊x ^ gridPt ε N (α₂ i).val⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le (gridPt_mono hε1 hlt))
    omega
  · have hle : ⌊x ^ gridPt ε N ((α₂ i).val + 1)⌋₊ ≤ ⌊x ^ gridPt ε N (α₁ i).val⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le (gridPt_mono hε1 hgt))
    omega

private lemma mem_primeGridBox_iff_mem_gridCube {x ε : ℝ} (hx : 1 < x) (hε : 0 < ε) (hε1 : ε < 1)
    {N m : ℕ} (α : Fin m → Fin N) (q : Fin m → ℕ) (hq : ∀ i, (q i).Prime) :
    q ∈ primeGridBox x ε N m α ↔ (fun i => logBase x (q i)) ∈ gridCube ε N m α := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  simp only [primeGridBox, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Ioc,
    gridCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc]
  refine forall_congr' fun i => ?_
  have hq1 : 1 ≤ q i := (hq i).one_le
  have hqpos : (0 : ℝ) < (q i : ℝ) := Nat.cast_pos.mpr (hq i).pos
  constructor
  · rintro ⟨⟨hlo, hhi⟩, _⟩
    refine ⟨?_, ?_⟩
    · have hgt : x ^ gridPt ε N (α i).val < (q i : ℝ) := by
        have : (⌊x ^ gridPt ε N (α i).val⌋₊ : ℝ) + 1 ≤ (q i : ℝ) := by exact_mod_cast hlo
        linarith [Nat.lt_floor_add_one (x ^ gridPt ε N (α i).val)]
      unfold logBase
      rw [lt_div_iff₀ hlogx]
      calc gridPt ε N (α i).val * Real.log x
          = Real.log (x ^ gridPt ε N (α i).val) := by
            rw [Real.rpow_def_of_pos (by linarith), Real.log_exp, mul_comm]
        _ < Real.log (q i : ℝ) := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) _) hgt
    · exact (logBase_le_iff_le_rpow hx hq1).mpr
        ((Nat.cast_le.mpr hhi).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _)))
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨?_, ?_⟩, hq i⟩
    · have hlt : x ^ gridPt ε N (α i).val < (q i : ℝ) := by
        have h1 := (lt_div_iff₀ hlogx).mp hlo
        calc x ^ gridPt ε N (α i).val
            = Real.exp (gridPt ε N (α i).val * Real.log x) := by
              rw [Real.rpow_def_of_pos (by linarith), mul_comm]
          _ < Real.exp (Real.log (q i : ℝ)) := Real.exp_lt_exp.mpr h1
          _ = (q i : ℝ) := Real.exp_log hqpos
      exact Nat.floor_lt (Real.rpow_nonneg (by linarith) _) |>.mpr hlt
    · exact Nat.le_floor ((logBase_le_iff_le_rpow hx hq1).mp hhi)

private lemma biUnion_gridCube_eq {ε : ℝ} (hε1 : ε < 1) {N : ℕ} (hN : 0 < N) (m : ℕ) :
    (⋃ α : Fin m → Fin N, gridCube ε N m α) =
      Set.univ.pi (fun _ : Fin m => Set.Ioc ε 1) := by
  ext t
  simp only [Set.mem_iUnion, gridCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc]
  constructor
  · rintro ⟨α, hα⟩ i
    exact ⟨lt_of_le_of_lt (by simpa [gridPt_zero] using gridPt_mono hε1 (Nat.zero_le (α i).val)) (hα i).1,
      (hα i).2.trans (gridPt_le_one hε1 hN (α i).isLt)⟩
  · intro ht
    have hex : ∀ i : Fin m, ∃ j : Fin N,
        gridPt ε N j.val < t i ∧ t i ≤ gridPt ε N (j.val + 1) := by
      intro i
      have hstep : 0 < (1 - ε) / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
      let k : ℕ := ⌈(t i - ε) / ((1 - ε) / (N : ℝ))⌉₊ - 1
      have hpos_r : 0 < (t i - ε) / ((1 - ε) / (N : ℝ)) := div_pos (by linarith [(ht i).1]) hstep
      have hle_N : (t i - ε) / ((1 - ε) / (N : ℝ)) ≤ (N : ℝ) := by
        rw [div_le_iff₀ hstep]
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have : (N : ℝ) * ((1 - ε) / (N : ℝ)) = 1 - ε := by field_simp [hN0]
        linarith [(ht i).2]
      have hceil_pos : 1 ≤ ⌈(t i - ε) / ((1 - ε) / (N : ℝ))⌉₊ := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr hpos_r).ne'
      have hceil_le : ⌈(t i - ε) / ((1 - ε) / (N : ℝ))⌉₊ ≤ N := Nat.ceil_le.mpr hle_N
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · unfold gridPt
        have hlt_c : (k : ℝ) < (t i - ε) / ((1 - ε) / (N : ℝ)) := by
          have : k + 1 = ⌈(t i - ε) / ((1 - ε) / (N : ℝ))⌉₊ := by omega
          have := Nat.lt_ceil.mp (show k < ⌈(t i - ε) / ((1 - ε) / (N : ℝ))⌉₊ by omega)
          exact this
        have := (lt_div_iff₀ hstep).mp hlt_c; linarith
      · unfold gridPt
        have hge_c : (t i - ε) / ((1 - ε) / (N : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
          have : k + 1 = ⌈(t i - ε) / ((1 - ε) / (N : ℝ))⌉₊ := by omega
          rw [this]; exact Nat.le_ceil _
        have := (div_le_iff₀ hstep).mp hge_c; linarith
    exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩

private lemma gridCubeMass_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {N m : ℕ} (_hN : 0 < N)
    (α : Fin m → Fin N) :
    gridCubeMass ε N m α ≤ ((1 - ε) / (ε * (N : ℝ))) ^ m := by
  unfold gridCubeMass
  calc ∏ i : Fin m, Real.log (gridPt ε N ((α i).val + 1) / gridPt ε N (α i).val)
      ≤ ∏ _i : Fin m, (1 - ε) / (ε * (N : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
        · exact Real.log_nonneg ((one_le_div (gridPt_pos hε hε1 N (α i).val)).mpr
            (gridPt_mono hε1 (Nat.le_succ _)))
        · have hlo := gridPt_pos hε hε1 N (α i).val
          have hge_ε : ε ≤ gridPt ε N (α i).val := by
            simpa [gridPt_zero] using gridPt_mono hε1 (Nat.zero_le (α i).val)
          have hdiff : gridPt ε N ((α i).val + 1) - gridPt ε N (α i).val = (1 - ε) / (N : ℝ) := by
            unfold gridPt; push_cast; ring
          calc Real.log (gridPt ε N ((α i).val + 1) / gridPt ε N (α i).val)
              ≤ gridPt ε N ((α i).val + 1) / gridPt ε N (α i).val - 1 :=
                Real.log_le_sub_one_of_pos (div_pos (gridPt_pos hε hε1 N _) hlo)
            _ = ((1 - ε) / (N : ℝ)) / gridPt ε N (α i).val := by
                rw [div_sub_one hlo.ne', hdiff]
            _ ≤ ((1 - ε) / (N : ℝ)) / ε :=
                div_le_div_of_nonneg_left (div_nonneg (by linarith) (Nat.cast_nonneg _)) hε hge_ε
            _ = (1 - ε) / (ε * (N : ℝ)) := by rw [div_div, mul_comm]
    _ = ((1 - ε) / (ε * (N : ℝ))) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 3. Combinatorial boundary bound for the ordered simplex grid -/

/-- Upper bound on the number of grid indices in a thin diagonal strip. -/
private lemma card_diag_strip_le {N m : ℕ} (i : Fin m) (hi : i.val + 1 < m) :
    ((Finset.univ : Finset (Fin m → Fin N)).filter
      fun α => (α i).val ≤ (α ⟨i.val + 1, hi⟩).val ∧ (α ⟨i.val + 1, hi⟩).val ≤ (α i).val + 1).card
      ≤ 2 * N ^ (m - 1) := by
  let j : Fin m := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := fun h => by
    have : i.val = i.val + 1 := congrArg Fin.val h
    omega
  let S := (Finset.univ : Finset (Fin m → Fin N)).filter
    fun α => (α i).val ≤ (α j).val ∧ (α j).val ≤ (α i).val + 1
  let T := (Finset.univ : Finset ({k : Fin m // k ≠ j} → Fin N)) ×ˢ (Finset.range 2)
  have hcard_T : T.card = 2 * N ^ (m - 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Finset.card_range,
      mul_comm]
  rw [← hcard_T]
  refine Finset.card_le_card_of_injOn
    (fun α => (fun k => α k.val, (α j).val - (α i).val)) ?_ ?_
  · intro α hα
    have hcond : (α i).val ≤ (α j).val ∧ (α j).val ≤ (α i).val + 1 := (Finset.mem_filter.mp hα).2
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
    change (α j).val - (α i).val < 2
    omega
  · intro α₁ hα₁ α₂ hα₂ heq
    have h1 : (α₁ i).val ≤ (α₁ j).val ∧ (α₁ j).val ≤ (α₁ i).val + 1 :=
      (Finset.mem_filter.mp hα₁).2
    have h2 : (α₂ i).val ≤ (α₂ j).val ∧ (α₂ j).val ≤ (α₂ i).val + 1 :=
      (Finset.mem_filter.mp hα₂).2
    simp only [Prod.mk.injEq] at heq
    have h3 : (α₁ j).val - (α₁ i).val = (α₂ j).val - (α₂ i).val := heq.2
    have hi_eq : (α₁ i).val = (α₂ i).val :=
      congrArg Fin.val (congrFun heq.1 ⟨i, hij⟩)
    funext k
    by_cases hkj : k = j
    · rw [hkj]
      exact Fin.ext (by omega)
    · exact congrFun heq.1 ⟨k, hkj⟩

/-- Upper bound on the number of grid indices where `∑ α_i + α_{m-1}` lies in a strip of half-width `C`. -/
private lemma card_sum_strip_le {N m : ℕ} (hm : 0 < m) (L C : ℕ) :
    ((Finset.univ : Finset (Fin m → Fin N)).filter
      fun α => L ≤ (∑ i : Fin m, (α i).val) + (α ⟨m - 1, by omega⟩).val ∧
        (∑ i : Fin m, (α i).val) + (α ⟨m - 1, by omega⟩).val ≤ L + C).card
      ≤ (C + 1) * N ^ (m - 1) := by
  let j : Fin m := ⟨m - 1, by omega⟩
  let S := (Finset.univ : Finset (Fin m → Fin N)).filter
    fun α => L ≤ (∑ i : Fin m, (α i).val) + (α j).val ∧
      (∑ i : Fin m, (α i).val) + (α j).val ≤ L + C
  let T := (Finset.univ : Finset ({k : Fin m // k ≠ j} → Fin N)) ×ˢ (Finset.range (C + 1))
  have hcard_T : T.card = (C + 1) * N ^ (m - 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Finset.card_range,
      mul_comm]
  rw [← hcard_T]
  refine Finset.card_le_card_of_injOn
    (fun α => (fun k => α k.val, (∑ i : Fin m, (α i).val) + (α j).val - L)) ?_ ?_
  · intro α hα
    have hcond : L ≤ (∑ i : Fin m, (α i).val) + (α j).val ∧
        (∑ i : Fin m, (α i).val) + (α j).val ≤ L + C := (Finset.mem_filter.mp hα).2
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
    change (∑ i : Fin m, (α i).val) + (α j).val - L < C + 1
    omega
  · intro α₁ hα₁ α₂ hα₂ heq
    have h1 : L ≤ (∑ i : Fin m, (α₁ i).val) + (α₁ j).val ∧
        (∑ i : Fin m, (α₁ i).val) + (α₁ j).val ≤ L + C := (Finset.mem_filter.mp hα₁).2
    have h2 : L ≤ (∑ i : Fin m, (α₂ i).val) + (α₂ j).val ∧
        (∑ i : Fin m, (α₂ i).val) + (α₂ j).val ≤ L + C := (Finset.mem_filter.mp hα₂).2
    simp only [Prod.mk.injEq] at heq
    have h3 : (∑ i : Fin m, (α₁ i).val) + (α₁ j).val - L =
        (∑ i : Fin m, (α₂ i).val) + (α₂ j).val - L := heq.2
    have hrest : ∀ k : Fin m, k ≠ j → α₁ k = α₂ k := fun k hkj =>
      congrFun heq.1 ⟨k, hkj⟩
    have hsum_split : ∀ α : Fin m → Fin N,
        (∑ i : Fin m, (α i).val) + (α j).val =
          (∑ i ∈ Finset.univ.erase j, (α i).val) + 2 * (α j).val := by
      intro α
      rw [← Finset.add_sum_erase Finset.univ (fun i : Fin m => (α i).val) (Finset.mem_univ j)]
      ring
    have hsum_rest_eq :
        ∑ i ∈ Finset.univ.erase j, (α₁ i).val = ∑ i ∈ Finset.univ.erase j, (α₂ i).val :=
      Finset.sum_congr rfl fun i hi =>
        congrArg Fin.val (hrest i (Finset.mem_erase.mp hi).1)
    have htot_eq : (∑ i : Fin m, (α₁ i).val) + (α₁ j).val =
        (∑ i : Fin m, (α₂ i).val) + (α₂ j).val := by omega
    rw [hsum_split α₁, hsum_split α₂, hsum_rest_eq] at htot_eq
    ext k
    by_cases hkj : k = j
    · subst hkj; omega
    · exact congrArg Fin.val (hrest k hkj)

/-- A grid cube index `α` is strictly inside `orderedSimplex 1 m ∩ {t | ε ≤ t_0}`. -/
private def isGoodCube (ε : ℝ) (N m : ℕ) (α : Fin m → Fin N) : Prop :=
  (∀ (i : Fin m) (hi : i.val + 1 < m), (α i).val + 1 < (α ⟨i.val + 1, hi⟩).val) ∧
  (∀ (hm : 0 < m),
    (∑ i : Fin m, gridPt ε N ((α i).val + 1)) + gridPt ε N ((α ⟨m - 1, by omega⟩).val + 1) < 1)

/-- A grid cube index `α` is strictly outside the closure of `orderedSimplex 1 m`. -/
private def isOutCube (ε : ℝ) (N m : ℕ) (α : Fin m → Fin N) : Prop :=
  (∃ (i : Fin m) (hi : i.val + 1 < m), (α ⟨i.val + 1, hi⟩).val < (α i).val) ∨
  (∃ (hm : 0 < m),
    1 < (∑ i : Fin m, gridPt ε N (α i).val) + gridPt ε N (α ⟨m - 1, by omega⟩).val)

private lemma mem_orderedSimplex_of_isGoodCube' {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {N m : ℕ} (hm : 0 < m) {α : Fin m → Fin N} (hgood : isGoodCube ε N m α)
    {t : Fin m → ℝ} (ht : t ∈ gridCube ε N m α) :
    t ∈ orderedSimplex 1 m ∩ {y | ε ≤ simplexExtend 1 y 0} := by
  have hcoord : ∀ i : Fin m, gridPt ε N (α i).val < t i ∧ t i ≤ gridPt ε N ((α i).val + 1) :=
    fun i => ht i (Set.mem_univ i)
  have hpos_t : ∀ i : Fin m, 0 < t i :=
    fun i => lt_trans (gridPt_pos hε hε1 N (α i).val) (hcoord i).1
  have hlast_lt : t ⟨m - 1, by omega⟩ < 1 - ∑ i : Fin m, t i := by
    have hsum_le : ∑ i : Fin m, t i ≤ ∑ i : Fin m, gridPt ε N ((α i).val + 1) :=
      Finset.sum_le_sum fun i _ => (hcoord i).2
    linarith [(hcoord ⟨m - 1, by omega⟩).2, hgood.2 hm]
  have hlast_pos : 0 < 1 - ∑ i : Fin m, t i := lt_trans (hpos_t ⟨m - 1, by omega⟩) hlast_lt
  have hmono_succ : ∀ j : Fin m, simplexExtend 1 t j.castSucc < simplexExtend 1 t j.succ := by
    intro j
    rw [simplexExtend_castSucc]
    by_cases hlt : j.val + 1 < m
    · have heq : j.succ = (⟨j.val + 1, hlt⟩ : Fin m).castSucc := Fin.ext rfl
      rw [heq, simplexExtend_castSucc]
      calc t j ≤ gridPt ε N ((α j).val + 1) := (hcoord j).2
        _ ≤ gridPt ε N (α ⟨j.val + 1, hlt⟩).val := gridPt_mono hε1 (hgood.1 j hlt).le
        _ < t ⟨j.val + 1, hlt⟩ := (hcoord ⟨j.val + 1, hlt⟩).1
    · have hj_last : j = ⟨m - 1, by omega⟩ :=
        Fin.ext (by have := j.isLt; change j.val = m - 1; omega)
      have hsucc_last : j.succ = Fin.last m :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have := j.isLt; omega)
      rw [hsucc_last, simplexExtend_last, hj_last]
      exact hlast_lt
  have hpos_ext : ∀ j : Fin (m + 1), 0 < simplexExtend 1 t j := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [simplexExtend_last] using hlast_pos
    · simpa [simplexExtend_castSucc] using hpos_t i
  refine ⟨⟨hpos_ext,
    Fin.strictMono_iff_lt_succ.mpr hmono_succ⟩, ?_⟩
  have h0 : (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc := Fin.ext rfl
  change ε ≤ simplexExtend 1 t 0
  rw [h0, simplexExtend_castSucc]
  have h3 : ε ≤ gridPt ε N (α ⟨0, hm⟩).val := by
    simpa [gridPt_zero] using gridPt_mono (N := N) hε1 (Nat.zero_le (α ⟨0, hm⟩).val)
  exact h3.trans (hcoord ⟨0, hm⟩).1.le

private lemma not_mem_orderedSimplex_of_isOutCube {ε : ℝ} (hε1 : ε < 1)
    {N m : ℕ} {α : Fin m → Fin N} (hout : isOutCube ε N m α)
    {t : Fin m → ℝ} (ht : t ∈ gridCube ε N m α) :
    t ∉ orderedSimplex 1 m := by
  intro hmem
  have hcoord : ∀ i : Fin m, gridPt ε N (α i).val < t i ∧ t i ≤ gridPt ε N ((α i).val + 1) :=
    fun i => ht i (Set.mem_univ i)
  rcases hout with ⟨i, hi, hlt⟩ | ⟨hm, hgt⟩
  · have hstep : t i < t ⟨i.val + 1, hi⟩ := by
      have := hmem.2 (show i.castSucc < (⟨i.val + 1, hi⟩ : Fin m).castSucc by
        exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
      rw [simplexExtend_castSucc, simplexExtend_castSucc] at this
      exact this
    have : t ⟨i.val + 1, hi⟩ < t i :=
      calc t ⟨i.val + 1, hi⟩ ≤ gridPt ε N ((α ⟨i.val + 1, hi⟩).val + 1) := (hcoord _).2
        _ ≤ gridPt ε N (α i).val := gridPt_mono hε1 hlt
        _ < t i := (hcoord i).1
    linarith
  · have hsum_gt : ∑ i : Fin m, gridPt ε N (α i).val < ∑ i : Fin m, t i :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        fun i _ => (hcoord i).1
    have hlt_last := hmem.2 (show (⟨m - 1, by omega⟩ : Fin m).castSucc < Fin.last m by
      exact Fin.castSucc_lt_last _)
    simp only [simplexExtend_castSucc, simplexExtend_last] at hlt_last
    linarith [(hcoord ⟨m - 1, by omega⟩).1]

open scoped Classical in
/-- Combinatorial bound on the number of boundary grid cubes (neither good nor out). -/
private lemma card_bdryCubes_le {ε : ℝ} (_hε : 0 < ε) (hε1 : ε < 1) {N m : ℕ} (hN : 0 < N)
    (hm : 0 < m) :
    ((Finset.univ : Finset (Fin m → Fin N)).filter
      fun α => ¬ isGoodCube ε N m α ∧ ¬ isOutCube ε N m α).card
      ≤ (2 * m + m + 3) * N ^ (m - 1) := by
  classical
  let diag (i : Fin m) : Finset (Fin m → Fin N) :=
    if hi : i.val + 1 < m then
      (Finset.univ : Finset (Fin m → Fin N)).filter
        fun α => (α i).val ≤ (α ⟨i.val + 1, hi⟩).val ∧ (α ⟨i.val + 1, hi⟩).val ≤ (α i).val + 1
    else ∅
  let d : ℝ := (1 - ε) / (N : ℝ)
  have hd : 0 < d := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  let base : ℝ := (1 - (m + 1 : ℝ) * ε) / d
  let L : ℕ := ⌊base - (m + 1 : ℝ)⌋₊
  let sumStrip : Finset (Fin m → Fin N) :=
    (Finset.univ : Finset (Fin m → Fin N)).filter
      fun α => L ≤ (∑ i : Fin m, (α i).val) + (α ⟨m - 1, by omega⟩).val ∧
        (∑ i : Fin m, (α i).val) + (α ⟨m - 1, by omega⟩).val ≤ L + (m + 2)
  have hsub : (Finset.univ.filter fun α : Fin m → Fin N =>
      ¬ isGoodCube ε N m α ∧ ¬ isOutCube ε N m α) ⊆
      (Finset.univ.biUnion diag) ∪ sumStrip := by
    intro α hα
    obtain ⟨hng, hno⟩ := (Finset.mem_filter.mp hα).2
    simp only [isOutCube, not_or, not_exists, not_lt] at hno
    simp only [isGoodCube, not_and_or, not_forall, not_lt] at hng
    rcases hng with ⟨i, hi, hle⟩ | ⟨_, hge⟩
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      simp only [diag, dif_pos hi, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hno.1 i hi, hle⟩
    · apply Finset.mem_union_right
      have hhi_r : (∑ i : Fin m, gridPt ε N (α i).val) + gridPt ε N (α ⟨m - 1, by omega⟩).val ≤ 1 :=
        hno.2 hm
      have hl_rw : (∑ i : Fin m, gridPt ε N (α i).val) + gridPt ε N (α ⟨m - 1, by omega⟩).val =
          (m + 1 : ℝ) * ε + (((∑ i : Fin m, (α i).val) + (α ⟨m - 1, by omega⟩).val : ℕ) : ℝ) * d := by
        simp only [gridPt, d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_add, Nat.cast_sum]
        ring
      have hr_rw : (∑ i : Fin m, gridPt ε N ((α i).val + 1)) +
          gridPt ε N ((α ⟨m - 1, by omega⟩).val + 1) =
          (m + 1 : ℝ) * ε + (((∑ i : Fin m, (α i).val) + (α ⟨m - 1, by omega⟩).val : ℕ) : ℝ) * d +
            (m + 1 : ℝ) * d := by
        simp only [gridPt, d, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        ring
      set S : ℕ := (∑ i : Fin m, (α i).val) + (α ⟨m - 1, by omega⟩).val
      have hS_lo : base - (m + 1 : ℝ) ≤ (S : ℝ) := by
        rw [hr_rw] at hge
        dsimp only [base]
        rw [sub_le_iff_le_add, div_le_iff₀ hd]; linarith
      have hS_hi : (S : ℝ) ≤ base := by
        rw [hl_rw] at hhi_r
        dsimp only [base]; rw [le_div_iff₀ hd]; linarith
      simp only [sumStrip, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact (Nat.floor_mono hS_lo).trans_eq (Nat.floor_natCast S)
      · have hL_gt : base - (m + 1 : ℝ) - 1 < (L : ℝ) := by
          linarith [Nat.lt_floor_add_one (base - (m + 1 : ℝ))]
        have : (S : ℝ) < (L : ℝ) + (m + 2 : ℝ) := by linarith
        have hnat : S < L + (m + 2) := by exact_mod_cast this
        omega
  calc (Finset.univ.filter fun α : Fin m → Fin N =>
          ¬ isGoodCube ε N m α ∧ ¬ isOutCube ε N m α).card
      ≤ ((Finset.univ.biUnion diag) ∪ sumStrip).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion diag).card + sumStrip.card := Finset.card_union_le _ _
    _ ≤ (∑ i : Fin m, (diag i).card) + sumStrip.card :=
        Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (∑ _i : Fin m, 2 * N ^ (m - 1)) + (m + 3) * N ^ (m - 1) := by
        refine Nat.add_le_add (Finset.sum_le_sum fun i _ => ?_) (card_sum_strip_le hm L (m + 2))
        dsimp only [diag]
        split_ifs with hi
        · exact card_diag_strip_le i hi
        · simp
    _ = (2 * m + m + 3) * N ^ (m - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma strictMono_fin_of_consecutive {β : Type*} [Preorder β] {m : ℕ} (f : Fin m → β)
    (h : ∀ (i : Fin m) (hi : i.val + 1 < m), f i < f ⟨i.val + 1, hi⟩) : StrictMono f := by
  cases m with
  | zero => exact fun i => i.elim0
  | succ k => exact Fin.strictMono_iff_lt_succ.mpr fun i => h i.castSucc (Nat.succ_lt_succ i.isLt)

/-- Key Riemann-sum theorem for prime reciprocal sums over the ordered simplex. -/
theorem tendsto_prime_simplex_inv_sum {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {m : ℕ} (hm : 0 < m)
    {g : (Fin m → ℝ) → ℝ} (hg : Continuous g) :
    Tendsto (fun x : ℝ =>
      ∑ q ∈ (Fintype.piFinset fun _ : Fin m => (Finset.Ioc ⌊x ^ ε⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
          (fun q : Fin m → ℕ => StrictMono q ∧
            (∏ i : Fin m, (q i : ℝ)) * (q ⟨m - 1, by omega⟩ : ℝ) < x / 2),
        g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹)
      atTop
      (𝓝 (∫ t in orderedSimplex 1 m ∩ {y | ε ≤ simplexExtend 1 y 0},
        g t / ∏ i : Fin m, t i)) := by
  classical
  let K : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m => Set.Icc ε 1)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hg.continuousOn
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by linarith [le_max_right M₀ 0]
  have hM_bd : ∀ t ∈ K, |g t| ≤ M := fun t ht => by
    have := hM₀ t ht; rw [Real.norm_eq_abs] at this; linarith [le_max_left M₀ 0]
  have huc : UniformContinuousOn g K := hK_compact.uniformContinuousOn_of_continuous hg.continuousOn
  let D : Set (Fin m → ℝ) := orderedSimplex 1 m ∩ {y | ε ≤ simplexExtend 1 y 0}
  have hD_meas : MeasurableSet D :=
    (isOpen_orderedSimplex 1 m).measurableSet.inter
      (isClosed_le continuous_const ((continuous_apply 0).comp (continuous_simplexExtend 1 m))).measurableSet
  have hD_sub_K : D ⊆ K := by
    intro t ht i _
    have h0 : ε ≤ t ⟨0, hm⟩ := by
      have h : ε ≤ simplexExtend 1 t 0 := ht.2
      have h0eq : (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc := Fin.ext rfl
      rw [h0eq, simplexExtend_castSucc] at h; exact h
    have hle_t : t ⟨0, hm⟩ ≤ t i := by
      rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0i | h0i
      · have : (⟨0, hm⟩ : Fin m) = i := Fin.ext h0i; rw [this]
      · have := ht.1.2 (show (⟨0, hm⟩ : Fin m).castSucc < i.castSucc from Fin.mk_lt_mk.mpr h0i)
        rw [simplexExtend_castSucc, simplexExtend_castSucc] at this
        exact this.le
    have hsum_eq : ∑ j : Fin (m + 1), simplexExtend 1 t j = 1 := sum_simplexExtend 1 t
    have hle1 : t i ≤ 1 := by
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ simplexExtend 1 t j := fun j _ => (ht.1.1 j).le
      have := Finset.single_le_sum hnn (Finset.mem_univ i.castSucc)
      simpa [simplexExtend_castSucc, hsum_eq] using this
    exact ⟨h0.trans hle_t, hle1⟩
  have hI_int : IntegrableOn (fun t : Fin m → ℝ => g t / ∏ i : Fin m, t i) D volume := by
    refine IntegrableOn.mono_set ?_ hD_sub_K
    have hcont_K : ContinuousOn (fun t : Fin m → ℝ => g t / ∏ i : Fin m, t i) K :=
      hg.continuousOn.div (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn
        fun t ht => ne_of_gt (Finset.prod_pos fun i _ => lt_of_lt_of_le hε (ht i (Set.mem_univ i)).1)
    exact hcont_K.integrableOn_compact hK_compact
  have hcube_sub_K : ∀ {N : ℕ} (hN : 0 < N) (α : Fin m → Fin N), gridCube ε N m α ⊆ K := by
    intro N hN α t ht i _
    have h := ht i (Set.mem_univ i)
    have h0 : ε ≤ gridPt ε N (α i).val := by
      simpa [gridPt_zero] using gridPt_mono (N := N) hε1 (Nat.zero_le (α i).val)
    exact ⟨h0.trans h.1.le,
      h.2.trans (gridPt_le_one hε1 hN (α i).isLt)⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose uniform continuity radius `ρ`
  have hvol_K : (∫ t in Set.univ.pi (fun _ : Fin m => Set.Ioc ε 1), (∏ i : Fin m, t i)⁻¹) =
      (Real.log (1 / ε)) ^ m := by
    have hprod : ∫ t in Set.univ.pi (fun _ : Fin m => Set.Ioc ε 1), (∏ i : Fin m, t i)⁻¹ =
        ∏ _i : Fin m, ∫ s in Set.Ioc ε 1, s⁻¹ := by
      have hinv : ∀ t : Fin m → ℝ, (∏ i : Fin m, t i)⁻¹ = ∏ i : Fin m, (t i)⁻¹ :=
        fun t => by rw [Finset.prod_inv_distrib]
      simp_rw [hinv]
      rw [volume_pi, Measure.restrict_pi_pi]
      exact MeasureTheory.integral_fintype_prod_eq_prod (fun _ s => s⁻¹)
    rw [hprod]
    have h1 : ∫ s in Set.Ioc ε 1, s⁻¹ = Real.log (1 / ε) := by
      rw [← intervalIntegral.integral_of_le hε1.le, integral_inv_of_pos hε zero_lt_one]
    simp [h1]
  let W : ℝ := (Real.log (1 / ε)) ^ m + 1
  have hW_pos : 0 < W := by
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1.le)
    positivity
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp huc (η / (8 * W)) (div_pos hη (by positivity))
  -- Choose grid size N large enough so step < ρ and boundary mass < η / (8 * M)
  let C_bdry : ℝ := ((2 * m + m + 3 : ℕ) : ℝ) * ((1 - ε) / ε) ^ m
  obtain ⟨N, hN_gt1, hN_gt2⟩ : ∃ N : ℕ, 0 < N ∧
      (1 - ε) / (N : ℝ) < ρ ∧
      C_bdry / (N : ℝ) < η / (8 * M) := by
    let B : ℝ := max ((1 - ε) / ρ) (C_bdry / (η / (8 * M))) + 1
    let N : ℕ := ⌈B⌉₊ + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_ge : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast Nat.le_succ _)
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    refine ⟨N, hN_pos, ?_, ?_⟩
    · rw [div_lt_iff₀ hN_pos_r]
      have hB : max ((1 - ε) / ρ) (C_bdry / (η / (8 * M))) + 1 ≤ (N : ℝ) := hN_ge
      have : (1 - ε) / ρ < (N : ℝ) := by
        linarith [le_max_left ((1 - ε) / ρ) (C_bdry / (η / (8 * M)))]
      exact ((div_lt_iff₀ hρ_pos).mp this).trans_eq (mul_comm _ _)
    · rw [div_lt_iff₀ hN_pos_r]
      have hB : max ((1 - ε) / ρ) (C_bdry / (η / (8 * M))) + 1 ≤ (N : ℝ) := hN_ge
      have : C_bdry / (η / (8 * M)) < (N : ℝ) := by
        linarith [le_max_right ((1 - ε) / ρ) (C_bdry / (η / (8 * M)))]
      exact ((div_lt_iff₀ (div_pos hη (by positivity))).mp this).trans_eq (mul_comm _ _)
  let goodCubes : Finset (Fin m → Fin N) := Finset.univ.filter (isGoodCube ε N m)
  let outCubes : Finset (Fin m → Fin N) := Finset.univ.filter (isOutCube ε N m)
  let bdryCubes : Finset (Fin m → Fin N) :=
    Finset.univ.filter fun α => ¬ isGoodCube ε N m α ∧ ¬ isOutCube ε N m α
  -- Pick representative point in each cube
  let rep (α : Fin m → Fin N) : Fin m → ℝ := fun i => gridPt ε N ((α i).val + 1)
  have hrep_mem : ∀ α : Fin m → Fin N, rep α ∈ gridCube ε N m α := fun α i _ =>
    ⟨gridPt_strictMono hε1 hN_gt1 (Nat.lt_succ_self _), le_rfl⟩
  have hosc : ∀ (α : Fin m → Fin N) (t : Fin m → ℝ), t ∈ gridCube ε N m α →
      |g t - g (rep α)| ≤ η / (8 * W) := by
    intro α t ht
    have hdist : dist t (rep α) < ρ := by
      rw [dist_pi_lt_iff hρ_pos]
      intro i
      have hti := ht i (Set.mem_univ i)
      rw [Real.dist_eq, abs_lt]
      have hdiff : gridPt ε N ((α i).val + 1) - gridPt ε N (α i).val = (1 - ε) / (N : ℝ) := by
        unfold gridPt; push_cast; ring
      constructor <;> linarith [hti.1, hti.2, hN_gt2.1]
    exact (hρ t (hcube_sub_K hN_gt1 α ht) (rep α) (hcube_sub_K hN_gt1 α (hrep_mem α)) hdist).le
  -- Sum of cube masses
  have hsum_mass_eq : ∑ α : Fin m → Fin N, gridCubeMass ε N m α = (Real.log (1 / ε)) ^ m := by
    rw [← hvol_K, ← biUnion_gridCube_eq hε1 hN_gt1 m]
    have heq_bi : (⋃ α : Fin m → Fin N, gridCube ε N m α) =
        ⋃ α ∈ (Finset.univ : Finset (Fin m → Fin N)), gridCube ε N m α := by simp
    rw [heq_bi, MeasureTheory.integral_biUnion_finset]
    · exact Finset.sum_congr rfl fun α _ => (integral_gridCube_inv_prod hε hε1 N m α).symm
    · intro α _; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    · intro α₁ _ α₂ _ hne; exact gridCube_disjoint hε1 hne
    · intro α _
      have hcont : ContinuousOn (fun t : Fin m → ℝ => (∏ i : Fin m, t i)⁻¹) K :=
        (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn.inv₀
          fun t ht => ne_of_gt (Finset.prod_pos fun i _ => lt_of_lt_of_le hε (ht i (Set.mem_univ i)).1)
      exact (hcont.integrableOn_compact hK_compact).mono_set (hcube_sub_K hN_gt1 α)
  have hbdry_mass : ∑ α ∈ bdryCubes, gridCubeMass ε N m α < η / (8 * M) := by
    have hcard := card_bdryCubes_le hε hε1 hN_gt1 hm
    calc ∑ α ∈ bdryCubes, gridCubeMass ε N m α
        ≤ ∑ _α ∈ bdryCubes, ((1 - ε) / (ε * (N : ℝ))) ^ m :=
          Finset.sum_le_sum fun α _ => gridCubeMass_le hε hε1 hN_gt1 α
      _ = (bdryCubes.card : ℝ) * ((1 - ε) / (ε * (N : ℝ))) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * m + m + 3) * N ^ (m - 1) : ℕ) : ℝ) * ((1 - ε) / (ε * (N : ℝ))) ^ m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = C_bdry / (N : ℝ) := by
          dsimp only [C_bdry]
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_gt1.ne'
          have hpow : ((1 - ε) / (ε * (N : ℝ))) ^ m = ((1 - ε) / ε) ^ m / (N : ℝ) ^ m := by
            rw [div_pow, div_pow, mul_pow, div_div]
          have hNpow : (N : ℝ) ^ m = (N : ℝ) ^ (m - 1) * (N : ℝ) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          rw [Nat.cast_mul, Nat.cast_pow, hpow, hNpow]
          field_simp [hN0]
      _ < η / (8 * M) := hN_gt2.2
  -- Compare integral to good-cube Riemann sum
  let riemannSum : ℝ := ∑ α ∈ goodCubes, g (rep α) * gridCubeMass ε N m α
  have hI_err : |(∫ t in D, g t / ∏ i : Fin m, t i) - riemannSum| < η / 4 := by
    let U : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m => Set.Ioc ε 1
    have hD_ae : D =ᵐ[volume] (D ∩ U : Set (Fin m → ℝ)) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨?_, ?_⟩
      · have hsub : D \ (D ∩ U) ⊆ ⋃ i : Fin m, {t : Fin m → ℝ | t i = ε} := by
          intro t ⟨htD, hnot⟩
          have htK := hD_sub_K htD
          by_contra hnone
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnone
          exact hnot ⟨htD, fun i _ => ⟨lt_of_le_of_ne (htK i (Set.mem_univ i)).1 (Ne.symm (hnone i)),
            (htK i (Set.mem_univ i)).2⟩⟩
        refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
        rw [volume_pi]
        exact Measure.pi_hyperplane (α := fun _ : Fin m => ℝ) (fun _ => volume) i ε
      · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]
    have hI_rw : ∫ t in D, g t / ∏ i : Fin m, t i =
        ∑ α : Fin m → Fin N, ∫ t in D ∩ gridCube ε N m α, g t / ∏ i : Fin m, t i := by
      rw [MeasureTheory.setIntegral_congr_set hD_ae]
      dsimp only [U]
      rw [← biUnion_gridCube_eq hε1 hN_gt1 m]
      have heq_bi : D ∩ (⋃ α : Fin m → Fin N, gridCube ε N m α) =
          ⋃ α ∈ (Finset.univ : Finset (Fin m → Fin N)), (D ∩ gridCube ε N m α) := by
        ext t; simp
      rw [heq_bi, MeasureTheory.integral_biUnion_finset]
      · intro α _; exact hD_meas.inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
      · intro α₁ _ α₂ _ hne
        exact (gridCube_disjoint hε1 hne).mono Set.inter_subset_right Set.inter_subset_right
      · intro α _
        exact hI_int.mono_set Set.inter_subset_left
    have hpart : (Finset.univ : Finset (Fin m → Fin N)) = goodCubes ∪ (outCubes ∪ bdryCubes) := by
      ext α; simp only [Finset.mem_univ, Finset.mem_union, goodCubes, outCubes, bdryCubes,
        Finset.mem_filter, true_and, true_iff]; tauto
    have hdisj1 : Disjoint goodCubes (outCubes ∪ bdryCubes) := by
      rw [Finset.disjoint_left]; intro α h1 h2
      have hg1 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with ho | hb
      · have ho1 := (Finset.mem_filter.mp ho).2
        rcases ho1 with ⟨i, hi, hlt⟩ | ⟨_, hgt⟩
        · linarith [hg1.1 i hi]
        · have hsum_le : ∑ i : Fin m, gridPt ε N (α i).val ≤
              ∑ i : Fin m, gridPt ε N ((α i).val + 1) :=
            Finset.sum_le_sum fun i _ => gridPt_mono hε1 (Nat.le_succ _)
          linarith [hg1.2 hm, gridPt_mono (N := N) hε1 (Nat.le_succ (α ⟨m - 1, by omega⟩).val)]
      · exact (Finset.mem_filter.mp hb).2.1 hg1
    have hdisj2 : Disjoint outCubes bdryCubes := by
      rw [Finset.disjoint_left]; intro α h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
    rw [hI_rw, hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hgood_eq : ∀ α ∈ goodCubes, D ∩ gridCube ε N m α = gridCube ε N m α := fun α hα =>
      Set.inter_eq_right.mpr fun t ht =>
        mem_orderedSimplex_of_isGoodCube' hε hε1 hm (Finset.mem_filter.mp hα).2 ht
    have hout_eq : ∀ α ∈ outCubes, D ∩ gridCube ε N m α = ∅ := fun α hα =>
      Set.eq_empty_of_forall_notMem fun t ⟨htD, htc⟩ =>
        not_mem_orderedSimplex_of_isOutCube hε1 (Finset.mem_filter.mp hα).2 htc htD.1
    have hout_zero : ∑ α ∈ outCubes, ∫ t in D ∩ gridCube ε N m α, g t / ∏ i : Fin m, t i = 0 :=
      Finset.sum_eq_zero fun α hα => by rw [hout_eq α hα, MeasureTheory.setIntegral_empty]
    rw [hout_zero, zero_add]
    have hgood_err : |∑ α ∈ goodCubes, (∫ t in gridCube ε N m α, g t / ∏ i : Fin m, t i) -
        riemannSum| ≤ η / 8 := by
      rw [show (∑ α ∈ goodCubes, ∫ t in gridCube ε N m α, g t / ∏ i : Fin m, t i) - riemannSum =
          ∑ α ∈ goodCubes, ∫ t in gridCube ε N m α, (g t - g (rep α)) * (∏ i : Fin m, t i)⁻¹ by
        dsimp only [riemannSum]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hinv_int : IntegrableOn (fun t : Fin m → ℝ => (∏ i : Fin m, t i)⁻¹)
            (gridCube ε N m α) volume :=
          ((continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn.inv₀
            fun t ht => ne_of_gt (Finset.prod_pos fun i _ =>
              lt_of_lt_of_le hε (ht i (Set.mem_univ i)).1)).integrableOn_compact hK_compact
            |>.mono_set (hcube_sub_K hN_gt1 α)
        have hgt_int : IntegrableOn (fun t : Fin m → ℝ => g t / ∏ i : Fin m, t i)
            (gridCube ε N m α) volume :=
          (hg.continuousOn.div (continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn
            fun t ht => ne_of_gt (Finset.prod_pos fun i _ =>
              lt_of_lt_of_le hε (ht i (Set.mem_univ i)).1)).integrableOn_compact hK_compact
            |>.mono_set (hcube_sub_K hN_gt1 α)
        rw [← integral_gridCube_inv_prod hε hε1 N m α, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_sub hgt_int (hinv_int.const_mul _)]
        refine MeasureTheory.setIntegral_congr_fun
          (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun t _ => by ring]
      calc |∑ α ∈ goodCubes, ∫ t in gridCube ε N m α, (g t - g (rep α)) * (∏ i : Fin m, t i)⁻¹|
          ≤ ∑ α ∈ goodCubes, |∫ t in gridCube ε N m α, (g t - g (rep α)) * (∏ i : Fin m, t i)⁻¹| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α ∈ goodCubes, (η / (8 * W)) * gridCubeMass ε N m α := by
            refine Finset.sum_le_sum fun α _ => ?_
            have hinv_int : IntegrableOn (fun t : Fin m → ℝ => (∏ i : Fin m, t i)⁻¹)
                (gridCube ε N m α) volume :=
              ((continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn.inv₀
                fun t ht => ne_of_gt (Finset.prod_pos fun i _ =>
                  lt_of_lt_of_le hε (ht i (Set.mem_univ i)).1)).integrableOn_compact hK_compact
                |>.mono_set (hcube_sub_K hN_gt1 α)
            rw [← integral_gridCube_inv_prod hε hε1 N m α, ← MeasureTheory.integral_const_mul]
            exact (MeasureTheory.norm_integral_le_integral_norm _).trans <|
              MeasureTheory.setIntegral_mono_on
                (((hg.sub continuous_const).continuousOn.mul
                  ((continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn.inv₀
                    fun t ht => ne_of_gt (Finset.prod_pos fun i _ =>
                      lt_of_lt_of_le hε (ht i (Set.mem_univ i)).1))).integrableOn_compact hK_compact
                  |>.mono_set (hcube_sub_K hN_gt1 α) |>.norm)
                (hinv_int.const_mul _)
                (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun t ht => by
                  have hnn : 0 ≤ (∏ i : Fin m, t i)⁻¹ := inv_nonneg.mpr
                    (Finset.prod_nonneg fun i _ => (lt_of_lt_of_le hε (hcube_sub_K hN_gt1 α ht i (Set.mem_univ i)).1).le)
                  change |(g t - g (rep α)) * (∏ i : Fin m, t i)⁻¹| ≤
                    η / (8 * W) * (∏ i : Fin m, t i)⁻¹
                  rw [abs_mul, abs_of_nonneg hnn]
                  exact mul_le_mul_of_nonneg_right (hosc α t ht) hnn
        _ = (η / (8 * W)) * ∑ α ∈ goodCubes, gridCubeMass ε N m α := (Finset.mul_sum _ _ _).symm
        _ ≤ (η / (8 * W)) * W := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hη.le (by positivity))
            have := Finset.sum_le_univ_sum_of_nonneg (s := goodCubes) (f := gridCubeMass ε N m)
              fun α => Finset.prod_nonneg fun i _ => Real.log_nonneg
                ((one_le_div (gridPt_pos hε hε1 N _)).mpr (gridPt_mono hε1 (Nat.le_succ _)))
            linarith [hsum_mass_eq]
        _ = η / 8 := by field_simp [hW_pos.ne']
    have hbdry_err : |∑ α ∈ bdryCubes, ∫ t in D ∩ gridCube ε N m α, g t / ∏ i : Fin m, t i| < η / 8 := by
      calc |∑ α ∈ bdryCubes, ∫ t in D ∩ gridCube ε N m α, g t / ∏ i : Fin m, t i|
          ≤ ∑ α ∈ bdryCubes, |∫ t in D ∩ gridCube ε N m α, g t / ∏ i : Fin m, t i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α ∈ bdryCubes, M * gridCubeMass ε N m α := by
            refine Finset.sum_le_sum fun α _ => ?_
            have hinv_int : IntegrableOn (fun t : Fin m → ℝ => (∏ i : Fin m, t i)⁻¹)
                (gridCube ε N m α) volume :=
              ((continuous_finsetProd _ fun i _ => continuous_apply i).continuousOn.inv₀
                fun t ht => ne_of_gt (Finset.prod_pos fun i _ =>
                  lt_of_lt_of_le hε (ht i (Set.mem_univ i)).1)).integrableOn_compact hK_compact
                |>.mono_set (hcube_sub_K hN_gt1 α)
            have hnn_int : 0 ≤ ∫ t in gridCube ε N m α, (∏ i : Fin m, t i)⁻¹ :=
              MeasureTheory.setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
                fun t ht => inv_nonneg.mpr (Finset.prod_nonneg fun i _ =>
                  (lt_of_lt_of_le hε (hcube_sub_K hN_gt1 α ht i (Set.mem_univ i)).1).le)
            calc |∫ t in D ∩ gridCube ε N m α, g t / ∏ i : Fin m, t i|
                ≤ ∫ t in D ∩ gridCube ε N m α, ‖g t / ∏ i : Fin m, t i‖ := by
                  rw [← Real.norm_eq_abs]
                  exact MeasureTheory.norm_integral_le_integral_norm _
              _ ≤ ∫ t in D ∩ gridCube ε N m α, M * (∏ i : Fin m, t i)⁻¹ :=
                  MeasureTheory.setIntegral_mono_on ((hI_int.mono_set Set.inter_subset_left).norm)
                    ((hinv_int.mono_set Set.inter_subset_right).const_mul M)
                    (hD_meas.inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)) fun t ht => by
                      have hnn : 0 ≤ (∏ i : Fin m, t i)⁻¹ := inv_nonneg.mpr
                        (Finset.prod_nonneg fun i _ =>
                          (lt_of_lt_of_le hε (hcube_sub_K hN_gt1 α ht.2 i (Set.mem_univ i)).1).le)
                      rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_of_nonneg hnn]
                      exact mul_le_mul_of_nonneg_right (hM_bd t (hcube_sub_K hN_gt1 α ht.2)) hnn
              _ ≤ ∫ t in gridCube ε N m α, M * (∏ i : Fin m, t i)⁻¹ :=
                  MeasureTheory.setIntegral_mono_set (hinv_int.const_mul M)
                    (Filter.eventually_of_mem (self_mem_ae_restrict (MeasurableSet.univ_pi fun _ => measurableSet_Ioc))
                      fun t ht => mul_nonneg hM_pos.le (inv_nonneg.mpr (Finset.prod_nonneg fun i _ =>
                        (lt_of_lt_of_le hε (hcube_sub_K hN_gt1 α ht i (Set.mem_univ i)).1).le)))
                    Set.inter_subset_right.eventuallySubset
              _ = M * gridCubeMass ε N m α := by
                  rw [MeasureTheory.integral_const_mul, integral_gridCube_inv_prod hε hε1 N m α]
        _ = M * ∑ α ∈ bdryCubes, gridCubeMass ε N m α := (Finset.mul_sum _ _ _).symm
        _ < M * (η / (8 * M)) := mul_lt_mul_of_pos_left hbdry_mass hM_pos
        _ = η / 8 := by field_simp [hM_pos.ne']
    have hgood_sum_eq : ∑ α ∈ goodCubes, ∫ t in D ∩ gridCube ε N m α, g t / ∏ i : Fin m, t i =
        ∑ α ∈ goodCubes, ∫ t in gridCube ε N m α, g t / ∏ i : Fin m, t i :=
      Finset.sum_congr rfl fun α hα => by rw [hgood_eq α hα]
    rw [hgood_sum_eq]
    have := abs_add_le
      ((∑ α ∈ goodCubes, ∫ t in gridCube ε N m α, g t / ∏ i : Fin m, t i) - riemannSum)
      (∑ α ∈ bdryCubes, ∫ t in D ∩ gridCube ε N m α, g t / ∏ i : Fin m, t i)
    rw [add_sub_right_comm]
    linarith
  -- Now compare the prime sum to `riemannSum` as `x → ∞`
  have hmass_conv : ∀ α : Fin m → Fin N,
      Tendsto (fun x : ℝ => ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹)
        atTop (𝓝 (gridCubeMass ε N m α)) :=
    tendsto_sum_inv_primeGridBox hε hε1 N m
  have hsum_good_conv : Tendsto (fun x : ℝ =>
      ∑ α ∈ goodCubes, g (rep α) * ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹)
      atTop (𝓝 riemannSum) :=
    tendsto_finsetSum goodCubes fun α _ => (hmass_conv α).const_mul (g (rep α))
  have hsum_all_conv : Tendsto (fun x : ℝ =>
      ∑ α : Fin m → Fin N, ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹)
      atTop (𝓝 ((Real.log (1 / ε)) ^ m)) := by
    rw [← hsum_mass_eq]
    exact tendsto_finsetSum Finset.univ fun α _ => hmass_conv α
  have hsum_bdry_conv : Tendsto (fun x : ℝ =>
      ∑ α ∈ bdryCubes, ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹)
      atTop (𝓝 (∑ α ∈ bdryCubes, gridCubeMass ε N m α)) :=
    tendsto_finsetSum bdryCubes fun α _ => hmass_conv α
  have h1 := Metric.tendsto_atTop.mp hsum_good_conv (η / 4) (by linarith)
  have h2 := Metric.tendsto_atTop.mp hsum_all_conv 1 one_pos
  have h3 := Metric.tendsto_atTop.mp hsum_bdry_conv (η / (8 * M) - ∑ α ∈ bdryCubes, gridCubeMass ε N m α)
    (sub_pos.mpr hbdry_mass)
  have hlog_ge : ∀ᶠ x : ℝ in atTop,
      1 < x ∧ Real.log 2 / Real.log x <
        1 - (∑ α ∈ goodCubes, 0) := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    exact ⟨by linarith, by
      simp only [Finset.sum_const_zero, sub_zero]
      exact (div_lt_one (Real.log_pos (by linarith))).mpr (Real.log_lt_log (by norm_num) hx)⟩
  -- Explicit margin for good cubes: `x / 2` condition holds eventually for every good cube!
  have hgood_margin : ∀ᶠ x : ℝ in atTop, ∀ α ∈ goodCubes,
      ∀ q ∈ primeGridBox x ε N m α,
        StrictMono q ∧ (∏ i : Fin m, (q i : ℝ)) * (q ⟨m - 1, by omega⟩ : ℝ) < x / 2 := by
    have hfin : ∀ α ∈ goodCubes, ∀ᶠ x : ℝ in atTop,
        ∀ q ∈ primeGridBox x ε N m α,
          StrictMono q ∧ (∏ i : Fin m, (q i : ℝ)) * (q ⟨m - 1, by omega⟩ : ℝ) < x / 2 := by
      intro α hα
      have hgα := (Finset.mem_filter.mp hα).2
      let gap : ℝ := 1 - ((∑ i : Fin m, gridPt ε N ((α i).val + 1)) +
        gridPt ε N ((α ⟨m - 1, by omega⟩).val + 1))
      have hgap_pos : 0 < gap := sub_pos.mpr (hgα.2 hm)
      filter_upwards [eventually_gt_atTop (max 1 (Real.exp (Real.log 2 / gap)))] with x hx q hq
      have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxpos : 0 < x := by linarith
      have hqP : ∀ i, (q i).Prime := fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq i)).2
      have hq_cube := (mem_primeGridBox_iff_mem_gridCube hx1 hε hε1 α q hqP).mp hq
      refine ⟨?_, ?_⟩
      · refine strictMono_fin_of_consecutive q fun i hi => ?_
        set j : Fin m := ⟨i.val + 1, hi⟩ with hj
        have h1 : (q i : ℝ) ≤ x ^ gridPt ε N ((α i).val + 1) :=
          (logBase_le_iff_le_rpow hx1 (hqP _).one_le).mp (hq_cube i (Set.mem_univ _)).2
        have h2 : x ^ gridPt ε N (α j).val < (q j : ℝ) := by
          have := (lt_div_iff₀ (Real.log_pos hx1)).mp (hq_cube j (Set.mem_univ _)).1
          calc x ^ gridPt ε N (α j).val
              = Real.exp (gridPt ε N (α j).val * Real.log x) := by
                rw [Real.rpow_def_of_pos hxpos, mul_comm]
            _ < Real.exp (Real.log (q j : ℝ)) := Real.exp_lt_exp.mpr this
            _ = (q j : ℝ) := Real.exp_log (Nat.cast_pos.mpr (hqP _).pos)
        have hle_exp : gridPt ε N ((α i).val + 1) ≤ gridPt ε N (α j).val :=
          gridPt_mono hε1 (hgα.1 i hi).le
        exact_mod_cast (h1.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hle_exp)).trans_lt h2
      · have hprod_le : (∏ i : Fin m, (q i : ℝ)) * (q ⟨m - 1, by omega⟩ : ℝ) ≤ x ^ (1 - gap) := by
          have h1 : ∀ i : Fin m, (q i : ℝ) ≤ x ^ gridPt ε N ((α i).val + 1) :=
            fun i => (logBase_le_iff_le_rpow hx1 (hqP i).one_le).mp (hq_cube i (Set.mem_univ i)).2
          calc (∏ i : Fin m, (q i : ℝ)) * (q ⟨m - 1, by omega⟩ : ℝ)
              ≤ (∏ i : Fin m, x ^ gridPt ε N ((α i).val + 1)) *
                  x ^ gridPt ε N ((α ⟨m - 1, by omega⟩).val + 1) :=
                mul_le_mul (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => h1 i)
                  (h1 _) (Nat.cast_nonneg _)
                  (Finset.prod_nonneg fun i _ => Real.rpow_nonneg hxpos.le _)
            _ = x ^ ((∑ i : Fin m, gridPt ε N ((α i).val + 1)) +
                  gridPt ε N ((α ⟨m - 1, by omega⟩).val + 1)) := by
                rw [← Real.rpow_sum_of_pos hxpos, ← Real.rpow_add hxpos]
            _ = x ^ (1 - gap) := by congr 1; dsimp only [gap]; ring
        have hlt_gap : x ^ (1 - gap) < x / 2 := by
          have hlog_gt : Real.log 2 / gap < Real.log x := by
            have := Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_right _ _) hx)
            simpa [Real.log_exp] using this
          have hmul : Real.log 2 < gap * Real.log x :=
            ((div_lt_iff₀ hgap_pos).mp hlog_gt).trans_eq (mul_comm _ _)
          have hexp : Real.exp ((1 - gap) * Real.log x) < Real.exp (Real.log x - Real.log 2) :=
            Real.exp_lt_exp.mpr (by linarith)
          rw [mul_comm, ← Real.rpow_def_of_pos hxpos, Real.exp_sub, Real.exp_log hxpos,
            Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
          exact hexp
        exact hprod_le.trans_lt hlt_gap
    rw [Filter.eventually_all_finset]
    exact hfin
  obtain ⟨X₁, hX₁⟩ := h1
  obtain ⟨X₂, hX₂⟩ := h2
  obtain ⟨X₃, hX₃⟩ := h3
  obtain ⟨X₄, hX₄⟩ := eventually_atTop.mp hgood_margin
  refine ⟨max (max (max X₁ X₂) (max X₃ X₄)) 2, fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hx2 : X₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hx3 : X₃ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
  have hx4 : X₄ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
  have hx_gt1 : 1 < x := by linarith [(le_max_right _ _).trans hx]
  have hx_pos : 0 < x := by linarith
  let S_all : Finset (Fin m → ℕ) :=
    Fintype.piFinset fun _ : Fin m => (Finset.Ioc ⌊x ^ ε⌋₊ ⌊x⌋₊).filter Nat.Prime
  let pred : (Fin m → ℕ) → Prop :=
    fun q => StrictMono q ∧ (∏ i : Fin m, (q i : ℝ)) * (q ⟨m - 1, by omega⟩ : ℝ) < x / 2
  have hS_part : S_all = Finset.univ.biUnion (primeGridBox x ε N m) := by
    ext q
    simp only [S_all, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · intro hq
      have ht : (fun i => logBase x (q i)) ∈ Set.univ.pi (fun _ : Fin m => Set.Ioc ε 1) := by
        intro i _
        have ⟨hIoc, hp⟩ := hq i
        have hlo := (Finset.mem_Ioc.mp hIoc).1
        have hhi := (Finset.mem_Ioc.mp hIoc).2
        have hgt : x ^ ε < (q i : ℝ) := by
          have : (⌊x ^ ε⌋₊ : ℝ) + 1 ≤ (q i : ℝ) := by exact_mod_cast hlo
          linarith [Nat.lt_floor_add_one (x ^ ε)]
        refine ⟨?_, (logBase_le_iff_le_rpow hx_gt1 hp.one_le).mpr (by
          rw [Real.rpow_one]
          exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le hx_pos.le))⟩
        unfold logBase; rw [lt_div_iff₀ (Real.log_pos hx_gt1)]
        calc ε * Real.log x = Real.log (x ^ ε) := by
              rw [Real.rpow_def_of_pos hx_pos, Real.log_exp, mul_comm]
          _ < Real.log (q i : ℝ) := Real.log_lt_log (Real.rpow_pos_of_pos hx_pos ε) hgt
      rw [← biUnion_gridCube_eq hε1 hN_gt1 m] at ht
      obtain ⟨α, hα⟩ := Set.mem_iUnion.mp ht
      exact ⟨α, (mem_primeGridBox_iff_mem_gridCube hx_gt1 hε hε1 α q (fun i => (hq i).2)).mpr hα⟩
    · rintro ⟨α, hα⟩ i
      have hp : (q i).Prime := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hα i)).2
      have hcube := (mem_primeGridBox_iff_mem_gridCube hx_gt1 hε hε1 α q
        (fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hα j)).2)).mp hα
      have ht := hcube i (Set.mem_univ i)
      refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩
      · have hgt : x ^ ε < (q i : ℝ) := by
          have hge : ε ≤ gridPt ε N (α i).val := by
            simpa [gridPt_zero] using gridPt_mono hε1 (Nat.zero_le (α i).val)
          have h1 : ε * Real.log x < Real.log (q i : ℝ) :=
            (lt_div_iff₀ (Real.log_pos hx_gt1)).mp (hge.trans_lt ht.1)
          calc x ^ ε = Real.exp (ε * Real.log x) := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
            _ < Real.exp (Real.log (q i : ℝ)) := Real.exp_lt_exp.mpr h1
            _ = (q i : ℝ) := Real.exp_log (Nat.cast_pos.mpr hp.pos)
        exact (Nat.floor_lt (Real.rpow_nonneg hx_pos.le ε)).mpr hgt
      · have hle : (q i : ℝ) ≤ x := by
          have := (logBase_le_iff_le_rpow hx_gt1 hp.one_le).mp
            (ht.2.trans (gridPt_le_one hε1 hN_gt1 (α i).isLt))
          rwa [Real.rpow_one] at this
        exact Nat.le_floor hle
  -- Split the prime sum into good, out (empty!), and boundary cubes
  have hpart : (Finset.univ : Finset (Fin m → Fin N)) = goodCubes ∪ (outCubes ∪ bdryCubes) := by
    ext α; simp only [Finset.mem_univ, Finset.mem_union, goodCubes, outCubes, bdryCubes,
      Finset.mem_filter, true_and, true_iff]; tauto
  have hdisj1 : Disjoint goodCubes (outCubes ∪ bdryCubes) := by
    rw [Finset.disjoint_left]; intro α h1 h2
    have hg1 := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with ho | hb
    · rcases (Finset.mem_filter.mp ho).2 with ⟨i, hi, hlt⟩ | ⟨_, hgt⟩
      · linarith [hg1.1 i hi]
      · have hsum_le : ∑ i : Fin m, gridPt ε N (α i).val ≤
            ∑ i : Fin m, gridPt ε N ((α i).val + 1) :=
          Finset.sum_le_sum fun i _ => gridPt_mono hε1 (Nat.le_succ _)
        linarith [hg1.2 hm, gridPt_mono (N := N) hε1 (Nat.le_succ (α ⟨m - 1, by omega⟩).val)]
    · exact (Finset.mem_filter.mp hb).2.1 hg1
  have hdisj2 : Disjoint outCubes bdryCubes := by
    rw [Finset.disjoint_left]; intro α h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hsum_split :
      ∑ q ∈ S_all.filter pred, g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹ =
        (∑ α ∈ goodCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
            g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹) +
        (∑ α ∈ outCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
            g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹) +
        (∑ α ∈ bdryCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
            g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹) := by
    rw [hS_part, Finset.filter_biUnion,
      Finset.sum_biUnion (fun α₁ _ α₂ _ hne =>
        (primeGridBox_disjoint hε1 hne hx_gt1).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    ring
  have hout_zero : ∑ α ∈ outCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
      g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹ = 0 := by
    refine Finset.sum_eq_zero fun α hα => Finset.sum_eq_zero fun q hq => ?_
    exfalso
    have ⟨hqbox, hpred⟩ := Finset.mem_filter.mp hq
    have hqP : ∀ i, (q i).Prime := fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hqbox i)).2
    have hcube := (mem_primeGridBox_iff_mem_gridCube hx_gt1 hε hε1 α q hqP).mp hqbox
    rcases (Finset.mem_filter.mp hα).2 with ⟨i, hi, hlt⟩ | ⟨_, hgt⟩
    · have h1 : q i < q ⟨i.val + 1, hi⟩ := hpred.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
      have h2 : logBase x (q i) < logBase x (q ⟨i.val + 1, hi⟩) :=
        div_lt_div_of_pos_right (Real.log_lt_log (Nat.cast_pos.mpr (hqP i).pos)
          (by exact_mod_cast h1)) (Real.log_pos hx_gt1)
      have h3 : logBase x (q ⟨i.val + 1, hi⟩) < logBase x (q i) :=
        ((hcube ⟨i.val + 1, hi⟩ (Set.mem_univ _)).2.trans (gridPt_mono hε1 hlt)).trans_lt
          (hcube i (Set.mem_univ _)).1
      linarith
    · have hsum_gt : 1 < (∑ i : Fin m, logBase x (q i)) + logBase x (q ⟨m - 1, by omega⟩) := by
        have hs : ∑ i : Fin m, gridPt ε N (α i).val < ∑ i : Fin m, logBase x (q i) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            fun i _ => (hcube i (Set.mem_univ i)).1
        linarith [(hcube ⟨m - 1, by omega⟩ (Set.mem_univ _)).1]
      have hprod_gt : x < (∏ i : Fin m, (q i : ℝ)) * (q ⟨m - 1, by omega⟩ : ℝ) := by
        have hlog_eq : Real.log ((∏ i : Fin m, (q i : ℝ)) * (q ⟨m - 1, by omega⟩ : ℝ)) =
            ((∑ i : Fin m, logBase x (q i)) + logBase x (q ⟨m - 1, by omega⟩)) * Real.log x := by
          rw [Real.log_mul (ne_of_gt (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hqP i).pos))
            (Nat.cast_ne_zero.mpr (hqP _).ne_zero),
            Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hqP i).ne_zero)]
          simp only [logBase, add_mul, Finset.sum_mul,
            div_mul_cancel₀ _ (ne_of_gt (Real.log_pos hx_gt1))]
        have h1 : Real.log x < Real.log ((∏ i : Fin m, (q i : ℝ)) * (q ⟨m - 1, by omega⟩ : ℝ)) := by
          rw [hlog_eq]; nlinarith [Real.log_pos hx_gt1]
        exact (Real.log_lt_log_iff hx_pos
          (mul_pos (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hqP i).pos)
            (Nat.cast_pos.mpr (hqP _).pos))).mp h1
      linarith [hpred.2]
  have hgood_filt : ∀ α ∈ goodCubes, (primeGridBox x ε N m α).filter pred = primeGridBox x ε N m α :=
    fun α hα => Finset.filter_true_of_mem fun q hq => hX₄ x hx4 α hα q hq
  rw [hsum_split, hout_zero, add_zero]
  have hgood_err1 :
      |(∑ α ∈ goodCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
            g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹) -
        (∑ α ∈ goodCubes, g (rep α) * ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹)|
      ≤ η / 4 := by
    have hrw : (∑ α ∈ goodCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
            g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹) -
        (∑ α ∈ goodCubes, g (rep α) * ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹) =
      ∑ α ∈ goodCubes, ∑ q ∈ primeGridBox x ε N m α,
        (g (fun i => logBase x (q i)) - g (rep α)) * (∏ i : Fin m, (q i : ℝ))⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [hgood_filt α hα, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hrw]
    calc |∑ α ∈ goodCubes, ∑ q ∈ primeGridBox x ε N m α,
            (g (fun i => logBase x (q i)) - g (rep α)) * (∏ i : Fin m, (q i : ℝ))⁻¹|
        ≤ ∑ α ∈ goodCubes, ∑ q ∈ primeGridBox x ε N m α,
            |(g (fun i => logBase x (q i)) - g (rep α)) * (∏ i : Fin m, (q i : ℝ))⁻¹| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ α ∈ goodCubes, (η / (8 * W)) *
            ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq => ?_
          have hqP : ∀ i, (q i).Prime :=
            fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq i)).2
          have hcube := (mem_primeGridBox_iff_mem_gridCube hx_gt1 hε hε1 α q hqP).mp hq
          have hnn : 0 ≤ (∏ i : Fin m, (q i : ℝ))⁻¹ :=
            inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right (hosc α _ hcube) hnn
      _ = (η / (8 * W)) * ∑ α ∈ goodCubes,
            ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (η / (8 * W)) * W := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hη.le (by positivity))
          have htot0 := hX₂ x hx2
          rw [Real.dist_eq] at htot0
          have htot := (abs_lt.mp htot0).2
          have hle := Finset.sum_le_univ_sum_of_nonneg (s := goodCubes)
            (f := fun α => ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹)
            fun α => Finset.sum_nonneg fun _ _ =>
              inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          change _ ≤ Real.log (1 / ε) ^ m + 1
          linarith
      _ = η / 8 := by field_simp [hW_pos.ne']
      _ ≤ η / 4 := by linarith
  have hgood_err2 : |(∑ α ∈ goodCubes, g (rep α) *
        ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹) - riemannSum| < η / 4 := by
    rw [← Real.dist_eq]
    exact hX₁ x hx1
  have hbdry_err2 : |∑ α ∈ bdryCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
        g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹| < η / 8 := by
    calc |∑ α ∈ bdryCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
            g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹|
        ≤ ∑ α ∈ bdryCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
            |g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ α ∈ bdryCubes, M *
            ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => abs_nonneg _).trans (Finset.sum_le_sum fun q hq => ?_)
          have hqP : ∀ i, (q i).Prime :=
            fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq i)).2
          have hcube := (mem_primeGridBox_iff_mem_gridCube hx_gt1 hε hε1 α q hqP).mp hq
          have hnn : 0 ≤ (∏ i : Fin m, (q i : ℝ))⁻¹ :=
            inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right (hM_bd _ (hcube_sub_K hN_gt1 α hcube)) hnn
      _ = M * ∑ α ∈ bdryCubes,
            ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ < M * (η / (8 * M)) := by
          have h0 := hX₃ x hx3
          rw [Real.dist_eq] at h0
          have := (abs_lt.mp h0).2
          exact mul_lt_mul_of_pos_left (by linarith) hM_pos
      _ = η / 8 := by field_simp [hM_pos.ne']
  rw [Real.dist_eq]
  set G := ∑ α ∈ goodCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
    g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹ with hG
  set B := ∑ α ∈ bdryCubes, ∑ q ∈ (primeGridBox x ε N m α).filter pred,
    g (fun i => logBase x (q i)) * (∏ i : Fin m, (q i : ℝ))⁻¹ with hB
  set S := ∑ α ∈ goodCubes, g (rep α) * ∑ q ∈ primeGridBox x ε N m α, (∏ i : Fin m, (q i : ℝ))⁻¹
    with hS
  set I := ∫ t in D, g t / ∏ i : Fin m, t i with hI
  have h1 := abs_add_le (G - S) (S - riemannSum)
  rw [sub_add_sub_cancel] at h1
  have h2 := abs_sub (G - riemannSum) (I - riemannSum)
  rw [sub_sub_sub_cancel_right] at h2
  have h3 := abs_add_le (G - I) B
  rw [← add_sub_right_comm] at h3
  linarith

/-! ### 4. Main `r`-prime ordered-simplex asymptotic theorem -/

/-- The boundary region `x / 2 ≤ (∏ i, q i) * q_last ≤ 2 * x` has small reciprocal mass. -/
private lemma sum_inv_boundary_le (m : ℕ) {x z C L Y : ℝ} (P : Finset ℕ)
    (Q : Finset (Fin (m + 1) → ℕ)) (hx : 0 < x) (hP : ∀ p ∈ P, p.Prime ∧ z < (p : ℝ))
    (hY : ∀ y : ℝ, Y ≤ y →
      (((Finset.Icc ⌈y⌉₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ) ≤ 3 * y / Real.log y)
    (hYz : Y ≤ z / 2 ∧ 0 < z) (hL : 0 < L) (hLz : L ≤ Real.log (z / 2))
    (hQ : ∀ q ∈ Q, (∀ i, q i ∈ P) ∧
      x / 2 ≤ (∏ i, (q i : ℝ)) * (q (Fin.last m) : ℝ) ∧
      (∏ i, (q i : ℝ)) * (q (Fin.last m) : ℝ) ≤ 2 * x)
    (hC : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ C) :
    ∑ q ∈ Q, (∏ i, (q i : ℝ))⁻¹ ≤ C ^ m * (3 / L) := by
  classical
  let A : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => P
  let y : (Fin m → ℕ) → ℝ := fun q' => Real.sqrt (x / (2 * ∏ i, (q' i : ℝ)))
  let B : (Fin m → ℕ) → Finset ℕ := fun q' =>
    ((Finset.Icc ⌈y q'⌉₊ ⌊2 * y q'⌋₊).filter Nat.Prime).filter (fun p : ℕ => z < (p : ℝ))
  let e : (Fin (m + 1) → ℕ) → (_ : Fin m → ℕ) × ℕ := fun q => ⟨Fin.init q, q (Fin.last m)⟩
  let F : ((_ : Fin m → ℕ) × ℕ) → ℝ := fun w => (∏ i, (w.1 i : ℝ))⁻¹ * (w.2 : ℝ)⁻¹
  have hprod : ∀ q : Fin (m + 1) → ℕ,
      ∏ i, (q i : ℝ) = (∏ i : Fin m, (Fin.init q i : ℝ)) * (q (Fin.last m) : ℝ) :=
    fun q => Fin.prod_univ_castSucc _
  have he_inj : Set.InjOn e Q := by
    intro q₁ _ q₂ _ h
    have h1 : Fin.init q₁ = Fin.init q₂ := congrArg Sigma.fst h
    have h2 : q₁ (Fin.last m) = q₂ (Fin.last m) := congrArg (fun w => w.2) h
    rw [← Fin.snoc_init_self q₁, ← Fin.snoc_init_self q₂, h1, h2]
  have he_sub : Q.image e ⊆ A.sigma B := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hqP, hlo, hhi⟩ := hQ q hq
    have hP' : 0 < ∏ i : Fin m, (Fin.init q i : ℝ) := Finset.prod_pos fun i _ =>
      Nat.cast_pos.mpr (hP _ (hqP i.castSucc)).1.pos
    have hp := hP _ (hqP (Fin.last m))
    rw [hprod q] at hlo hhi
    refine Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun i => hqP i.castSucc,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hp.1⟩, hp.2⟩⟩
    · refine Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩)
      rw [div_le_iff₀ (by positivity)]
      change x ≤ (q (Fin.last m) : ℝ) ^ 2 * (2 * ∏ i : Fin m, (Fin.init q i : ℝ))
      nlinarith
    · refine Nat.le_floor ?_
      have h1 : (q (Fin.last m) : ℝ) / 2 ≤
          Real.sqrt (x / (2 * ∏ i : Fin m, (Fin.init q i : ℝ))) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      change (q (Fin.last m) : ℝ) ≤ 2 * Real.sqrt (x / (2 * ∏ i : Fin m, (Fin.init q i : ℝ)))
      linarith
  have hB : ∀ q' ∈ A, ∑ p ∈ B q', (p : ℝ)⁻¹ ≤ 3 / L := by
    intro q' hq'
    rcases (B q').eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · rw [h0, Finset.sum_empty]; positivity
    have hP' : 0 < ∏ i : Fin m, (q' i : ℝ) := Finset.prod_pos fun i _ =>
      Nat.cast_pos.mpr (hP _ (Fintype.mem_piFinset.mp hq' i)).1.pos
    have hy_pos : 0 < y q' := Real.sqrt_pos.mpr (div_pos hx (by positivity))
    have hz_le : z / 2 ≤ y q' := by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hp₀
      have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have h4 : (p₀ : ℝ) ≤ 2 * y q' := (Nat.cast_le.mpr h3).trans (Nat.floor_le (by positivity))
      linarith
    have hlog : L ≤ Real.log (y q') :=
      hLz.trans (Real.log_le_log (by linarith [hYz.2]) hz_le)
    have hcard : ((B q').card : ℝ) ≤ 3 * y q' / Real.log (y q') :=
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hY _ (hYz.1.trans hz_le))
    have hterm : ∀ p ∈ B q', (p : ℝ)⁻¹ ≤ (y q')⁻¹ := by
      intro p hp
      have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      exact inv_anti₀ hy_pos (Nat.ceil_le.mp h3)
    calc ∑ p ∈ B q', (p : ℝ)⁻¹ ≤ ((B q').card : ℝ) * (y q')⁻¹ :=
          (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq (nsmul_eq_mul _ _)
      _ ≤ 3 * y q' / Real.log (y q') * (y q')⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hy_pos.le)
      _ = 3 / Real.log (y q') := by
          field_simp
      _ ≤ 3 / L := div_le_div_of_nonneg_left (by norm_num) hL hlog
  have hA : ∑ q' ∈ A, (∏ i, (q' i : ℝ))⁻¹ = (∑ p ∈ P, (p : ℝ)⁻¹) ^ m := by
    rw [Finset.sum_pow']
    exact Finset.sum_congr rfl fun q' _ => (Finset.prod_inv_distrib _).symm
  have hC' : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ C := by simpa [one_div] using hC
  have hC0 : 0 ≤ C := le_trans (Finset.sum_nonneg fun _ _ => by positivity) hC'
  calc ∑ q ∈ Q, (∏ i, (q i : ℝ))⁻¹ = ∑ q ∈ Q, F (e q) :=
        Finset.sum_congr rfl fun q _ => by rw [hprod q, mul_inv]
    _ = ∑ w ∈ Q.image e, F w := (Finset.sum_image he_inj).symm
    _ ≤ ∑ w ∈ A.sigma B, F w :=
        Finset.sum_le_sum_of_subset_of_nonneg he_sub fun _ _ _ =>
          mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∑ q' ∈ A, (∏ i, (q' i : ℝ))⁻¹ * ∑ p ∈ B q', (p : ℝ)⁻¹ := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun q' _ => ?_
        simp only [F]
        rw [Finset.mul_sum]
    _ ≤ ∑ q' ∈ A, (∏ i, (q' i : ℝ))⁻¹ * (3 / L) :=
        Finset.sum_le_sum fun q' hq' => mul_le_mul_of_nonneg_left (hB q' hq')
          (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
    _ ≤ C ^ m * (3 / L) := by
        rw [← Finset.sum_mul, hA]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hC' m) (by positivity)


set_option maxHeartbeats 1000000 in
-- The proof is one long estimate with many local definitions.
/-- **Polymath8b §4.5 prime ordered-simplex asymptotic**:
for fixed `m : ℕ`, `0 < ε < 1`, and continuous `f : (Fin (m + 1) → ℝ) → ℝ`,
`(log x / x) * ∑_{x^ε < p_0 < ... < p_m, x ≤ ∏ p_i ≤ 2x} f(log_x p_0, ..., log_x p_m)`
converges as `x → ∞` to
`∫_{y ∈ orderedSimplex 1 m, ε ≤ simplexExtend 1 y 0} f(simplexExtend 1 y) / ∏ t_i`. -/
theorem tendsto_prime_orderedSimplex_sum {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (m : ℕ)
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun x : ℝ =>
      (Real.log x / x) *
        ∑ p ∈ primeOrderedTuples x ε (m + 1), f (fun i => logBase x (p i)))
      atTop
      (𝓝 (∫ y in orderedSimplex 1 m ∩ {y | ε ≤ simplexExtend 1 y 0},
        f (simplexExtend 1 y) / ∏ i : Fin (m + 1), simplexExtend 1 y i)) := by
  classical
  cases m with
  | zero =>
    -- Base case `r = 1`: single prime `p ∈ [x, 2x]`.
    have hdom : orderedSimplex 1 0 ∩ {y | ε ≤ simplexExtend 1 y 0} = Set.univ := by
      ext y
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have h0 : simplexExtend 1 y 0 = 1 := by
        rw [show (0 : Fin 1) = Fin.last 0 from rfl, simplexExtend_last]; simp
      simp only [Set.mem_inter_iff, Set.mem_univ, iff_true]
      refine ⟨⟨fun j => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij.ne⟩, ?_⟩
      · rw [Subsingleton.elim j 0, h0]; exact one_pos
      · change ε ≤ simplexExtend 1 y 0
        rw [h0]; exact hε1.le
    have hint_eq : ∫ y in orderedSimplex 1 0 ∩ {y | ε ≤ simplexExtend 1 y 0},
        f (simplexExtend 1 y) / ∏ i : Fin 1, simplexExtend 1 y i = f (fun _ => 1) := by
      rw [hdom, Measure.restrict_univ]
      have hconst : ∀ y : Fin 0 → ℝ,
          f (simplexExtend 1 y) / ∏ i : Fin 1, simplexExtend 1 y i = f (fun _ => 1) := fun y => by
        have h1 : simplexExtend 1 y = fun _ => 1 := by
          have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
          funext i
          rw [Subsingleton.elim i (Fin.last 0), simplexExtend_last]; simp
        rw [h1]; simp
      simp_rw [hconst, MeasureTheory.integral_const, smul_eq_mul]
      have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by simp,
          MeasureTheory.volume_pi_pi]; simp
      rw [measureReal_def, hvol, ENNReal.toReal_one, one_mul]
    rw [hint_eq]
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (η / 8) (by linarith)
    let δc : ℝ := min (η / (8 * (|f (fun _ => 1)| + 1))) 1
    have hδc_pos : 0 < δc := lt_min (div_pos hη (by positivity)) one_pos
    have hlogx_div_x : Tendsto (fun x : ℝ => (Real.log x / x) * (|f (fun _ => 1)| + 1)) atTop (𝓝 0) := by
      have ht := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
      simp only [Real.rpow_one] at ht
      simpa only [zero_mul] using ht.mul_const (|f (fun _ => 1)| + 1)
    have hcomb : ∀ᶠ x : ℝ in atTop,
        2 ≤ x ∧ Real.log 2 / ρ < Real.log x ∧
        |(Real.log x / x) * (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime).card : ℝ) - 1| < δc ∧
        (Real.log x / x) * (|f (fun _ => 1)| + 1) < η / 4 := by
      filter_upwards [eventually_ge_atTop (2 : ℝ),
        (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (Real.log 2 / ρ))),
        (Metric.tendsto_nhds.mp tendsto_prime_dyadic_count δc hδc_pos),
        (hlogx_div_x.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 4)))]
        with x hx2 hlog hcnt hsm
      exact ⟨hx2, hlog, by simpa [Real.dist_eq] using hcnt, hsm⟩
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hcomb
    refine ⟨X₀, fun x hx => ?_⟩
    obtain ⟨hx2, hlogx_gt, hcnt_lt, hsm_lt⟩ := hX₀ x hx
    have hx1 : 1 < x := by linarith
    have hxpos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    let P_Ioc := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime
    let P_tups := primeOrderedTuples x ε 1
    have hdiff_card : 0 ≤ (P_tups.card : ℝ) - (P_Ioc.card : ℝ) ∧
        (P_tups.card : ℝ) - (P_Ioc.card : ℝ) ≤ 1 := by
      have hsub : P_Ioc.image (fun p : ℕ => (fun _ : Fin 1 => p)) ⊆ P_tups := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
        have ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.floor_mono (by
            have := Real.rpow_le_rpow_of_exponent_le hx1.le hε1.le; rwa [Real.rpow_one] at this)) hlo,
            hhi⟩, hpp⟩,
          fun i j hij => absurd (Subsingleton.elim i j) (ne_of_lt hij), ?_, ?_⟩
        · simp only [Fin.prod_univ_one]
          have : (⌊x⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlo
          linarith [Nat.lt_floor_add_one x]
        · simp only [Fin.prod_univ_one]
          exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith))
      have hinj : Set.InjOn (fun p : ℕ => (fun _ : Fin 1 => p)) P_Ioc :=
        fun _ _ _ _ h => congrFun h 0
      have hle1 : P_Ioc.card ≤ P_tups.card := by
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
      have hle2 : P_tups.card ≤ P_Ioc.card + 1 := by
        have hsub2 : P_tups.image (fun q => q 0) ⊆ insert ⌊x⌋₊ P_Ioc := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          have ⟨hqmem, _, hlo, hhi⟩ := Finset.mem_filter.mp hq
          simp only [Fin.prod_univ_one] at hlo hhi
          have hpp : (q 0).Prime := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hqmem 0)).2
          have hge : ⌊x⌋₊ ≤ q 0 := Nat.floor_le_of_le hlo
          rcases eq_or_lt_of_le hge with heq | hlt
          · exact Finset.mem_insert.mpr (Or.inl heq.symm)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨hlt, Nat.le_floor hhi⟩, hpp⟩))
        have hinj2 : Set.InjOn (fun q : Fin 1 → ℕ => q 0) P_tups :=
          fun q₁ _ q₂ _ h => by ext i; fin_cases i; exact h
        calc P_tups.card = (P_tups.image (fun q => q 0)).card := (Finset.card_image_of_injOn hinj2).symm
          _ ≤ (insert ⌊x⌋₊ P_Ioc).card := Finset.card_le_card hsub2
          _ ≤ P_Ioc.card + 1 := Finset.card_insert_le _ _
      exact ⟨sub_nonneg.mpr (by exact_mod_cast hle1), by
        have : (P_tups.card : ℝ) ≤ (P_Ioc.card : ℝ) + 1 := by exact_mod_cast hle2
        linarith⟩
    have hf_close : ∀ p ∈ P_tups, |f (fun i => logBase x (p i)) - f (fun _ => 1)| < η / 8 := by
      intro p hp
      have ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp hp
      simp only [Fin.prod_univ_one] at hlo hhi
      have hdist : dist (fun i : Fin 1 => logBase x (p i)) (fun _ : Fin 1 => (1 : ℝ)) < ρ := by
        rw [dist_pi_lt_iff hρ_pos]
        intro i
        rw [Subsingleton.elim i 0, Real.dist_eq, abs_lt]
        have hge1 : 1 ≤ logBase x (p 0) := logBase_ge_one_of_le hx1 hlo
        have hle_b : logBase x (p 0) ≤ 1 + Real.log 2 / Real.log x := by
          unfold logBase
          have : Real.log (p 0 : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hhi
          rw [Real.log_mul (by norm_num) hxpos.ne'] at this
          have := div_le_div_of_nonneg_right this hlogx.le
          rw [add_div, div_self hlogx.ne'] at this
          linarith
        have hsm : Real.log 2 / Real.log x < ρ :=
          (div_lt_iff₀ hlogx).mpr (by linarith [(div_lt_iff₀ hρ_pos).mp hlogx_gt])
        exact ⟨by linarith, by linarith⟩
      simpa [Real.dist_eq] using hρ hdist
    have hcnt_bd := abs_lt.mp hcnt_lt
    have hcnt_Ioc_le2 : (Real.log x / x) * (P_Ioc.card : ℝ) ≤ 2 := by
      linarith [hcnt_bd.2, min_le_right (η / (8 * (|f (fun _ => 1)| + 1))) 1]
    have hcnt_tups_err : |(Real.log x / x) * (P_tups.card : ℝ) - 1| * |f (fun _ => 1)| < η / 2 := by
      have hdiff_err : (Real.log x / x) * ((P_tups.card : ℝ) - (P_Ioc.card : ℝ)) ≤ Real.log x / x :=
        (mul_le_mul_of_nonneg_left hdiff_card.2 (div_nonneg hlogx.le hxpos.le)).trans_eq (mul_one _)
      have hdiff_nn : 0 ≤ (Real.log x / x) * ((P_tups.card : ℝ) - (P_Ioc.card : ℝ)) :=
        mul_nonneg (div_nonneg hlogx.le hxpos.le) hdiff_card.1
      have habs : |(Real.log x / x) * (P_tups.card : ℝ) - 1| ≤ δc + Real.log x / x := by
        have hsplit : (Real.log x / x) * (P_tups.card : ℝ) - 1 =
            ((Real.log x / x) * (P_Ioc.card : ℝ) - 1) +
            (Real.log x / x) * ((P_tups.card : ℝ) - (P_Ioc.card : ℝ)) := by ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add hcnt_lt.le (by rwa [abs_of_nonneg hdiff_nn]))
      have h1 : δc * |f (fun _ => 1)| ≤ η / 8 := by
        have hle := min_le_left (η / (8 * (|f (fun _ => 1)| + 1))) 1
        calc δc * |f (fun _ => 1)|
            ≤ (η / (8 * (|f (fun _ => 1)| + 1))) * (|f (fun _ => 1)| + 1) :=
              mul_le_mul hle (by linarith) (abs_nonneg _) (by positivity)
          _ = η / 8 := by field_simp [show |f (fun _ => 1)| + 1 ≠ 0 by positivity]
      have h2 : (Real.log x / x) * |f (fun _ => 1)| < η / 4 := by
        have := mul_le_mul_of_nonneg_left (show |f (fun _ => 1)| ≤ |f (fun _ => 1)| + 1 by linarith)
          (div_nonneg hlogx.le hxpos.le)
        linarith
      nlinarith [habs, h1, h2, abs_nonneg (f (fun _ => 1))]
    rw [Real.dist_eq]
    have hsplit : (Real.log x / x) * ∑ p ∈ P_tups, f (fun i => logBase x (p i)) - f (fun _ => 1) =
        (Real.log x / x) * ∑ p ∈ P_tups, (f (fun i => logBase x (p i)) - f (fun _ => 1)) +
        ((Real.log x / x) * (P_tups.card : ℝ) - 1) * f (fun _ => 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsplit]
    have hterm1 : |(Real.log x / x) * ∑ p ∈ P_tups, (f (fun i => logBase x (p i)) - f (fun _ => 1))|
        ≤ (η / 8) * ((Real.log x / x) * (P_tups.card : ℝ)) := by
      rw [abs_mul, abs_of_pos (div_pos hlogx hxpos)]
      calc (Real.log x / x) * |∑ p ∈ P_tups, (f (fun i => logBase x (p i)) - f (fun _ => 1))|
          ≤ (Real.log x / x) * ∑ p ∈ P_tups, |f (fun i => logBase x (p i)) - f (fun _ => 1)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hlogx.le hxpos.le)
        _ ≤ (Real.log x / x) * ∑ _p ∈ P_tups, (η / 8) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => (hf_close p hp).le)
              (div_nonneg hlogx.le hxpos.le)
        _ = (η / 8) * ((Real.log x / x) * (P_tups.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hlogx_x_le1 : Real.log x / x ≤ 1 := by
      have : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hxpos]
      exact (div_le_one hxpos).mpr this
    have hcnt_tups_le3 : (Real.log x / x) * (P_tups.card : ℝ) ≤ 3 := by
      have := mul_le_mul_of_nonneg_left hdiff_card.2 (div_nonneg hlogx.le hxpos.le)
      linarith [hcnt_Ioc_le2, hlogx_x_le1]
    have htri := abs_add_le
      ((Real.log x / x) * ∑ p ∈ P_tups, (f (fun i => logBase x (p i)) - f (fun _ => 1)))
      (((Real.log x / x) * (P_tups.card : ℝ) - 1) * f (fun _ => 1))
    have h5 := abs_mul ((Real.log x / x) * (P_tups.card : ℝ) - 1) (f (fun _ => 1))
    have h6 := mul_le_mul_of_nonneg_left hcnt_tups_le3 (show 0 ≤ η / 8 by linarith)
    linarith
  | succ m =>
    let r : ℕ := m + 1
    have hr_pos : 0 < r := Nat.succ_pos m
    let g : (Fin r → ℝ) → ℝ :=
      fun t => f (simplexExtend 1 t) / max (simplexExtend 1 t (Fin.last r)) ε
    have hg_cont : Continuous g :=
      (hf.comp (continuous_simplexExtend 1 r)).div
        (((continuous_apply (Fin.last r)).comp (continuous_simplexExtend 1 r)).max continuous_const)
        fun t => ne_of_gt (lt_of_lt_of_le hε (le_max_right _ _))
    let D : Set (Fin r → ℝ) := orderedSimplex 1 r ∩ {y | ε ≤ simplexExtend 1 y 0}
    have hInt_eq :
        ∫ y in D, f (simplexExtend 1 y) / ∏ i : Fin (r + 1), simplexExtend 1 y i =
          ∫ t in D, g t / ∏ i : Fin r, t i := by
      refine MeasureTheory.setIntegral_congr_fun
        ((isOpen_orderedSimplex 1 r).measurableSet.inter
          (isClosed_le continuous_const ((continuous_apply 0).comp (continuous_simplexExtend 1 r))).measurableSet)
        fun t ht => ?_
      have h0_ge : ε ≤ simplexExtend 1 t 0 := ht.2
      have hlast_ge : ε ≤ simplexExtend 1 t (Fin.last r) :=
        h0_ge.trans (ht.1.2.monotone (Fin.zero_le _))
      dsimp only [g]
      rw [max_eq_left hlast_ge, Fin.prod_univ_castSucc]
      simp only [simplexExtend_castSucc, div_div, mul_comm]
    rw [hInt_eq]
    have htarget := tendsto_prime_simplex_inv_sum hε hε1 hr_pos hg_cont
    -- Show the difference tends to 0!
    suffices hdiff : Tendsto (fun x : ℝ =>
      (Real.log x / x) *
        ∑ p ∈ primeOrderedTuples x ε (r + 1), f (fun i => logBase x (p i)) -
      ∑ q ∈ (Fintype.piFinset fun _ : Fin r => (Finset.Ioc ⌊x ^ ε⌋₊ ⌊x⌋₊).filter Nat.Prime).filter
          (fun q : Fin r → ℕ => StrictMono q ∧
            (∏ i : Fin r, (q i : ℝ)) * (q ⟨r - 1, by omega⟩ : ℝ) < x / 2),
        g (fun i => logBase x (q i)) * (∏ i : Fin r, (q i : ℝ))⁻¹) atTop (𝓝 0) by
      have := hdiff.add htarget
      simp only [zero_add] at this
      exact this.congr fun x => by ring
    -- Compactness bound and uniform continuity of `f` on `[0, 1]^{r+1}`
    let K' : Set (Fin (r + 1) → ℝ) := Set.univ.pi fun _ : Fin (r + 1) => Set.Icc (0 : ℝ) 1
    have hK'_compact : IsCompact K' := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨Mf0, hMf0⟩ := hK'_compact.exists_bound_of_continuousOn hf.continuousOn
    let Mf : ℝ := max Mf0 0 + 1
    have hMf_pos : 0 < Mf := by linarith [le_max_right Mf0 0]
    have hMf_bd : ∀ t ∈ K', |f t| ≤ Mf := fun t ht => by
      have := hMf0 t ht; rw [Real.norm_eq_abs] at this; linarith [le_max_left Mf0 0]
    have huc_f : UniformContinuousOn f K' :=
      hK'_compact.uniformContinuousOn_of_continuous hf.continuousOn
    -- Mass bound on `∑_{x^ε < p ≤ x} 1 / p`
    have hMert_full := tendsto_sum_inv_prime_rpow hε hε1.le
    let C_mert : ℝ := Real.log (1 / ε) + 1
    have hC_mert_pos : 0 < C_mert := by
      linarith [Real.log_nonneg ((one_le_div hε).mpr hε1.le)]
    obtain ⟨Y_icc, _, hY_icc⟩ := exists_prime_dyadic_Icc_upper
    rw [Metric.tendsto_atTop]
    intro η hη
    let W : ℝ := C_mert ^ r
    have hW_pos : 0 < W := pow_pos hC_mert_pos r
    -- Uniform continuity radius for `f`
    obtain ⟨ρ, hρ_pos, hρ⟩ :=
      Metric.uniformContinuousOn_iff.mp huc_f (η / (16 * W / ε)) (div_pos hη (by positivity))
    let δ_pnt : ℝ := min (η / (16 * (Mf / ε) * W)) (1 / 2)
    have hδ_pnt_pos : 0 < δ_pnt := lt_min (div_pos hη (by positivity)) (by norm_num)
    obtain ⟨Y_pnt, hY_pnt⟩ := Metric.tendsto_atTop.mp tendsto_prime_dyadic_count δ_pnt hδ_pnt_pos
    -- Tail bound: `log x / x ^ ε → 0`, `1 / log x → 0`, `log 2 / log x < ρ`
    have hlog_x_eps : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
    have hinv_log : Tendsto (fun x : ℝ => 1 / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hev : ∀ᶠ x : ℝ in atTop,
        2 ≤ x ∧
        max (max (2 * Y_icc) Y_pnt) 2 ≤ x ^ ε ∧
        Real.log 2 / ρ < Real.log x ∧
        (∑ p ∈ (Finset.Ioc ⌊x ^ ε⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ C_mert ∧
        (Real.log x / x) * (Mf * (2 * x ^ (1 - ε) * C_mert ^ r)) < η / 8 ∧
        (Real.log x / x) * (Mf * (6 * x / (ε * Real.log x)) * (6 / (ε * Real.log x)) * C_mert ^ m) < η / 8 ∧
        2 * Real.log 2 / (ε * Real.log x) < 1 / 2 ∧
        (Real.log x / x) * (2 * Mf * C_mert ^ r) < η / 8 := by
      have h1 : ∀ᶠ x : ℝ in atTop, max (max (2 * Y_icc) Y_pnt) 2 ≤ x ^ ε :=
        (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop _)
      have h2 : ∀ᶠ x : ℝ in atTop, Real.log 2 / ρ < Real.log x :=
        Real.tendsto_log_atTop.eventually (eventually_gt_atTop _)
      have h3 : ∀ᶠ x : ℝ in atTop,
          (∑ p ∈ (Finset.Ioc ⌊x ^ ε⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ C_mert := by
        have := (Metric.tendsto_nhds.mp hMert_full 1 one_pos)
        filter_upwards [this] with x hx
        rw [Real.dist_eq, Real.rpow_one] at hx
        have := (abs_lt.mp hx).2
        dsimp only [C_mert]; linarith
      have h4 : ∀ᶠ x : ℝ in atTop,
          (Real.log x / x) * (Mf * (2 * x ^ (1 - ε) * C_mert ^ r)) < η / 8 := by
        have ht := hlog_x_eps.const_mul (2 * Mf * C_mert ^ r)
        rw [mul_zero] at ht
        filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 8)),
          eventually_gt_atTop (0 : ℝ)] with x hx hxpos
        have heq : (Real.log x / x) * (Mf * (2 * x ^ (1 - ε) * C_mert ^ r)) =
            (2 * Mf * C_mert ^ r) * (Real.log x / x ^ ε) := by
          have : x ^ (1 - ε) = x / x ^ ε := by
            rw [Real.rpow_sub hxpos, Real.rpow_one]
          rw [this]; field_simp [hxpos.ne', (Real.rpow_pos_of_pos hxpos ε).ne']
        rwa [heq]
      have h5 : ∀ᶠ x : ℝ in atTop,
          (Real.log x / x) * (Mf * (6 * x / (ε * Real.log x)) * (6 / (ε * Real.log x)) * C_mert ^ m) <
            η / 8 := by
        have ht := hinv_log.const_mul (36 * Mf * C_mert ^ m / ε ^ 2)
        rw [mul_zero] at ht
        filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 8)),
          eventually_gt_atTop (1 : ℝ)] with x hx hx1
        have hxpos : 0 < x := by linarith
        have hlogx : 0 < Real.log x := Real.log_pos hx1
        have heq : (Real.log x / x) *
            (Mf * (6 * x / (ε * Real.log x)) * (6 / (ε * Real.log x)) * C_mert ^ m) =
            (36 * Mf * C_mert ^ m / ε ^ 2) * (1 / Real.log x) := by
          field_simp [hxpos.ne', hlogx.ne', hε.ne']; ring
        rwa [heq]
      have h6 : ∀ᶠ x : ℝ in atTop, 2 * Real.log 2 / (ε * Real.log x) < 1 / 2 := by
        have ht := hinv_log.const_mul (2 * Real.log 2 / ε)
        rw [mul_zero] at ht
        filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
        have heq : (2 * Real.log 2 / ε) * (1 / Real.log x) = 2 * Real.log 2 / (ε * Real.log x) := by
          ring
        rwa [← heq]
      have h7 : ∀ᶠ x : ℝ in atTop, (Real.log x / x) * (2 * Mf * C_mert ^ r) < η / 8 := by
        have ht := ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).const_mul (2 * Mf * C_mert ^ r)
        simp only [Real.rpow_one, mul_zero] at ht
        filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 8))] with x hx
        linarith [show (Real.log x / x) * (2 * Mf * C_mert ^ r) =
          (2 * Mf * C_mert ^ r) * (Real.log x / x) by ring]
      filter_upwards [eventually_ge_atTop (2 : ℝ), h1, h2, h3, h4, h5, h6, h7]
        with x hx2 ha hb hc hd he hf' hg'
      exact ⟨hx2, ha, hb, hc, hd, he, hf', hg'⟩
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
    refine ⟨X₀, fun x hx => ?_⟩
    obtain ⟨hx2, hxeps_ge, hlogx_gt, hmert_le, herr_ioc, herr_bdry, hlog2_small, herr_tiny⟩ := hX₀ x hx
    have hx1 : 1 < x := by linarith
    have hxpos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hxeps_gt1 : 1 < x ^ ε := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hxeps_ge)
    have hxeps_pos : 0 < x ^ ε := by linarith
    have hxeps_icc : 2 * Y_icc ≤ x ^ ε := (le_max_left _ _).trans ((le_max_left _ _).trans hxeps_ge)
    have hxeps_pnt : Y_pnt ≤ x ^ ε := (le_max_right _ _).trans ((le_max_left _ _).trans hxeps_ge)
    let P_eps : Finset ℕ := (Finset.Ioc ⌊x ^ ε⌋₊ ⌊x⌋₊).filter Nat.Prime
    let Q_all : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r => P_eps
    let Q_int : Finset (Fin r → ℕ) := Q_all.filter fun q =>
      StrictMono q ∧ (∏ i : Fin r, (q i : ℝ)) * (q ⟨r - 1, by omega⟩ : ℝ) < x / 2
    let Q_bdry : Finset (Fin r → ℕ) := Q_all.filter fun q =>
      StrictMono q ∧ x / 2 ≤ (∏ i : Fin r, (q i : ℝ)) * (q ⟨r - 1, by omega⟩ : ℝ) ∧
        (∏ i : Fin r, (q i : ℝ)) * (q ⟨r - 1, by omega⟩ : ℝ) ≤ 2 * x
    have hP_eps_mem : ∀ p ∈ P_eps, p.Prime ∧ x ^ ε < (p : ℝ) ∧ (p : ℝ) ≤ x := by
      intro p hp
      have ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
      have ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
      refine ⟨hpp, ?_, (Nat.cast_le.mpr hhi).trans (Nat.floor_le hxpos.le)⟩
      have : (⌊x ^ ε⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlo
      linarith [Nat.lt_floor_add_one (x ^ ε)]
    have hsum_inv_Q : ∑ q ∈ Q_all, (∏ i : Fin r, (q i : ℝ))⁻¹ ≤ C_mert ^ r := by
      have heq : ∑ q ∈ Q_all, (∏ i : Fin r, (q i : ℝ))⁻¹ =
          (∑ p ∈ P_eps, (1 : ℝ) / (p : ℝ)) ^ r := by
        have h1 : ∀ q : Fin r → ℕ, (∏ i : Fin r, (q i : ℝ))⁻¹ = ∏ i : Fin r, (1 : ℝ) / (q i : ℝ) :=
          fun q => by simp [one_div, Finset.prod_inv_distrib]
        simp_rw [h1]
        change ∑ q ∈ Fintype.piFinset (fun _ : Fin r => P_eps), ∏ i, (1 : ℝ) / (q i : ℝ) =
          (∑ p ∈ P_eps, (1 : ℝ) / (p : ℝ)) ^ r
        rw [Finset.sum_pow']
      rw [heq]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hmert_le r
    -- Inner prime range for a given `q`
    let innerNat (q : Fin r → ℕ) : Finset ℕ :=
      let P := ∏ i : Fin r, (q i : ℝ)
      ((Finset.Icc ⌈x / P⌉₊ ⌊2 * x / P⌋₊).filter Nat.Prime).filter (fun p => q ⟨r - 1, by omega⟩ < p)
    let innerIoc (q : Fin r → ℕ) : Finset ℕ :=
      let P := ∏ i : Fin r, (q i : ℝ)
      (Finset.Ioc ⌊x / P⌋₊ ⌊2 * x / P⌋₊).filter Nat.Prime
    -- Reindex `primeOrderedTuples x ε (r + 1)` as a sigma sum over `q ∈ Q_int ∪ Q_bdry`
    have hdisj_Q : Disjoint Q_int Q_bdry := by
      rw [Finset.disjoint_left]; intro q h1 h2
      linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2.1]
    have hreindex :
        ∑ p ∈ primeOrderedTuples x ε (r + 1), f (fun i => logBase x (p i)) =
          ∑ q ∈ Q_int ∪ Q_bdry, ∑ p_last ∈ innerNat q,
            f (Fin.snoc (fun i => logBase x (q i)) (logBase x p_last)) := by
      rw [← Finset.sum_sigma (Q_int ∪ Q_bdry) innerNat
        (fun z => f (Fin.snoc (fun i => logBase x (z.1 i)) (logBase x z.2)))]
      refine Finset.sum_bij (fun p _ => ⟨fun i => p i.castSucc, p (Fin.last r)⟩) ?_ ?_ ?_ ?_
      · intro p hp
        have ⟨hmem, hmono, hlo, hhi⟩ := Finset.mem_filter.mp hp
        have hP_all : ∀ j : Fin (r + 1), (p j).Prime ∧ x ^ ε < (p j : ℝ) ∧ (p j : ℝ) ≤ 2 * x := by
          intro j
          have ⟨hIoc, hpp⟩ := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hmem j)
          have ⟨hl, hh⟩ := Finset.mem_Ioc.mp hIoc
          refine ⟨hpp, ?_, (Nat.cast_le.mpr hh).trans (Nat.floor_le (by linarith))⟩
          have : (⌊x ^ ε⌋₊ : ℝ) + 1 ≤ (p j : ℝ) := by exact_mod_cast hl
          linarith [Nat.lt_floor_add_one (x ^ ε)]
        let q : Fin r → ℕ := fun i => p i.castSucc
        have hP_pos : 0 < ∏ i : Fin r, (q i : ℝ) :=
          Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hP_all i.castSucc).1.pos
        have hprod_eq : (∏ j : Fin (r + 1), (p j : ℝ)) = (∏ i : Fin r, (q i : ℝ)) * (p (Fin.last r) : ℝ) :=
          Fin.prod_univ_castSucc _
        have hq_mono : StrictMono q := fun i j hij => hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)
        have hq_lt_last : q ⟨r - 1, by omega⟩ < p (Fin.last r) :=
          hmono (Fin.castSucc_lt_last _)
        have hq_le_x : ∀ i : Fin r, (q i : ℝ) ≤ x := by
          intro i
          have h1 : (q i : ℝ) * (p (Fin.last r) : ℝ) ≤ 2 * x := by
            have hle_prod : (q i : ℝ) ≤ ∏ j : Fin r, (q j : ℝ) := by
              have h3 : q i ≤ ∏ j : Fin r, q j :=
                Finset.single_le_prod' (fun j _ => (hP_all j.castSucc).1.one_le) (Finset.mem_univ i)
              exact_mod_cast h3
            nlinarith [hprod_eq, hhi, hle_prod, (hP_all (Fin.last r)).1.one_le]
          have h2 : (2 : ℝ) ≤ (p (Fin.last r) : ℝ) := by exact_mod_cast (hP_all (Fin.last r)).1.two_le
          nlinarith
        have hq_all : q ∈ Q_all := Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hxeps_pos.le).mpr (hP_all i.castSucc).2.1,
            Nat.le_floor (hq_le_x i)⟩, (hP_all i.castSucc).1⟩
        have hPq_le : (∏ i : Fin r, (q i : ℝ)) * (q ⟨r - 1, by omega⟩ : ℝ) ≤ 2 * x := by
          nlinarith [hprod_eq, hhi, show (q ⟨r - 1, by omega⟩ : ℝ) < (p (Fin.last r) : ℝ) by exact_mod_cast hq_lt_last]
        have hq_mem : q ∈ Q_int ∪ Q_bdry := by
          by_cases hlt : (∏ i : Fin r, (q i : ℝ)) * (q ⟨r - 1, by omega⟩ : ℝ) < x / 2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq_all, hq_mono, hlt⟩)
          · push Not at hlt
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq_all, hq_mono, hlt, hPq_le⟩)
        refine Finset.mem_sigma.mpr ⟨hq_mem, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ((div_le_iff₀ hP_pos).mpr (by linarith [hprod_eq, hlo])),
            Nat.le_floor ((le_div_iff₀ hP_pos).mpr (by linarith [hprod_eq, hhi]))⟩,
            (hP_all (Fin.last r)).1⟩, hq_lt_last⟩⟩
      · intro p₁ _ p₂ _ heq
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · exact heq.2
        · exact congrFun heq.1 i
      · rintro ⟨q, p_last⟩ hsig
        have ⟨hq_mem, hp_mem⟩ := Finset.mem_sigma.mp hsig
        have hq_all : q ∈ Q_all := by
          rcases Finset.mem_union.mp hq_mem with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        have hq_mono : StrictMono q := by
          rcases Finset.mem_union.mp hq_mem with h1 | h2
          · exact (Finset.mem_filter.mp h1).2.1
          · exact (Finset.mem_filter.mp h2).2.1
        have hp_mem' : p_last ∈ innerNat q := hp_mem
        have ⟨hp_filt, hq_lt⟩ := Finset.mem_filter.mp hp_mem'
        have ⟨hIcc, hpp_last⟩ := Finset.mem_filter.mp hp_filt
        have ⟨hlo_c, hhi_f⟩ := Finset.mem_Icc.mp hIcc
        have hP_pos : 0 < ∏ i : Fin r, (q i : ℝ) :=
          Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hP_eps_mem _ (Fintype.mem_piFinset.mp hq_all i)).1.pos
        have hprod_lo : x ≤ (∏ i : Fin r, (q i : ℝ)) * (p_last : ℝ) := by
          have := (div_le_iff₀ hP_pos).mp (Nat.ceil_le.mp hlo_c); linarith
        have hprod_hi : (∏ i : Fin r, (q i : ℝ)) * (p_last : ℝ) ≤ 2 * x := by
          have := (le_div_iff₀ hP_pos).mp ((Nat.cast_le.mpr hhi_f).trans (Nat.floor_le (by positivity))); linarith
        have hlast_gt : x ^ ε < (p_last : ℝ) :=
          (hP_eps_mem _ (Fintype.mem_piFinset.mp hq_all ⟨r - 1, by omega⟩)).2.1.trans
            (by exact_mod_cast hq_lt)
        have hlast_le : (p_last : ℝ) ≤ 2 * x := by
          have hP1 : (1 : ℝ) ≤ ∏ i : Fin r, (q i : ℝ) :=
            Finset.one_le_prod₀ fun i _ => by exact_mod_cast (hP_eps_mem _ (Fintype.mem_piFinset.mp hq_all i)).1.one_le
          nlinarith
        let p : Fin (r + 1) → ℕ := Fin.snoc q p_last
        refine ⟨p, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_, ?_⟩, ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) j
          · simp only [p, Fin.snoc_last]
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
              ⟨(Nat.floor_lt hxeps_pos.le).mpr hlast_gt, Nat.le_floor hlast_le⟩, hpp_last⟩
          · simp only [p, Fin.snoc_castSucc]
            have ⟨hpp, hgt, hle⟩ := hP_eps_mem _ (Fintype.mem_piFinset.mp hq_all i)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
              ⟨(Nat.floor_lt hxeps_pos.le).mpr hgt, Nat.le_floor (by linarith)⟩, hpp⟩
        · refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
          by_cases hj : j.val + 1 < r
          · have hsucc_eq : j.succ = (⟨j.val + 1, hj⟩ : Fin r).castSucc := Fin.ext rfl
            rw [hsucc_eq]; simp only [p, Fin.snoc_castSucc]
            exact hq_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
          · have hj_eq : j = ⟨r - 1, by omega⟩ :=
              Fin.ext (by have := j.isLt; change j.val = r - 1; omega)
            have hsucc_eq : j.succ = Fin.last r :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have := j.isLt; omega)
            rw [hsucc_eq]; simp only [p, Fin.snoc_castSucc, Fin.snoc_last, hj_eq]; exact hq_lt
        · have : ∏ j : Fin (r + 1), (p j : ℝ) = (∏ i : Fin r, (q i : ℝ)) * (p_last : ℝ) := by
            rw [Fin.prod_univ_castSucc]; simp [p]
          linarith
        · have : ∏ j : Fin (r + 1), (p j : ℝ) = (∏ i : Fin r, (q i : ℝ)) * (p_last : ℝ) := by
            rw [Fin.prod_univ_castSucc]; simp [p]
          linarith
        · ext1
          · ext i; simp [p]
          · simp [p]
      · intro p _
        congr 1; ext j
        refine Fin.lastCases ?_ (fun i => by simp) j
        exact (Fin.snoc_last (α := fun _ => ℝ) _ _).symm
    -- Bound on `f` at every tuple appearing in the sums
    have hf_bd_tup : ∀ q ∈ Q_all, ∀ p_last : ℕ, x ≤ (∏ i : Fin r, (q i : ℝ)) * (p_last : ℝ) →
        (∏ i : Fin r, (q i : ℝ)) * (p_last : ℝ) ≤ 2 * x →
        |f (Fin.snoc (fun i => logBase x (q i)) (logBase x p_last))| ≤ Mf := by
      intro q hq p_last hlo hhi
      -- Each `q i` exceeds `1`, so `p_last ≤ 2 * x / ∏ q i ≤ x`.
      refine hMf_bd _ fun j _ => ?_
      have hqP : ∀ i, (q i).Prime ∧ x ^ ε < (q i : ℝ) ∧ (q i : ℝ) ≤ x :=
        fun i => hP_eps_mem _ (Fintype.mem_piFinset.mp hq i)
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [show (Fin.snoc (fun i => logBase x (q i)) (logBase x p_last) : Fin (r + 1) → ℝ)
            (Fin.last r) = logBase x p_last from Fin.snoc_last _ _]
        have hP_ge2 : (2 : ℝ) ≤ ∏ i : Fin r, (q i : ℝ) := by
          have h1 : (2 : ℝ) ≤ (q ⟨0, hr_pos⟩ : ℝ) := by exact_mod_cast (hqP _).1.two_le
          have h2 : (q ⟨0, hr_pos⟩ : ℝ) ≤ ∏ i : Fin r, (q i : ℝ) := by
            have h3 : q ⟨0, hr_pos⟩ ≤ ∏ i : Fin r, q i :=
              Finset.single_le_prod' (fun i _ => (hqP i).1.one_le) (Finset.mem_univ _)
            exact_mod_cast h3
          linarith
        have hP_pos : 0 < ∏ i : Fin r, (q i : ℝ) := by linarith
        have hp_le_x : (p_last : ℝ) ≤ x := by nlinarith
        have hp1 : 1 ≤ p_last := by
          by_contra h0; push Not at h0
          have : p_last = 0 := by omega
          rw [this, Nat.cast_zero, mul_zero] at hlo; linarith
        exact ⟨logBase_nonneg hx1 hp1,
          (logBase_le_iff_le_rpow hx1 hp1).mpr (by rwa [Real.rpow_one])⟩
      · simp only [Fin.snoc_castSucc]
        exact ⟨logBase_nonneg hx1 (hqP i).1.one_le,
          (logBase_le_iff_le_rpow hx1 (hqP i).1.one_le).mpr (by rw [Real.rpow_one]; exact (hqP i).2.2)⟩
    -- 1. Bound the boundary sum `q ∈ Q_bdry`
    have hlog2_eps : Real.log 2 ≤ (ε / 2) * Real.log x := by
      have := (div_lt_iff₀ (mul_pos hε hlogx)).mp hlog2_small
      linarith [Real.log_pos one_lt_two]
    have hlog_half : (ε / 2) * Real.log x ≤ Real.log (x ^ ε / 2) := by
      rw [Real.log_div hxeps_pos.ne' two_ne_zero, Real.log_rpow hxpos]
      linarith
    have hlxx : 0 ≤ Real.log x / x := div_nonneg hlogx.le hxpos.le
    have hmemNat : ∀ q ∈ Q_all, ∀ p ∈ innerNat q,
        x ≤ (∏ i : Fin r, (q i : ℝ)) * (p : ℝ) ∧ (∏ i : Fin r, (q i : ℝ)) * (p : ℝ) ≤ 2 * x := by
      intro q hq p hp
      have hP_pos : 0 < ∏ i : Fin r, (q i : ℝ) := Finset.prod_pos fun i _ =>
        Nat.cast_pos.mpr (hP_eps_mem _ (Fintype.mem_piFinset.mp hq i)).1.pos
      have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      constructor
      · have := (div_le_iff₀ hP_pos).mp (Nat.ceil_le.mp hIcc.1)
        linarith
      · have := (le_div_iff₀ hP_pos).mp
          ((Nat.cast_le.mpr hIcc.2).trans (Nat.floor_le (by positivity)))
        linarith
    have hbdry_sum_bd :
        (Real.log x / x) *
          |∑ q ∈ Q_bdry, ∑ p_last ∈ innerNat q,
            f (Fin.snoc (fun i => logBase x (q i)) (logBase x p_last))| < η / 8 := by
      have hcard_bd : ∀ q ∈ Q_bdry, ((innerNat q).card : ℝ) ≤
          6 * x / (ε * Real.log x) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
        intro q hq
        have ⟨hq_all, _, _, hPq_hi⟩ := Finset.mem_filter.mp hq
        have hP_pos : 0 < ∏ i : Fin r, (q i : ℝ) := Finset.prod_pos fun i _ =>
          Nat.cast_pos.mpr (hP_eps_mem _ (Fintype.mem_piFinset.mp hq_all i)).1.pos
        have hqm := hP_eps_mem _ (Fintype.mem_piFinset.mp hq_all ⟨r - 1, by omega⟩)
        have hy : x ^ ε / 2 ≤ x / ∏ i : Fin r, (q i : ℝ) := by
          rw [le_div_iff₀ hP_pos]
          nlinarith [mul_le_mul_of_nonneg_left hqm.2.1.le hP_pos.le]
        have hLy : (ε / 2) * Real.log x ≤ Real.log (x / ∏ i : Fin r, (q i : ℝ)) :=
          hlog_half.trans (Real.log_le_log (by positivity) hy)
        have hsub : innerNat q ⊆
            (Finset.Icc ⌈x / ∏ i : Fin r, (q i : ℝ)⌉₊
              ⌊2 * (x / ∏ i : Fin r, (q i : ℝ))⌋₊).filter Nat.Prime := by
          rw [← mul_div_assoc]
          exact Finset.filter_subset _ _
        have h1 := hY_icc (x / ∏ i : Fin r, (q i : ℝ)) (le_trans (by linarith) hy)
        calc ((innerNat q).card : ℝ)
            ≤ 3 * (x / ∏ i : Fin r, (q i : ℝ)) / Real.log (x / ∏ i : Fin r, (q i : ℝ)) :=
              le_trans (by exact_mod_cast Finset.card_le_card hsub) h1
          _ ≤ 3 * (x / ∏ i : Fin r, (q i : ℝ)) / ((ε / 2) * Real.log x) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hLy
          _ = 6 * x / (ε * Real.log x) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
              field_simp
              ring
      have hmass_bd : ∑ q ∈ Q_bdry, (∏ i : Fin r, (q i : ℝ))⁻¹ ≤
          C_mert ^ m * (6 / (ε * Real.log x)) := by
        have h := sum_inv_boundary_le m (x := x) (z := x ^ ε) (C := C_mert)
          (L := (ε / 2) * Real.log x) (Y := Y_icc) P_eps Q_bdry hxpos
          (fun p hp => ⟨(hP_eps_mem p hp).1, (hP_eps_mem p hp).2.1⟩) hY_icc
          ⟨by linarith, hxeps_pos⟩ (mul_pos (by linarith) hlogx) hlog_half
          (fun q hq => by
            have ⟨hq_all, _, hlo, hhi⟩ := Finset.mem_filter.mp hq
            exact ⟨Fintype.mem_piFinset.mp hq_all, hlo, hhi⟩)
          hmert_le
        refine h.trans_eq ?_
        field_simp
        ring
      have hbd1 : |∑ q ∈ Q_bdry, ∑ p_last ∈ innerNat q,
            f (Fin.snoc (fun i => logBase x (q i)) (logBase x p_last))| ≤
          Mf * (6 * x / (ε * Real.log x)) * (C_mert ^ m * (6 / (ε * Real.log x))) := by
        have hstep : ∀ q ∈ Q_bdry, |∑ p_last ∈ innerNat q,
              f (Fin.snoc (fun i => logBase x (q i)) (logBase x p_last))| ≤
            Mf * (6 * x / (ε * Real.log x)) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
          intro q hq
          have hq_all := (Finset.mem_filter.mp hq).1
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_card_nsmul _ _ Mf fun p hp => ?_).trans ?_
          · have h := hmemNat q hq_all p hp
            exact hf_bd_tup q hq_all p h.1 h.2
          · rw [nsmul_eq_mul]
            refine (mul_le_mul_of_nonneg_right (hcard_bd q hq) hMf_pos.le).trans_eq ?_
            ring
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans ?_)
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hmass_bd (by positivity)
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbd1 hlxx) (lt_of_eq_of_lt ?_ herr_bdry)
      ring
    -- 2. Interior terms `q ∈ Q_int`
    have hint : ∀ q ∈ Q_int,
        |Real.log x / x * (∑ p_last ∈ innerNat q,
            f (Fin.snoc (fun i => logBase x (q i)) (logBase x p_last)))
          - g (fun i => logBase x (q i)) * (∏ i : Fin r, (q i : ℝ))⁻¹|
        ≤ Real.log x / x * Mf + (5 * η / (32 * W)) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
      intro q hq
      have ⟨hq_all, hq_mono, hlt⟩ := Finset.mem_filter.mp hq
      have hq_mem : ∀ i, q i ∈ P_eps := Fintype.mem_piFinset.mp hq_all
      have hP_pos : 0 < ∏ i : Fin r, (q i : ℝ) := Finset.prod_pos fun i _ =>
        Nat.cast_pos.mpr (hP_eps_mem _ (hq_mem i)).1.pos
      have hP2 : (2 : ℝ) ≤ ∏ i : Fin r, (q i : ℝ) := by
        have h1 : q ⟨0, hr_pos⟩ ≤ ∏ i : Fin r, q i := Finset.single_le_prod'
          (fun i _ => (hP_eps_mem _ (hq_mem i)).1.one_le) (Finset.mem_univ _)
        have h2 : 2 ≤ ∏ i : Fin r, q i :=
          (hP_eps_mem _ (hq_mem ⟨0, hr_pos⟩)).1.two_le.trans h1
        exact_mod_cast h2
      have hqm := hP_eps_mem _ (hq_mem ⟨r - 1, by omega⟩)
      set y : ℝ := x / ∏ i : Fin r, (q i : ℝ) with hydef
      have hy_pos : 0 < y := div_pos hxpos hP_pos
      have hy_gt : 2 * (q ⟨r - 1, by omega⟩ : ℝ) < y := by
        rw [hydef, lt_div_iff₀ hP_pos]
        nlinarith
      have hy_eps : x ^ ε ≤ y := by linarith [hqm.2.1]
      have hy_half : y ≤ x / 2 := div_le_div_of_nonneg_left hxpos.le two_pos hP2
      set t : Fin r → ℝ := fun i => logBase x (q i) with htdef
      have hsum_t : ∑ i, t i = Real.log (∏ i : Fin r, (q i : ℝ)) / Real.log x := by
        rw [Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hP_eps_mem _ (hq_mem i)).1.ne_zero),
          Finset.sum_div]
        rfl
      have hlast : 1 - ∑ i, t i = Real.log y / Real.log x := by
        rw [hsum_t, hydef, Real.log_div hxpos.ne' hP_pos.ne', sub_div, div_self hlogx.ne']
      have hLy : ε * Real.log x ≤ Real.log y := by
        rw [← Real.log_rpow hxpos]
        exact Real.log_le_log hxeps_pos hy_eps
      have hLy_pos : 0 < Real.log y := lt_of_lt_of_le (mul_pos hε hlogx) hLy
      have hlast_ge : ε ≤ 1 - ∑ i, t i := by
        rw [hlast, le_div_iff₀ hlogx]
        exact hLy
      have ht_nonneg : ∀ i, 0 ≤ t i := fun i =>
        logBase_nonneg hx1 (hP_eps_mem _ (hq_mem i)).1.one_le
      have ht_le : ∀ i, t i ≤ 1 := fun i =>
        (logBase_le_iff_le_rpow hx1 (hP_eps_mem _ (hq_mem i)).1.one_le).mpr
          (by rw [Real.rpow_one]; exact (hP_eps_mem _ (hq_mem i)).2.2)
      have hext_mem : simplexExtend 1 t ∈ K' := by
        intro j _
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [simplexExtend_last]
          exact ⟨by linarith,
            by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg i]⟩
        · rw [simplexExtend_castSucc]
          exact ⟨ht_nonneg i, ht_le i⟩
      have hg_eq : g t = f (simplexExtend 1 t) * (Real.log x / Real.log y) := by
        dsimp only [g]
        rw [simplexExtend_last, max_eq_left hlast_ge, hlast, div_div_eq_mul_div, mul_div_assoc]
      have hF0 : |f (simplexExtend 1 t)| ≤ Mf := hMf_bd _ hext_mem
      have hIoc_sub : innerIoc q ⊆ innerNat q := by
        intro p hp
        have ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
        have ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
        have hyp : y < p := (Nat.floor_lt hy_pos.le).mp hlo
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hyp.le, hhi⟩, hpp⟩, ?_⟩
        have : (q ⟨r - 1, by omega⟩ : ℝ) < p := by
          linarith [Nat.cast_nonneg (α := ℝ) (q ⟨r - 1, by omega⟩)]
        exact_mod_cast this
      have hE : (innerNat q \ innerIoc q).card ≤ 1 := by
        refine (Finset.card_le_card (t := {⌊y⌋₊}) fun p hp => ?_).trans (Finset.card_singleton _).le
        have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
        have ⟨hIcc, hpp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
        have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
        have hge : ⌊y⌋₊ ≤ p := Nat.floor_le_of_le (Nat.ceil_le.mp hlo)
        rw [Finset.mem_singleton]
        by_contra hne
        exact h2 (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hge (Ne.symm hne), hhi⟩, hpp⟩)
      have hEbd : |∑ p ∈ innerNat q \ innerIoc q, f (Fin.snoc t (logBase x p))| ≤ Mf := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ Mf fun p hp => ?_).trans ?_
        · have h := hmemNat q hq_all p (Finset.mem_sdiff.mp hp).1
          exact hf_bd_tup q hq_all p h.1 h.2
        · rw [nsmul_eq_mul]
          exact mul_le_of_le_one_left hMf_pos.le (by exact_mod_cast hE)
      have hclose : ∀ p ∈ innerIoc q,
          |f (Fin.snoc t (logBase x p)) - f (simplexExtend 1 t)| ≤ η / (16 * W / ε) := by
        intro p hp
        have ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
        have ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
        have hyp : y < p := (Nat.floor_lt hy_pos.le).mp hlo
        have hp2 : (p : ℝ) ≤ 2 * y := by
          have : (p : ℝ) ≤ 2 * x / ∏ i : Fin r, (q i : ℝ) :=
            (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
          rwa [mul_div_assoc] at this
        have hppos : (0 : ℝ) < p := hy_pos.trans hyp
        have h1 : Real.log y / Real.log x ≤ logBase x p :=
          div_le_div_of_nonneg_right (Real.log_le_log hy_pos hyp.le) hlogx.le
        have h2 : logBase x p ≤ Real.log y / Real.log x + Real.log 2 / Real.log x := by
          unfold logBase
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hlogx.le
          rw [add_comm, ← Real.log_mul two_ne_zero hy_pos.ne']
          exact Real.log_le_log hppos hp2
        have h3 : Real.log 2 / Real.log x < ρ :=
          (div_lt_iff₀ hlogx).mpr (by linarith [(div_lt_iff₀ hρ_pos).mp hlogx_gt])
        have hpx : (p : ℝ) ≤ x := by linarith
        have hsnoc_mem : (Fin.snoc t (logBase x p) : Fin (r + 1) → ℝ) ∈ K' := by
          intro j _
          refine Fin.lastCases ?_ (fun i => ?_) j
          · rw [Fin.snoc_last]
            exact ⟨logBase_nonneg hx1 hpp.one_le,
              (logBase_le_iff_le_rpow hx1 hpp.one_le).mpr (by rwa [Real.rpow_one])⟩
          · rw [Fin.snoc_castSucc]
            exact ⟨ht_nonneg i, ht_le i⟩
        have hd : dist (Fin.snoc t (logBase x p) : Fin (r + 1) → ℝ) (simplexExtend 1 t) < ρ := by
          rw [dist_pi_lt_iff hρ_pos]
          intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · rw [Fin.snoc_last, simplexExtend_last, hlast, Real.dist_eq, abs_lt]
            constructor <;> linarith
          · rw [Fin.snoc_castSucc, simplexExtend_castSucc, dist_self]
            exact hρ_pos
        exact (hρ _ hsnoc_mem _ hext_mem hd).le
      have hIoc_eq : innerIoc q = (Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime := by
        rw [hydef, ← mul_div_assoc]
      have hcount : |Real.log y / y * ((innerIoc q).card : ℝ) - 1| < δ_pnt := by
        rw [← Real.dist_eq, hIoc_eq]
        exact hY_pnt y (hxeps_pnt.trans hy_eps)
      set c : ℝ := ((innerIoc q).card : ℝ) with hcdef
      have hc_nn : 0 ≤ c := Nat.cast_nonneg _
      have hR_nn : 0 ≤ Real.log x / Real.log y := div_nonneg hlogx.le hLy_pos.le
      have hratio : Real.log x / Real.log y ≤ 1 / ε := by
        rw [div_le_div_iff₀ hLy_pos hε]
        linarith
      have hκ_nn : 0 ≤ Real.log y / y * c := mul_nonneg (div_nonneg hLy_pos.le hy_pos.le) hc_nn
      have hκ_le : Real.log y / y * c ≤ 3 / 2 := by
        have h1 := (abs_lt.mp hcount).2
        have h2 : δ_pnt ≤ 1 / 2 := min_le_right _ _
        linarith
      have hkey : Real.log x / x * c =
          (Real.log x / Real.log y) * (Real.log y / y * c) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
        have hxP : y * ∏ i : Fin r, (q i : ℝ) = x := div_mul_cancel₀ _ hP_pos.ne'
        have e1 : (Real.log x / Real.log y) * (Real.log y / y * c) = Real.log x / y * c := by
          rw [← mul_assoc, div_mul_div_cancel₀ hLy_pos.ne']
        have e2 : Real.log x / y * (∏ i : Fin r, (q i : ℝ))⁻¹ = Real.log x / x := by
          rw [← div_eq_mul_inv, div_div, hxP]
        rw [e1, mul_right_comm, e2]
      have hA : |Real.log x / x *
            (∑ p ∈ innerIoc q, f (Fin.snoc t (logBase x p)) - c * f (simplexExtend 1 t))| ≤
          3 * η / (32 * W) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
        have h1 : |∑ p ∈ innerIoc q, f (Fin.snoc t (logBase x p)) - c * f (simplexExtend 1 t)| ≤
            c * (η / (16 * W / ε)) := by
          have h2 : ∑ p ∈ innerIoc q, f (Fin.snoc t (logBase x p)) - c * f (simplexExtend 1 t) =
              ∑ p ∈ innerIoc q, (f (Fin.snoc t (logBase x p)) - f (simplexExtend 1 t)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [h2]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_card_nsmul _ _ _ hclose).trans_eq (nsmul_eq_mul _ _))
        rw [abs_mul, abs_of_nonneg hlxx]
        calc Real.log x / x *
              |∑ p ∈ innerIoc q, f (Fin.snoc t (logBase x p)) - c * f (simplexExtend 1 t)|
            ≤ Real.log x / x * (c * (η / (16 * W / ε))) := mul_le_mul_of_nonneg_left h1 hlxx
          _ = (Real.log x / Real.log y) * (Real.log y / y * c) * (η / (16 * W / ε)) *
                (∏ i : Fin r, (q i : ℝ))⁻¹ := by
              rw [← mul_assoc, hkey]
              ring
          _ ≤ (1 / ε) * (3 / 2) * (η / (16 * W / ε)) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul hratio hκ_le hκ_nn (by positivity)) ?_) (inv_nonneg.mpr hP_pos.le)
              exact (div_pos hη (by positivity)).le
          _ = 3 * η / (32 * W) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
              field_simp
              ring
      have hB : |f (simplexExtend 1 t) * (Real.log x / Real.log y) * (Real.log y / y * c - 1) *
            (∏ i : Fin r, (q i : ℝ))⁻¹| ≤ η / (16 * W) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hR_nn, abs_of_nonneg (inv_nonneg.mpr hP_pos.le)]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hP_pos.le)
        calc |f (simplexExtend 1 t)| * (Real.log x / Real.log y) * |Real.log y / y * c - 1|
            ≤ Mf * (1 / ε) * (η / (16 * (Mf / ε) * W)) :=
              mul_le_mul (mul_le_mul hF0 hratio hR_nn hMf_pos.le)
                (hcount.le.trans (min_le_left _ _)) (abs_nonneg _)
                (mul_nonneg hMf_pos.le (by positivity))
          _ = η / (16 * W) := by
              field_simp
      have hdecomp : Real.log x / x * (∑ p ∈ innerNat q, f (Fin.snoc t (logBase x p)))
            - g t * (∏ i : Fin r, (q i : ℝ))⁻¹ =
          Real.log x / x * (∑ p ∈ innerNat q \ innerIoc q, f (Fin.snoc t (logBase x p))) +
          Real.log x / x *
            (∑ p ∈ innerIoc q, f (Fin.snoc t (logBase x p)) - c * f (simplexExtend 1 t)) +
          f (simplexExtend 1 t) * (Real.log x / Real.log y) * (Real.log y / y * c - 1) *
            (∏ i : Fin r, (q i : ℝ))⁻¹ := by
        have h1 : Real.log x / x * c * f (simplexExtend 1 t) =
            f (simplexExtend 1 t) * (Real.log x / Real.log y) * (Real.log y / y * c) *
              (∏ i : Fin r, (q i : ℝ))⁻¹ := by
          rw [hkey]
          ring
        rw [← Finset.sum_sdiff hIoc_sub, hg_eq]
        linear_combination h1
      rw [hdecomp]
      refine (abs_add_three _ _ _).trans ?_
      have hS_E : |Real.log x / x * (∑ p ∈ innerNat q \ innerIoc q, f (Fin.snoc t (logBase x p)))| ≤
          Real.log x / x * Mf := by
        rw [abs_mul, abs_of_nonneg hlxx]
        exact mul_le_mul_of_nonneg_left hEbd hlxx
      refine (add_le_add (add_le_add hS_E hA) hB).trans_eq ?_
      ring_nf
    -- 3. Assemble
    have hcard_int : (Q_int.card : ℝ) ≤ x ^ (1 - ε) * C_mert ^ r := by
      have h1 : ∀ q ∈ Q_int, (1 : ℝ) ≤ x ^ (1 - ε) * (∏ i : Fin r, (q i : ℝ))⁻¹ := by
        intro q hq
        have ⟨hq_all, _, hlt⟩ := Finset.mem_filter.mp hq
        have hP_pos : 0 < ∏ i : Fin r, (q i : ℝ) := Finset.prod_pos fun i _ =>
          Nat.cast_pos.mpr (hP_eps_mem _ (Fintype.mem_piFinset.mp hq_all i)).1.pos
        have hqm := hP_eps_mem _ (Fintype.mem_piFinset.mp hq_all ⟨r - 1, by omega⟩)
        rw [← div_eq_mul_inv, one_le_div hP_pos, Real.rpow_sub hxpos, Real.rpow_one,
          le_div_iff₀ hxeps_pos]
        nlinarith [mul_le_mul_of_nonneg_left hqm.2.1.le hP_pos.le]
      calc (Q_int.card : ℝ) = ∑ _q ∈ Q_int, (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ q ∈ Q_int, x ^ (1 - ε) * (∏ i : Fin r, (q i : ℝ))⁻¹ := Finset.sum_le_sum h1
        _ = x ^ (1 - ε) * ∑ q ∈ Q_int, (∏ i : Fin r, (q i : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ x ^ (1 - ε) * C_mert ^ r := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ hsum_inv_Q) (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity
    have hint_sum : |Real.log x / x * (∑ q ∈ Q_int, ∑ p_last ∈ innerNat q,
            f (Fin.snoc (fun i => logBase x (q i)) (logBase x p_last)))
          - ∑ q ∈ Q_int, g (fun i => logBase x (q i)) * (∏ i : Fin r, (q i : ℝ))⁻¹|
        < η / 8 + 5 * η / 32 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hint)) ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      refine add_lt_add_of_lt_of_le ?_ ?_
      · refine lt_of_le_of_lt ?_ herr_ioc
        have h1 : (Q_int.card : ℝ) ≤ 2 * x ^ (1 - ε) * C_mert ^ r := by
          have : 0 ≤ x ^ (1 - ε) * C_mert ^ r :=
            mul_nonneg (by positivity) (pow_nonneg hC_mert_pos.le _)
          linarith
        refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg hlxx hMf_pos.le)).trans_eq ?_
        ring
      · have h1 : ∑ q ∈ Q_int, (∏ i : Fin r, (q i : ℝ))⁻¹ ≤ W :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity) hsum_inv_Q
        refine (mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) (by positivity))).trans_eq ?_
        field_simp
    rw [Real.dist_eq, sub_zero]
    change |Real.log x / x * (∑ p ∈ primeOrderedTuples x ε (r + 1), f (fun i => logBase x (p i)))
      - ∑ q ∈ Q_int, g (fun i => logBase x (q i)) * (∏ i : Fin r, (q i : ℝ))⁻¹| < η
    rw [hreindex, Finset.sum_union hdisj_Q, mul_add, add_sub_right_comm]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul (Real.log x / x), abs_of_nonneg hlxx]
    linarith

end GEHPrimeGaps.Sieve
