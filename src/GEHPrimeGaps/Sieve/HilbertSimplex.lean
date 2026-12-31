/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Combinatorial and simplex preliminaries for the Hilbert-space variance identity

This module provides:
1. **Polymath8b Lemma 4.4 (eq. (68))**: for `r ≥ 1` and positive reals `t : Fin r → ℝ`,
   `(∏ i, t i)⁻¹ = ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, (∑ j : Fin r with i ≤ j, t (σ j))⁻¹`.
2. **Finite-difference operators** `diffOp` and `iterDiffOp`, together with their commutativity,
   `S_r`-symmetry, linearity, differentiability, `C^n`-regularity, and joint continuity.
3. **Simplex geometry and `S_r`-symmetrization**: the hyperplane extension `simplexExtend`,
   the open simplex `fullSimplex`, the ordered simplex `orderedSimplex`, the measure-preserving
   permutation action `permMap`, and the `ENNReal` symmetrization identity connecting the ordered
   simplex integral (Polymath8b eq. (67)) to the full simplex integral with descending-tail-sum
   weights.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace GEHPrimeGaps.Sieve

/-! ### 1. Lemma 4.4 (eq. (68)) -/

section Lemma44

/-- Extend a permutation `τ : Equiv.Perm (Fin r)` and a choice `k : Fin (r + 1)` to a permutation
of `Fin (r + 1)` sending `0 ↦ k` and `i.succ ↦ k.succAbove (τ i)`. -/
def permOfSucc {r : ℕ} (k : Fin (r + 1)) (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) :=
  (Equiv.Perm.decomposeFin.symm (k, τ))

private lemma lemma_4_4_aux :
    ∀ {r : ℕ} (t : Fin r → ℝ), (∀ i, 0 < t i) →
      (∏ i : Fin r, t i)⁻¹ =
        ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, (∑ j : Fin r with i ≤ j, t (σ j))⁻¹
  | 0, _, _ => by simp
  | r + 1, t, ht => by
    have hsum_pos : 0 < ∑ j : Fin (r + 1), t j :=
      Finset.sum_pos (fun j _ => ht j) Finset.univ_nonempty
    have hprod_pos : 0 < ∏ j : Fin (r + 1), t j :=
      Finset.prod_pos (fun j _ => ht j)
    -- Reindex the sum over `Equiv.Perm (Fin (r + 1))` via `Equiv.Perm.decomposeFin.symm`.
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    have hterm : ∀ (k : Fin (r + 1)) (τ : Equiv.Perm (Fin r)),
        ∏ i : Fin (r + 1),
            (∑ j : Fin (r + 1) with i ≤ j,
              t (Equiv.Perm.decomposeFin.symm (k, τ) j))⁻¹ =
          (∑ j : Fin (r + 1), t j)⁻¹ *
            ∏ i : Fin r, (∑ j : Fin r with i ≤ j, t (Equiv.swap 0 k (τ j).succ))⁻¹ := by
      intro k τ
      rw [Fin.prod_univ_succ]
      congr 1
      · congr 1
        have hfilt : Finset.univ.filter (fun j : Fin (r + 1) => (0 : Fin (r + 1)) ≤ j) =
            Finset.univ := by
          ext j; simp
        rw [hfilt]
        exact Equiv.sum_comp (Equiv.Perm.decomposeFin.symm (k, τ)) t
      · refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        refine Finset.sum_bij (fun (j : Fin (r + 1)) (hj : j ∈ Finset.univ.filter (i.succ ≤ ·)) =>
          Fin.pred j (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ne_of_gt (lt_of_lt_of_le (Fin.succ_pos i) hj))) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [← Fin.succ_le_succ_iff, Fin.succ_pred]
          exact hj
        · intro j₁ hj₁ j₂ hj₂ heq
          have := congrArg Fin.succ heq
          simpa [Fin.succ_pred] using this
        · intro j' hj'
          refine ⟨j'.succ, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
          exact Fin.succ_le_succ_iff.mpr hj'
        · intro j hj
          have hjne : j ≠ 0 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ne_of_gt (lt_of_lt_of_le (Fin.succ_pos i) hj)
          have hseq : j = (Fin.pred j hjne).succ := (Fin.succ_pred j hjne).symm
          conv_lhs => rw [hseq]
          rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    simp_rw [hterm, ← Finset.mul_sum]
    have hIH : ∀ k : Fin (r + 1),
        ∑ τ : Equiv.Perm (Fin r),
            ∏ i : Fin r, (∑ j : Fin r with i ≤ j, t (Equiv.swap 0 k (τ j).succ))⁻¹ =
          (∏ j : Fin r, t (Equiv.swap 0 k j.succ))⁻¹ :=
      fun k => (lemma_4_4_aux (fun j => t (Equiv.swap 0 k j.succ))
        (fun j => ht (Equiv.swap 0 k j.succ))).symm
    simp_rw [hIH]
    have hdrop : ∀ k : Fin (r + 1),
        (∏ j : Fin r, t (Equiv.swap 0 k j.succ))⁻¹ = t k * (∏ j : Fin (r + 1), t j)⁻¹ := by
      intro k
      have hk : t k * ∏ j : Fin r, t (Equiv.swap 0 k j.succ) = ∏ j : Fin (r + 1), t j := by
        have hperm := Equiv.prod_comp (Equiv.swap 0 k) t
        rw [Fin.prod_univ_succ] at hperm
        simpa [Equiv.swap_apply_left] using hperm
      have hkp : ∏ j : Fin r, t (Equiv.swap 0 k j.succ) ≠ 0 :=
        ne_of_gt (Finset.prod_pos fun j _ => ht (Equiv.swap 0 k j.succ))
      field_simp [hkp, ne_of_gt hprod_pos]
      linarith
    simp_rw [hdrop, ← Finset.sum_mul]
    field_simp [ne_of_gt hsum_pos, ne_of_gt hprod_pos]

/-- **Polymath8b Lemma 4.4 (eq. (68))**: for any `r ≥ 1` and positive reals `t₁, …, tᵣ`,
`(∏ i, t i)⁻¹ = ∑ σ : Equiv.Perm (Fin r), ∏ i, (∑ j with i ≤ j, t (σ j))⁻¹`. -/
theorem lemma_4_4 {r : ℕ} (_hr : 1 ≤ r) (t : Fin r → ℝ) (ht : ∀ i, 0 < t i) :
    (∏ i : Fin r, t i)⁻¹ =
      ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, (∑ j : Fin r with i ≤ j, t (σ j))⁻¹ :=
  lemma_4_4_aux t ht

/-- `ENNReal` form of Lemma 4.4. -/
theorem lemma_4_4_ennreal {r : ℕ} (hr : 1 ≤ r) (t : Fin r → ℝ) (ht : ∀ i, 0 < t i) :
    ENNReal.ofReal (∏ i : Fin r, t i)⁻¹ =
      ∑ σ : Equiv.Perm (Fin r),
        ENNReal.ofReal (∏ i : Fin r, (∑ j : Fin r with i ≤ j, t (σ j))⁻¹) := by
  rw [lemma_4_4 hr t ht]
  exact ENNReal.ofReal_sum_of_nonneg fun σ _ =>
    Finset.prod_nonneg fun i _ => inv_nonneg.mpr (Finset.sum_nonneg fun j _ => (ht (σ j)).le)

end Lemma44

/-! ### 2. Finite-difference operators -/

section DiffOp

/-- Forward finite-difference operator `(Δ_h F)(x) = F(x + h) - F(x)`. -/
def diffOp (h : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := F (x + h) - F x

/-- Iterated finite-difference operator `Δ_{h₁} ⋯ Δ_{hᵣ} F(x)`. -/
def iterDiffOp : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], F, x => F x
  | h :: hs, F, x => iterDiffOp hs (diffOp h F) x

@[simp] lemma iterDiffOp_nil (F : ℝ → ℝ) (x : ℝ) : iterDiffOp [] F x = F x := rfl

@[simp] lemma iterDiffOp_cons (h : ℝ) (hs : List ℝ) (F : ℝ → ℝ) (x : ℝ) :
    iterDiffOp (h :: hs) F x = iterDiffOp hs (diffOp h F) x := rfl

lemma diffOp_comm (h₁ h₂ : ℝ) (F : ℝ → ℝ) :
    diffOp h₁ (diffOp h₂ F) = diffOp h₂ (diffOp h₁ F) := by
  ext x
  unfold diffOp
  rw [show x + h₁ + h₂ = x + h₂ + h₁ by ring]
  ring

lemma iterDiffOp_append (hs₁ hs₂ : List ℝ) (F : ℝ → ℝ) :
    iterDiffOp (hs₁ ++ hs₂) F = iterDiffOp hs₂ (iterDiffOp hs₁ F) := by
  induction hs₁ generalizing F with
  | nil => rfl
  | cons h hs ih => exact ih (diffOp h F)

lemma iterDiffOp_perm {hs₁ hs₂ : List ℝ} (hperm : hs₁.Perm hs₂) (F : ℝ → ℝ) :
    iterDiffOp hs₁ F = iterDiffOp hs₂ F := by
  induction hperm generalizing F with
  | nil => rfl
  | cons h _ ih => exact ih (diffOp h F)
  | swap h₁ h₂ hs =>
    funext x
    simp only [iterDiffOp_cons]
    rw [diffOp_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ F).trans (ih₂ F)

/-- `S_r`-symmetry of `iterDiffOp` on tuples `Fin r → ℝ`. -/
lemma iterDiffOp_ofFn_comp_perm {r : ℕ} (t : Fin r → ℝ) (σ : Equiv.Perm (Fin r))
    (F : ℝ → ℝ) (x : ℝ) :
    iterDiffOp (List.ofFn (t ∘ σ)) F x = iterDiffOp (List.ofFn t) F x := by
  have hperm : (List.ofFn (t ∘ σ)).Perm (List.ofFn t) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    have h1 : (List.finRange r).map (t ∘ σ) = ((List.finRange r).map σ).map t := by
      simp [List.map_map]
    rw [h1]
    refine List.Perm.map t ?_
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange r)).mpr ?_
    · exact (List.nodup_finRange r).map σ.injective
    · intro j
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm j, σ.apply_symm_apply j⟩
  exact congrFun (iterDiffOp_perm hperm F) x

lemma diffOp_shift (h t : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    diffOp h (fun y => F (y + t)) x = diffOp h F (x + t) := by
  simp only [diffOp]
  congr 1; congr 1; ring

lemma iterDiffOp_shift (hs : List ℝ) (t : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    iterDiffOp hs (fun y => F (y + t)) x = iterDiffOp hs F (x + t) := by
  induction hs generalizing F with
  | nil => rfl
  | cons h hs ih =>
    simp only [iterDiffOp_cons]
    have hfun : diffOp h (fun y => F (y + t)) = fun y => diffOp h F (y + t) := by
      ext y; exact diffOp_shift h t F y
    rw [hfun]
    exact ih (diffOp h F)

lemma diffOp_add (h : ℝ) (F G : ℝ → ℝ) :
    diffOp h (F + G) = diffOp h F + diffOp h G := by
  ext x; simp [diffOp]; ring

lemma diffOp_sub (h : ℝ) (F G : ℝ → ℝ) :
    diffOp h (F - G) = diffOp h F - diffOp h G := by
  ext x; simp [diffOp]; ring

lemma diffOp_const_mul (h c : ℝ) (F : ℝ → ℝ) :
    diffOp h (fun x => c * F x) = fun x => c * diffOp h F x := by
  ext x; simp [diffOp]; ring

lemma iterDiffOp_add (hs : List ℝ) (F G : ℝ → ℝ) (x : ℝ) :
    iterDiffOp hs (F + G) x = iterDiffOp hs F x + iterDiffOp hs G x := by
  induction hs generalizing F G with
  | nil => rfl
  | cons h hs ih =>
    simp only [iterDiffOp_cons, diffOp_add]
    exact ih (diffOp h F) (diffOp h G)

lemma iterDiffOp_sub (hs : List ℝ) (F G : ℝ → ℝ) (x : ℝ) :
    iterDiffOp hs (F - G) x = iterDiffOp hs F x - iterDiffOp hs G x := by
  induction hs generalizing F G with
  | nil => rfl
  | cons h hs ih =>
    simp only [iterDiffOp_cons, diffOp_sub]
    exact ih (diffOp h F) (diffOp h G)

lemma iterDiffOp_const_mul (hs : List ℝ) (c : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    iterDiffOp hs (fun y => c * F y) x = c * iterDiffOp hs F x := by
  induction hs generalizing F with
  | nil => rfl
  | cons h hs ih =>
    simp only [iterDiffOp_cons, diffOp_const_mul]
    exact ih (diffOp h F)

lemma diffOp_of_deriv {F : ℝ → ℝ} (hF : Differentiable ℝ F) (h x : ℝ) :
    deriv (diffOp h F) x = diffOp h (deriv F) x := by
  unfold diffOp
  have h1 : HasDerivAt (fun y => F (y + h)) (deriv F (x + h)) x := by
    have hc := (hF (x + h)).hasDerivAt.comp x ((hasDerivAt_id x).add_const h)
    change HasDerivAt (fun y => F (y + h)) (deriv F (x + h) * 1) x at hc
    simpa only [mul_one] using hc
  have h2 : HasDerivAt F (deriv F x) x := (hF x).hasDerivAt
  exact (h1.sub h2).deriv

lemma deriv_diffOp {F : ℝ → ℝ} (hF : Differentiable ℝ F) (h : ℝ) :
    deriv (diffOp h F) = diffOp h (deriv F) :=
  funext (diffOp_of_deriv hF h)

lemma differentiable_diffOp {F : ℝ → ℝ} (hF : Differentiable ℝ F) (h : ℝ) :
    Differentiable ℝ (diffOp h F) :=
  (hF.comp (differentiable_id.add_const h)).sub hF

lemma deriv_iterDiffOp {F : ℝ → ℝ} (hF : Differentiable ℝ F) (hs : List ℝ) :
    deriv (iterDiffOp hs F) = iterDiffOp hs (deriv F) := by
  induction hs generalizing F with
  | nil => rfl
  | cons h hs ih =>
    simp only [iterDiffOp]
    rw [ih (differentiable_diffOp hF h), deriv_diffOp hF h]

lemma contDiff_diffOp {n : WithTop ℕ∞} {F : ℝ → ℝ} (hF : ContDiff ℝ n F) (h : ℝ) :
    ContDiff ℝ n (diffOp h F) :=
  (ContDiff.comp hF (contDiff_id.add contDiff_const)).sub hF

lemma contDiff_iterDiffOp {n : WithTop ℕ∞} {F : ℝ → ℝ} (hF : ContDiff ℝ n F) (hs : List ℝ) :
    ContDiff ℝ n (iterDiffOp hs F) := by
  induction hs generalizing F with
  | nil => exact hF
  | cons h hs ih => exact ih (contDiff_diffOp hF h)

/-- Joint continuity of `(t, x) ↦ iterDiffOp (List.ofFn t) F x` when `F` is continuous. -/
lemma continuous_iterDiffOp_ofFn {r : ℕ} {F : ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun p : (Fin r → ℝ) × ℝ => iterDiffOp (List.ofFn p.1) F p.2) := by
  induction r generalizing F with
  | zero =>
    change Continuous (F ∘ Prod.snd)
    exact hF.comp continuous_snd
  | succ r ih =>
    have heq : (fun p : (Fin (r + 1) → ℝ) × ℝ => iterDiffOp (List.ofFn p.1) F p.2) =
        fun p =>
          iterDiffOp (List.ofFn (fun i : Fin r => p.1 i.succ)) F (p.2 + p.1 0) -
            iterDiffOp (List.ofFn (fun i : Fin r => p.1 i.succ)) F p.2 := by
      ext ⟨t, x⟩
      rw [List.ofFn_succ, iterDiffOp_cons]
      have hcomm : diffOp (t 0) F = (fun y => F (y + t 0)) - F := rfl
      rw [hcomm, iterDiffOp_sub, iterDiffOp_shift]
    rw [heq]
    have hbase := ih hF
    have htail : Continuous (fun p : (Fin (r + 1) → ℝ) × ℝ => fun i : Fin r => p.1 i.succ) :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst
    refine (hbase.comp (htail.prodMk (continuous_snd.add
        ((continuous_apply 0).comp continuous_fst)))).sub
      (hbase.comp (htail.prodMk continuous_snd))

end DiffOp

/-! ### 3. Simplex geometry, measure-preserving permutations, and `ENNReal` symmetrization -/

section Simplex

/-- Extend `x : Fin n → ℝ` to a point `t : Fin (n + 1) → ℝ` on the hyperplane `∑ i, t i = a`. -/
def simplexExtend (a : ℝ) {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc x (a - ∑ i : Fin n, x i)

@[simp] lemma simplexExtend_castSucc (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    simplexExtend a x i.castSucc = x i := by
  simp [simplexExtend]

@[simp] lemma simplexExtend_last (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    simplexExtend a x (Fin.last n) = a - ∑ i : Fin n, x i := by
  simp [simplexExtend]

lemma sum_simplexExtend (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    ∑ j : Fin (n + 1), simplexExtend a x j = a := by
  rw [Fin.sum_univ_castSucc]
  simp [simplexExtend]

lemma continuous_simplexExtend (a : ℝ) (n : ℕ) :
    Continuous (simplexExtend a (n := n)) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [simplexExtend_last]
    exact continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)
  · simp only [simplexExtend_castSucc]
    exact continuous_apply i

lemma simplexExtend_cons (a t : ℝ) {m : ℕ} (y : Fin m → ℝ) :
    simplexExtend a (Fin.cons t y) = Fin.cons t (simplexExtend (a - t) y) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change simplexExtend a (Fin.cons t y) (0 : Fin (m + 1)).castSucc = t
    rw [simplexExtend_castSucc, Fin.cons_zero]
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · change simplexExtend a (Fin.cons t y) (Fin.last (m + 1)) =
        simplexExtend (a - t) y (Fin.last m)
      simp only [simplexExtend_last, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    · change simplexExtend a (Fin.cons t y) k.succ.castSucc =
        simplexExtend (a - t) y k.castSucc
      rw [simplexExtend_castSucc, simplexExtend_castSucc, Fin.cons_succ]

/-- The open simplex `{x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < a}` corresponding to
`t_1, …, t_{n+1} > 0` with `∑ t_i = a`. -/
def fullSimplex (a : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < a}

lemma mem_fullSimplex_iff_pos (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    x ∈ fullSimplex a n ↔ ∀ j : Fin (n + 1), 0 < simplexExtend a x j := by
  constructor
  · rintro ⟨hx, hsum⟩ j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [simplexExtend_last]; linarith
    · simp only [simplexExtend_castSucc]; exact hx i
  · intro h
    refine ⟨fun i => by simpa using h i.castSucc, ?_⟩
    have := h (Fin.last n)
    simp only [simplexExtend_last] at this
    linarith

lemma isOpen_fullSimplex (a : ℝ) (n : ℕ) : IsOpen (fullSimplex a n) := by
  have heq : fullSimplex a n = ⋂ j : Fin (n + 1), {x | 0 < simplexExtend a x j} := by
    ext x; simp [mem_fullSimplex_iff_pos]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp (continuous_simplexExtend a n))

/-- The open ordered simplex corresponding to `0 < t_1 < ⋯ < t_{n+1}` with `∑ t_i = a`. -/
def orderedSimplex (a : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ j : Fin (n + 1), 0 < simplexExtend a x j) ∧ StrictMono (simplexExtend a x)}

lemma isOpen_orderedSimplex (a : ℝ) (n : ℕ) : IsOpen (orderedSimplex a n) := by
  have hdef : orderedSimplex a n =
      fullSimplex a n ∩ {x : Fin n → ℝ | StrictMono (simplexExtend a x)} := by
    ext x; simp [orderedSimplex, mem_fullSimplex_iff_pos]
  rw [hdef]
  refine (isOpen_fullSimplex a n).inter ?_
  have heq : {x : Fin n → ℝ | StrictMono (simplexExtend a x)} =
      ⋂ p : Fin (n + 1) × Fin (n + 1),
        if p.1 < p.2 then {x | simplexExtend a x p.1 < simplexExtend a x p.2} else Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Prod.forall, StrictMono]
    constructor
    · intro h i j; split_ifs with hij
      · exact h hij
      · trivial
    · intro h i j hij
      have := h i j
      rwa [if_pos hij] at this
  rw [heq]
  refine isOpen_iInter_of_finite fun ⟨i, j⟩ => ?_
  split_ifs
  · exact isOpen_lt ((continuous_apply i).comp (continuous_simplexExtend a n))
      ((continuous_apply j).comp (continuous_simplexExtend a n))
  · exact isOpen_univ

/-- Action of `σ : Equiv.Perm (Fin (n + 1))` on the hyperplane coordinates `Fin n → ℝ`. -/
def permMap (a : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => simplexExtend a x (σ i.castSucc)

/-- Linear part of `permMap a n σ` (equals `permMap 0 n σ`). -/
def permLinearMap (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := permMap 0 n σ
  map_add' x y := by
    ext i
    simp only [permMap, Pi.add_apply]
    refine Fin.lastCases ?_ (fun k => ?_) (σ i.castSucc)
    · simp only [simplexExtend_last, zero_sub, Pi.add_apply, Finset.sum_add_distrib]; ring
    · simp [simplexExtend_castSucc]
  map_smul' c x := by
    ext i
    simp only [permMap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    refine Fin.lastCases ?_ (fun k => ?_) (σ i.castSucc)
    · simp only [simplexExtend_last, zero_sub]
      rw [show ∑ j : Fin n, (c • x) j = c * ∑ j : Fin n, x j by
        simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]]
      ring
    · simp [simplexExtend_castSucc]

lemma simplexExtend_permMap (a : ℝ) {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℝ) :
    simplexExtend a (permMap a n σ x) = simplexExtend a x ∘ σ := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [simplexExtend_last, Function.comp_apply, permMap]
    have htot : ∑ k : Fin (n + 1), simplexExtend a x (σ k) = a := by
      rw [Equiv.sum_comp σ (simplexExtend a x)]
      exact sum_simplexExtend a x
    rw [Fin.sum_univ_castSucc] at htot
    linarith
  · simp [permMap]

lemma permMap_one (a : ℝ) (n : ℕ) (x : Fin n → ℝ) : permMap a n 1 x = x := by
  ext i; simp [permMap]

lemma permMap_mul (a : ℝ) (n : ℕ) (σ τ : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℝ) :
    permMap a n τ (permMap a n σ x) = permMap a n (σ * τ) x := by
  ext i
  simp only [permMap, simplexExtend_permMap, Function.comp_apply, Equiv.Perm.mul_apply]

lemma permMap_eq_linear_add (a : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℝ) :
    permMap a n σ x = permLinearMap n σ x + permMap a n σ 0 := by
  ext i
  simp only [permLinearMap, LinearMap.coe_mk, AddHom.coe_mk, permMap, Pi.add_apply]
  refine Fin.lastCases ?_ (fun k => ?_) (σ i.castSucc)
  · simp only [simplexExtend_last, Pi.zero_apply, Finset.sum_const_zero, sub_zero]; ring
  · simp [simplexExtend_castSucc]

lemma permLinearMap_comp (n : ℕ) (σ τ : Equiv.Perm (Fin (n + 1))) :
    (permLinearMap n τ).comp (permLinearMap n σ) = permLinearMap n (σ * τ) :=
  LinearMap.ext fun x => permMap_mul 0 n σ τ x

lemma permLinearMap_one (n : ℕ) : permLinearMap n 1 = LinearMap.id :=
  LinearMap.ext fun x => permMap_one 0 n x

lemma abs_det_permLinearMap (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    |LinearMap.det (permLinearMap n σ)| = 1 := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    simp [permLinearMap_one]
  | swap_mul τ i j _ ih =>
    have hcomp := permLinearMap_comp n (Equiv.swap i j) τ
    rw [← hcomp, LinearMap.det_comp, abs_mul, ih, one_mul]
    have hinv : (permLinearMap n (Equiv.swap i j)).comp (permLinearMap n (Equiv.swap i j)) =
        LinearMap.id := by
      rw [permLinearMap_comp, Equiv.swap_mul_self, permLinearMap_one]
    have hsq : (LinearMap.det (permLinearMap n (Equiv.swap i j))) ^ 2 = 1 := by
      have := congrArg LinearMap.det hinv
      simpa [LinearMap.det_comp, sq] using this
    exact (sq_eq_one_iff.mp (by rw [sq_abs]; exact hsq)).resolve_right
      (by linarith [abs_nonneg (LinearMap.det (permLinearMap n (Equiv.swap i j)))])

/-- `permMap a n σ` preserves Lebesgue measure on `Fin n → ℝ`. -/
lemma measurePreserving_permMap (a : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (permMap a n σ) volume volume := by
  have hlin : MeasurePreserving (permLinearMap n σ) volume volume := by
    refine ⟨(permLinearMap n σ).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by
      intro h0
      have := abs_det_permLinearMap n σ
      simp [h0] at this)]
    simp [abs_det_permLinearMap]
  have hadd : MeasurePreserving (fun y : Fin n → ℝ => y + permMap a n σ 0) volume volume :=
    measurePreserving_add_right volume (permMap a n σ 0)
  have heq : permMap a n σ = (fun y => y + permMap a n σ 0) ∘ permLinearMap n σ :=
    funext (permMap_eq_linear_add a n σ)
  rw [heq]
  exact hadd.comp hlin

lemma permMap_injective (a : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (permMap a n σ) := by
  intro x y hxy
  have := congrArg (permMap a n σ⁻¹) hxy
  simpa [permMap_mul, permMap_one] using this

lemma permMap_image_orderedSimplex_subset (a : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    permMap a n σ '' orderedSimplex a n ⊆ fullSimplex a n := by
  rintro y ⟨x, hx, rfl⟩
  rw [mem_fullSimplex_iff_pos, simplexExtend_permMap]
  intro j
  exact hx.1 (σ j)

lemma permMap_image_orderedSimplex_disjoint (a : ℝ) (n : ℕ)
    {σ₁ σ₂ : Equiv.Perm (Fin (n + 1))} (hne : σ₁ ≠ σ₂) :
    Disjoint (permMap a n σ₁ '' orderedSimplex a n) (permMap a n σ₂ '' orderedSimplex a n) := by
  rw [Set.disjoint_left]
  rintro y ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩
  have heq : simplexExtend a x₁ ∘ σ₁ = simplexExtend a x₂ ∘ σ₂ := by
    rw [← simplexExtend_permMap, ← simplexExtend_permMap, hy₁, hy₂]
  have hmono₁ : StrictMono (simplexExtend a y ∘ ⇑σ₁⁻¹) := by
    rw [← hy₁, simplexExtend_permMap, Function.comp_assoc]
    simpa [Equiv.Perm.mul_def] using hx₁.2
  have hmono₂ : StrictMono (simplexExtend a y ∘ ⇑σ₂⁻¹) := by
    rw [← hy₂, simplexExtend_permMap, Function.comp_assoc]
    simpa [Equiv.Perm.mul_def] using hx₂.2
  have hpi : σ₁⁻¹ = σ₂⁻¹ := by
    have hcomp : StrictMono ((simplexExtend a y ∘ ⇑σ₂⁻¹) ∘ ⇑(σ₂ * σ₁⁻¹)) := by
      convert hmono₁ using 1
      ext j; simp
    have hperm_mono : StrictMono (σ₂ * σ₁⁻¹ : Equiv.Perm (Fin (n + 1))) := fun j₁ j₂ hj =>
      hmono₂.lt_iff_lt.mp (hcomp hj)
    have hid : σ₂ * σ₁⁻¹ = 1 := by
      have hge : ∀ j : Fin (n + 1), (j : ℕ) ≤ ((σ₂ * σ₁⁻¹) j : ℕ) := by
        intro j
        by_contra hlt
        push Not at hlt
        have hstep : ∀ k : ℕ, (σ₂ * σ₁⁻¹)^[k + 1] j < (σ₂ * σ₁⁻¹)^[k] j := by
          intro k
          induction k with
          | zero => exact hlt
          | succ k ih => simpa [Function.iterate_succ_apply'] using hperm_mono ih
        have hstrict : StrictAnti (fun k : ℕ => (σ₂ * σ₁⁻¹)^[k] j) :=
          strictAnti_nat_of_succ_lt hstep
        exact absurd hstrict.injective (not_injective_infinite_finite _)
      have hsum : ∑ j : Fin (n + 1), ((σ₂ * σ₁⁻¹) j : ℕ) = ∑ j : Fin (n + 1), (j : ℕ) :=
        Equiv.sum_comp (σ₂ * σ₁⁻¹) (fun j : Fin (n + 1) => (j : ℕ))
      have heq_j : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), (j : ℕ) = ((σ₂ * σ₁⁻¹) j : ℕ) :=
        (Finset.sum_eq_sum_iff_of_le (fun (j : Fin (n + 1)) _ => hge j)).mp hsum.symm
      exact Equiv.ext fun j => Fin.ext (heq_j j (Finset.mem_univ j)).symm
    exact (mul_inv_eq_one.mp hid) ▸ rfl
  exact hne (inv_injective hpi)

lemma permMap_image_orderedSimplex_isOpen (a : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    IsOpen (permMap a n σ '' orderedSimplex a n) := by
  have heq : permMap a n σ '' orderedSimplex a n = permMap a n σ⁻¹ ⁻¹' orderedSimplex a n := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [permMap_mul, permMap_one] using hx
    · intro hy
      refine ⟨permMap a n σ⁻¹ y, hy, ?_⟩
      simp [permMap_mul, permMap_one]
  rw [heq]
  have hcont : Continuous (permMap a n σ⁻¹) := by
    have : permMap a n σ⁻¹ = fun y => permLinearMap n σ⁻¹ y + permMap a n σ⁻¹ 0 :=
      funext (permMap_eq_linear_add a n σ⁻¹)
    rw [this]
    exact (permLinearMap n σ⁻¹).continuous_of_finiteDimensional.add continuous_const
  exact (isOpen_orderedSimplex a n).preimage hcont

lemma fullSimplex_diff_biUnion_null (a : ℝ) (n : ℕ) :
    volume (fullSimplex a n \ ⋃ σ : Equiv.Perm (Fin (n + 1)),
      permMap a n σ '' orderedSimplex a n) = 0 := by
  have hsub : fullSimplex a n \
      ⋃ σ : Equiv.Perm (Fin (n + 1)), permMap a n σ '' orderedSimplex a n ⊆
      ⋃ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
        {y : Fin n → ℝ | simplexExtend a y p.1.1 = simplexExtend a y p.1.2} := by
    rintro y ⟨hy, hnot⟩
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnone
    have hinj : Function.Injective (simplexExtend a y) := by
      intro i j hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hnone ⟨(i, j), h⟩)
      · exact h
      · exact absurd hij.symm (hnone ⟨(j, i), h⟩)
    let τ : Equiv.Perm (Fin (n + 1)) := Tuple.sort (simplexExtend a y)
    have hmono : StrictMono (simplexExtend a y ∘ τ) :=
      (Tuple.monotone_sort (simplexExtend a y)).strictMono_of_injective
        (hinj.comp τ.injective)
    have hmem : permMap a n τ y ∈ orderedSimplex a n := by
      refine ⟨fun j => ?_, ?_⟩
      · rw [simplexExtend_permMap]; exact (mem_fullSimplex_iff_pos a y).mp hy (τ j)
      · rw [simplexExtend_permMap]; exact hmono
    apply hnot
    refine Set.mem_iUnion.mpr ⟨τ⁻¹, permMap a n τ y, hmem, ?_⟩
    simp [permMap_mul, permMap_one]
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun ⟨⟨i, j⟩, hij⟩ => ?_
  -- Each equality locus `{y | simplexExtend a y i = simplexExtend a y j}`
  -- is a proper affine subspace.
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => simplexExtend 0 y i - simplexExtend 0 y j
      map_add' := fun x y => by
        have hadd : ∀ k : Fin (n + 1),
            simplexExtend 0 (x + y) k = simplexExtend 0 x k + simplexExtend 0 y k := by
          intro k
          refine Fin.lastCases ?_ (fun m => ?_) k
          · simp [simplexExtend_last, Finset.sum_add_distrib]; ring
          · simp [simplexExtend_castSucc]
        rw [hadd i, hadd j]; ring
      map_smul' := fun c x => by
        have hsmul : ∀ k : Fin (n + 1),
            simplexExtend 0 (c • x) k = c * simplexExtend 0 x k := by
          intro k
          refine Fin.lastCases ?_ (fun m => ?_) k
          · simp only [simplexExtend_last, zero_sub]
            rw [show ∑ r : Fin n, (c • x) r = c * ∑ r : Fin n, x r by
              simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]]
            ring
          · simp [simplexExtend_castSucc]
        simp only [RingHom.id_apply, smul_eq_mul, hsmul i, hsmul j]; ring }
  have hne_zero : φ ≠ 0 := by
    intro h0
    have hi_lt : i.val < n := Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)
    let i' : Fin n := ⟨i.val, hi_lt⟩
    have hi_eq : i = i'.castSucc := Fin.ext rfl
    have hval := congrArg (fun f : (Fin n → ℝ) →ₗ[ℝ] ℝ => f (Pi.single i' (1 : ℝ))) h0
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, hi_eq,
      simplexExtend_castSucc, Pi.single_eq_same] at hval
    have hj_cases : j = Fin.last n ∨ ∃ j' : Fin n, j = j'.castSucc := by
      refine Fin.lastCases (Or.inl rfl) (fun j' => Or.inr ⟨j', rfl⟩) j
    rcases hj_cases with hj_eq | ⟨j', hj_eq⟩
    · rw [hj_eq] at hval
      simp only [simplexExtend_last, zero_sub, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte] at hval
      norm_num at hval
    · rw [hj_eq] at hval
      have hjne : j' ≠ i' := by
        intro heq
        have : i = j := by rw [hi_eq, hj_eq, heq]
        exact ne_of_lt hij this
      simp only [simplexExtend_castSucc, Pi.single_eq_of_ne hjne] at hval
      norm_num at hval
  let S : Set (Fin n → ℝ) := {y | simplexExtend a y i = simplexExtend a y j}
  change volume S = 0
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have htrans : S = (fun v => v + y₀) '' (LinearMap.ker φ : Set (Fin n → ℝ)) := by
      ext y
      have hdiff : ∀ k : Fin (n + 1),
          simplexExtend a y k - simplexExtend a y₀ k = simplexExtend 0 (y - y₀) k := by
        intro k
        refine Fin.lastCases ?_ (fun m => ?_) k
        · simp [simplexExtend_last, Finset.sum_sub_distrib]
        · simp [simplexExtend_castSucc]
      constructor
      · intro hy
        refine ⟨y - y₀, ?_, sub_add_cancel y y₀⟩
        change φ (y - y₀) = 0
        change simplexExtend 0 (y - y₀) i - simplexExtend 0 (y - y₀) j = 0
        rw [← hdiff i, ← hdiff j]
        have hyS : simplexExtend a y i = simplexExtend a y j := hy
        have hy0S : simplexExtend a y₀ i = simplexExtend a y₀ j := hy₀
        linarith
      · rintro ⟨v, hv, rfl⟩
        change simplexExtend a (v + y₀) i = simplexExtend a (v + y₀) j
        have hv0 : simplexExtend 0 v i - simplexExtend 0 v j = 0 := hv
        have hi' := hdiff i; have hj' := hdiff j
        simp only [add_sub_cancel_right] at hi' hj'
        have hy0S : simplexExtend a y₀ i = simplexExtend a y₀ j := hy₀
        linarith
    have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
      intro htop
      apply hne_zero
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ LinearMap.ker φ := by rw [htop]; trivial
      exact hv
    rw [htrans]
    have hpre : (fun v => v + y₀) '' (LinearMap.ker φ : Set (Fin n → ℝ)) =
        (fun w => w + (-y₀)) ⁻¹' (LinearMap.ker φ : Set (Fin n → ℝ)) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hw; exact ⟨w + (-y₀), hw, by simp⟩
    rw [hpre, (measurePreserving_add_right volume (-y₀)).measure_preimage
      (LinearMap.ker φ).closed_of_finiteDimensional.measurableSet.nullMeasurableSet]
    exact Measure.addHaar_submodule volume (LinearMap.ker φ) hker_ne_top
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- **`ENNReal` symmetrization identity**: for any `a > 0`, `n : ℕ`, and measurable
`S_{n+1}`-invariant `g : (Fin (n + 1) → ℝ) → ℝ≥0∞`, the ordered simplex integral with weight
`1 / ∏ t_i` equals the full simplex integral with descending-tail-sum weight
`∏ i, (∑ j ≥ i, t_j)⁻¹`. -/
theorem lintegral_orderedSimplex_eq_fullSimplex {a : ℝ} (_ha : 0 < a) (n : ℕ)
    {g : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hg_meas : Measurable g)
    (hg_symm : ∀ (t : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))), g (t ∘ σ) = g t) :
    ∫⁻ x in orderedSimplex a n,
        g (simplexExtend a x) * ENNReal.ofReal (∏ i : Fin (n + 1), simplexExtend a x i)⁻¹ =
      ∫⁻ y in fullSimplex a n,
        g (simplexExtend a y) *
          ENNReal.ofReal
            (∏ i : Fin (n + 1), (∑ j : Fin (n + 1) with i ≤ j, simplexExtend a y j)⁻¹) := by
  let w : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun t => ENNReal.ofReal (∏ i : Fin (n + 1), (∑ j : Fin (n + 1) with i ≤ j, t j)⁻¹)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp <| Finset.measurable_prod _ fun i _ =>
      (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).inv
  -- Step 1: Apply Lemma 4.4 pointwise on `orderedSimplex a n`.
  have h1 :
      ∫⁻ x in orderedSimplex a n,
          g (simplexExtend a x) * ENNReal.ofReal (∏ i : Fin (n + 1), simplexExtend a x i)⁻¹ =
        ∑ σ : Equiv.Perm (Fin (n + 1)),
          ∫⁻ x in orderedSimplex a n,
            g (simplexExtend a x) * w (simplexExtend a x ∘ σ) := by
    rw [← lintegral_finsetSum]
    · refine setLIntegral_congr_fun (isOpen_orderedSimplex a n).measurableSet ?_
      intro x hx
      dsimp only
      rw [lemma_4_4_ennreal (Nat.succ_pos n) (simplexExtend a x) hx.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => rfl
    · intro σ _
      refine (hg_meas.comp (continuous_simplexExtend a n).measurable).mul
        (hw_meas.comp ?_)
      exact measurable_pi_lambda _ fun j =>
        (measurable_pi_apply (σ j)).comp (continuous_simplexExtend a n).measurable
  -- Step 2: Change of variables `y = permMap a n σ x` for each `σ`.
  have h2 : ∀ σ : Equiv.Perm (Fin (n + 1)),
      ∫⁻ x in orderedSimplex a n,
          g (simplexExtend a x) * w (simplexExtend a x ∘ σ) =
        ∫⁻ y in permMap a n σ '' orderedSimplex a n,
          g (simplexExtend a y) * w (simplexExtend a y) := by
    intro σ
    have hmp := measurePreserving_permMap a n σ
    have hpre : permMap a n σ ⁻¹' (permMap a n σ '' orderedSimplex a n) = orderedSimplex a n :=
      Set.preimage_image_eq _ (permMap_injective a n σ)
    let hpermHomeo : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
      { toFun := permMap a n σ
        invFun := permMap a n σ⁻¹
        left_inv := fun x => by simp [permMap_mul, permMap_one]
        right_inv := fun x => by simp [permMap_mul, permMap_one]
        continuous_toFun := by
          have : permMap a n σ = fun x => permLinearMap n σ x + permMap a n σ 0 :=
            funext (permMap_eq_linear_add a n σ)
          rw [this]
          exact (permLinearMap n σ).continuous_of_finiteDimensional.add continuous_const
        continuous_invFun := by
          have : permMap a n σ⁻¹ = fun x => permLinearMap n σ⁻¹ x + permMap a n σ⁻¹ 0 :=
            funext (permMap_eq_linear_add a n σ⁻¹)
          rw [this]
          exact (permLinearMap n σ⁻¹).continuous_of_finiteDimensional.add continuous_const }
    have hind := hmp.setLIntegral_comp_preimage_emb hpermHomeo.measurableEmbedding
      (fun y => g (simplexExtend a y) * w (simplexExtend a y))
      (permMap a n σ '' orderedSimplex a n)
    rw [hpre] at hind
    rw [← hind]
    refine setLIntegral_congr_fun (isOpen_orderedSimplex a n).measurableSet ?_
    intro x _
    simp only [simplexExtend_permMap, hg_symm]
  -- Step 3: Recombine the disjoint union into `fullSimplex a n` up to a null set.
  rw [h1]
  simp_rw [h2]
  rw [← lintegral_biUnion_finset
    (fun σ₁ _ σ₂ _ hne => permMap_image_orderedSimplex_disjoint a n hne)
    (fun σ _ => (permMap_image_orderedSimplex_isOpen a n σ).measurableSet)]
  have hU_eq : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))),
      permMap a n σ '' orderedSimplex a n) =
      ⋃ σ : Equiv.Perm (Fin (n + 1)), permMap a n σ '' orderedSimplex a n := by
    simp
  rw [hU_eq]
  refine setLIntegral_congr ?_
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, fullSimplex_diff_biUnion_null a n⟩
  rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun σ => permMap_image_orderedSimplex_subset a n σ)]
  exact measure_empty

end Simplex

end GEHPrimeGaps.Sieve
