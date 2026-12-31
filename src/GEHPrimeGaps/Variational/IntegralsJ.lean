/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Variational.EvalJ1
public import GEHPrimeGaps.Variational.EvalJ2
public import GEHPrimeGaps.Variational.MeasureHelpers

/-!
# Exact evaluation of `funcJ F_witness`

Reduces `funcJ F_witness = 3 ∫_{x ∈ [0, 3/4]} ∫_{y ∈ [0, 3/4 - x]} (marginalZ F_witness x y)²`
by `(x, y)` swap symmetry to `6 (J1 + ⋯ + J8)` over the eight open subregions of
`{0 < y < x, x + y < 3/4}`, identifies `marginalZ F_witness x y` on each region with the exact
polynomial from `EvalJ1` / `EvalJ2`, and sums their exact rational values to obtain
`funcJ F_witness = 9933190664926733 / 40587440947200`.
-/

@[expose] public section

open MeasureTheory Set

namespace GEHPrimeGaps.Variational

/-! ### Exact `marginalZ` formulas on the 8 regions `J1, …, J8` -/

private lemma mz_J1 {x y : ℝ} (hx1 : 0 < x) (hx2 : x < 1 / 4) (hy1 : 0 < y) (hy2 : y < x) :
    marginalZ F_witness x y =
      (∫ z in (0)..(y), FA y z x) +
      (∫ z in (y)..(x), FA z y x) +
      (∫ z in (x)..(-1 * x + 3 / 4), FA x y z) +
      (∫ z in (-1 * x + 3 / 4)..(-1 * y + 3 / 4), FB x y z) +
      (∫ z in (-1 * y + 3 / 4)..(-1 * x + 5 / 4), FC x y z) +
      (∫ z in (-1 * x + 5 / 4)..(-1 * y + 5 / 4), FU x y z) +
      (∫ z in (-1 * y + 5 / 4)..(-1 * x + -1 * y + 3 / 2), FG x y z) := by
  unfold marginalZ
  have hI : ∀ a b, IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b :=
    F_witness_intervalIntegrable_z x y
  have hmem : ∀ z ∈ Ioo (0 : ℝ) (3 / 2 - x - y), (x, y, z) ∈ simplex3 :=
    fun z hz => ⟨hx1.le, hy1.le, hz.1.le, by linarith [hz.2]⟩
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 3 / 2 - x - y → ∀ z ∈ Ioo a b,
      z ∈ Ioo (0 : ℝ) (3 / 2 - x - y) :=
    fun ha hb z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  set c1 := y with hc1; set c2 := x with hc2; set c3 := -1 * x + 3 / 4 with hc3
  set c4 := -1 * y + 3 / 4 with hc4; set c5 := -1 * x + 5 / 4 with hc5
  set c6 := -1 * y + 5 / 4 with hc6; set c7 := -1 * x + -1 * y + 3 / 2 with hc7
  rw [show 3 / 2 - x - y = c7 by simp [c7]; ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 c1) (hI c1 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c1 c2) (hI c2 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c2 c3) (hI c3 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c3 c4) (hI c4 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c4 c5) (hI c5 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c5 c6) (hI c6 c7)]
  simp only [add_assoc]
  congr 1
  · exact intervalIntegral_congr_Ioo hy1.le fun z hz => by
      rw [F_witness_eq_yzx (hmem z (hsub le_rfl (by linarith) z hz)) hz.2.le hy2.le]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz)) hz.1.le hz.2.le]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) hy2.le hz.1.le]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) hy2.le
        (by linarith [hz.1])]
      exact F_sector_eq_FB (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) hy2.le
        (by linarith [hz.1])]
      exact F_sector_eq_FC (by linarith) (by linarith [hz.1]) (by linarith [hz.2]) hy2.le
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) hy2.le
        (by linarith [hz.1])]
      exact F_sector_eq_FU (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
        (by linarith [hz.1]) hx2
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) hy2.le
        (by linarith [hz.1])]
      exact F_sector_eq_FG (by linarith) (by linarith [hz.1]) hy2.le

private lemma mz_J2 {x y : ℝ} (_hx1 : 1 / 4 < x) (hx2 : x < 3 / 8) (hy1 : 1 / 4 < y) (hy2 : y < x) :
    marginalZ F_witness x y =
      (∫ z in (0)..(y), FA y z x) +
      (∫ z in (y)..(x), FA z y x) +
      (∫ z in (x)..(-1 * x + 3 / 4), FA x y z) +
      (∫ z in (-1 * x + 3 / 4)..(-1 * y + 3 / 4), FB x y z) +
      (∫ z in (-1 * y + 3 / 4)..(-1 * x + -1 * y + 3 / 2), FC x y z) := by
  unfold marginalZ
  have hI : ∀ a b, IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b :=
    F_witness_intervalIntegrable_z x y
  have hmem : ∀ z ∈ Ioo (0 : ℝ) (3 / 2 - x - y), (x, y, z) ∈ simplex3 :=
    fun z hz => ⟨by linarith, by linarith, hz.1.le, by linarith [hz.2]⟩
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 3 / 2 - x - y → ∀ z ∈ Ioo a b,
      z ∈ Ioo (0 : ℝ) (3 / 2 - x - y) :=
    fun ha hb z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  set c1 := y with hc1; set c2 := x with hc2; set c3 := -1 * x + 3 / 4 with hc3
  set c4 := -1 * y + 3 / 4 with hc4; set c5 := -1 * x + -1 * y + 3 / 2 with hc5
  rw [show 3 / 2 - x - y = c5 by simp [c5]; ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 c1) (hI c1 c5)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c1 c2) (hI c2 c5)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c2 c3) (hI c3 c5)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c3 c4) (hI c4 c5)]
  simp only [add_assoc]
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_yzx (hmem z (hsub le_rfl (by linarith) z hz)) hz.2.le hy2.le]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz)) hz.1.le hz.2.le]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) hy2.le hz.1.le]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) hy2.le
        (by linarith [hz.1])]
      exact F_sector_eq_FB (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) hy2.le
        (by linarith [hz.1])]
      exact F_sector_eq_FC (by linarith) (by linarith [hz.1]) (by linarith [hz.2]) hy2.le

private lemma mz_J3 {x y : ℝ} (hx1 : 1 / 4 < x) (hx2 : x < 3 / 8) (hy1 : 0 < y) (hy2 : y < 1 / 4) :
    marginalZ F_witness x y =
      (∫ z in (0)..(y), FA y z x) +
      (∫ z in (y)..(x), FA z y x) +
      (∫ z in (x)..(-1 * x + 3 / 4), FA x y z) +
      (∫ z in (-1 * x + 3 / 4)..(-1 * y + 3 / 4), FB x y z) +
      (∫ z in (-1 * y + 3 / 4)..(-1 * x + 5 / 4), FC x y z) +
      (∫ z in (-1 * x + 5 / 4)..(-1 * x + -1 * y + 3 / 2), FT x y z) := by
  unfold marginalZ
  have hI : ∀ a b, IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b :=
    F_witness_intervalIntegrable_z x y
  have hmem : ∀ z ∈ Ioo (0 : ℝ) (3 / 2 - x - y), (x, y, z) ∈ simplex3 :=
    fun z hz => ⟨by linarith, hy1.le, hz.1.le, by linarith [hz.2]⟩
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 3 / 2 - x - y → ∀ z ∈ Ioo a b,
      z ∈ Ioo (0 : ℝ) (3 / 2 - x - y) :=
    fun ha hb z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  set c1 := y with hc1; set c2 := x with hc2; set c3 := -1 * x + 3 / 4 with hc3
  set c4 := -1 * y + 3 / 4 with hc4; set c5 := -1 * x + 5 / 4 with hc5
  set c6 := -1 * x + -1 * y + 3 / 2 with hc6
  rw [show 3 / 2 - x - y = c6 by simp [c6]; ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 c1) (hI c1 c6)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c1 c2) (hI c2 c6)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c2 c3) (hI c3 c6)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c3 c4) (hI c4 c6)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c4 c5) (hI c5 c6)]
  simp only [add_assoc]
  congr 1
  · exact intervalIntegral_congr_Ioo hy1.le fun z hz => by
      rw [F_witness_eq_yzx (hmem z (hsub le_rfl (by linarith) z hz)) hz.2.le (by linarith)]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz)) hz.1.le hz.2.le]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith) hz.1.le]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FB (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FC (by linarith) (by linarith [hz.1]) (by linarith [hz.2]) (by linarith)
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FT (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
        (by linarith [hz.1]) (by linarith [hz.1]) hx1.le

private lemma mz_J4 {x y : ℝ} (hx1 : 3 / 8 < x) (hx2 : x < 1 / 2)
    (hy1 : 1 / 4 < y) (hy2 : y < 3 / 4 - x) :
    marginalZ F_witness x y =
      (∫ z in (0)..(y), FA y z x) +
      (∫ z in (y)..(-1 * x + 3 / 4), FA z y x) +
      (∫ z in (-1 * x + 3 / 4)..(x), FB z y x) +
      (∫ z in (x)..(-1 * y + 3 / 4), FB x y z) +
      (∫ z in (-1 * y + 3 / 4)..(-1 * x + -1 * y + 3 / 2), FC x y z) := by
  unfold marginalZ
  have hI : ∀ a b, IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b :=
    F_witness_intervalIntegrable_z x y
  have hmem : ∀ z ∈ Ioo (0 : ℝ) (3 / 2 - x - y), (x, y, z) ∈ simplex3 :=
    fun z hz => ⟨by linarith, by linarith, hz.1.le, by linarith [hz.2]⟩
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 3 / 2 - x - y → ∀ z ∈ Ioo a b,
      z ∈ Ioo (0 : ℝ) (3 / 2 - x - y) :=
    fun ha hb z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  set c1 := y with hc1; set c2 := -1 * x + 3 / 4 with hc2; set c3 := x with hc3
  set c4 := -1 * y + 3 / 4 with hc4; set c5 := -1 * x + -1 * y + 3 / 2 with hc5
  rw [show 3 / 2 - x - y = c5 by simp [c5]; ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 c1) (hI c1 c5)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c1 c2) (hI c2 c5)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c2 c3) (hI c3 c5)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c3 c4) (hI c4 c5)]
  simp only [add_assoc]
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_yzx (hmem z (hsub le_rfl (by linarith) z hz)) hz.2.le (by linarith)]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz)) hz.1.le
        (by linarith [hz.2])]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz))
        (by linarith [hz.1]) hz.2.le]
      exact F_sector_eq_FB (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith) hz.1.le]
      exact F_sector_eq_FB (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FC (by linarith) (by linarith [hz.1]) (by linarith [hz.2]) (by linarith)

private lemma mz_J5 {x y : ℝ} (hx1 : 3 / 8 < x) (hx2 : x < 1 / 2)
    (hy1 : 0 < y) (hy2 : y < 1 / 4) :
    marginalZ F_witness x y =
      (∫ z in (0)..(y), FA y z x) +
      (∫ z in (y)..(-1 * x + 3 / 4), FA z y x) +
      (∫ z in (-1 * x + 3 / 4)..(x), FB z y x) +
      (∫ z in (x)..(-1 * y + 3 / 4), FB x y z) +
      (∫ z in (-1 * y + 3 / 4)..(-1 * x + 5 / 4), FC x y z) +
      (∫ z in (-1 * x + 5 / 4)..(-1 * x + -1 * y + 3 / 2), FT x y z) := by
  unfold marginalZ
  have hI : ∀ a b, IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b :=
    F_witness_intervalIntegrable_z x y
  have hmem : ∀ z ∈ Ioo (0 : ℝ) (3 / 2 - x - y), (x, y, z) ∈ simplex3 :=
    fun z hz => ⟨by linarith, hy1.le, hz.1.le, by linarith [hz.2]⟩
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 3 / 2 - x - y → ∀ z ∈ Ioo a b,
      z ∈ Ioo (0 : ℝ) (3 / 2 - x - y) :=
    fun ha hb z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  set c1 := y with hc1; set c2 := -1 * x + 3 / 4 with hc2; set c3 := x with hc3
  set c4 := -1 * y + 3 / 4 with hc4; set c5 := -1 * x + 5 / 4 with hc5
  set c6 := -1 * x + -1 * y + 3 / 2 with hc6
  rw [show 3 / 2 - x - y = c6 by simp [c6]; ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 c1) (hI c1 c6)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c1 c2) (hI c2 c6)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c2 c3) (hI c3 c6)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c3 c4) (hI c4 c6)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c4 c5) (hI c5 c6)]
  simp only [add_assoc]
  congr 1
  · exact intervalIntegral_congr_Ioo hy1.le fun z hz => by
      rw [F_witness_eq_yzx (hmem z (hsub le_rfl (by linarith) z hz)) hz.2.le (by linarith)]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz)) hz.1.le
        (by linarith [hz.2])]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz))
        (by linarith [hz.1]) hz.2.le]
      exact F_sector_eq_FB (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith) hz.1.le]
      exact F_sector_eq_FB (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FC (by linarith) (by linarith [hz.1]) (by linarith [hz.2]) (by linarith)
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FT (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
        (by linarith [hz.1]) (by linarith [hz.1]) (by linarith)

private lemma mz_J6 {x y : ℝ} (hx1 : 1 / 2 < x) (_hx2 : x < 5 / 8)
    (hy1 : x - 1 / 2 < y) (hy2 : y < 3 / 4 - x) :
    marginalZ F_witness x y =
      (∫ z in (0)..(y), FA y z x) +
      (∫ z in (y)..(-1 * x + 3 / 4), FA z y x) +
      (∫ z in (-1 * x + 3 / 4)..(x), FB z y x) +
      (∫ z in (x)..(-1 * y + 3 / 4), FB x y z) +
      (∫ z in (-1 * y + 3 / 4)..(-1 * x + 5 / 4), FC x y z) +
      (∫ z in (-1 * x + 5 / 4)..(3 / 4), FS x y z) +
      (∫ z in (3 / 4)..(-1 * x + -1 * y + 3 / 2), FT x y z) := by
  unfold marginalZ
  have hI : ∀ a b, IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b :=
    F_witness_intervalIntegrable_z x y
  have hmem : ∀ z ∈ Ioo (0 : ℝ) (3 / 2 - x - y), (x, y, z) ∈ simplex3 :=
    fun z hz => ⟨by linarith, by linarith, hz.1.le, by linarith [hz.2]⟩
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 3 / 2 - x - y → ∀ z ∈ Ioo a b,
      z ∈ Ioo (0 : ℝ) (3 / 2 - x - y) :=
    fun ha hb z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let c1 := y; let c2 := -1 * x + 3 / 4; let c3 := x; let c4 := -1 * y + 3 / 4
  let c5 := -1 * x + 5 / 4; let c6 := (3 / 4 : ℝ); let c7 := -1 * x + -1 * y + 3 / 2
  change ∫ z in (0 : ℝ)..(3 / 2 - x - y), F_witness (x, y, z) = _
  rw [show 3 / 2 - x - y = c7 by simp [c7]; ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 c1) (hI c1 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c1 c2) (hI c2 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c2 c3) (hI c3 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c3 c4) (hI c4 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c4 c5) (hI c5 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c5 c6) (hI c6 c7)]
  simp only [c1, c2, c3, c4, c5, c6, c7, add_assoc]
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_yzx (hmem z (hsub le_rfl (by linarith) z hz)) hz.2.le (by linarith)]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz)) hz.1.le
        (by linarith [hz.2])]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz))
        (by linarith [hz.1]) hz.2.le]
      exact F_sector_eq_FB (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith) hz.1.le]
      exact F_sector_eq_FB (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FC (by linarith) (by linarith [hz.1]) (by linarith [hz.2]) (by linarith)
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FS (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
        (by linarith [hz.1]) hz.2
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FT (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
        (by linarith [hz.1]) hz.1.le (by linarith)

private lemma mz_J7 {x y : ℝ} (_hx1 : 1 / 2 < x) (hx2 : x < 5 / 8)
    (hy1 : 0 < y) (hy2 : y < x - 1 / 2) :
    marginalZ F_witness x y =
      (∫ z in (0)..(y), FA y z x) +
      (∫ z in (y)..(-1 * x + 3 / 4), FA z y x) +
      (∫ z in (-1 * x + 3 / 4)..(x), FB z y x) +
      (∫ z in (x)..(-1 * x + 5 / 4), FB x y z) +
      (∫ z in (-1 * x + 5 / 4)..(-1 * y + 3 / 4), FE x y z) +
      (∫ z in (-1 * y + 3 / 4)..(3 / 4), FS x y z) +
      (∫ z in (3 / 4)..(-1 * x + -1 * y + 3 / 2), FT x y z) := by
  unfold marginalZ
  have hI : ∀ a b, IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b :=
    F_witness_intervalIntegrable_z x y
  have hmem : ∀ z ∈ Ioo (0 : ℝ) (3 / 2 - x - y), (x, y, z) ∈ simplex3 :=
    fun z hz => ⟨by linarith, hy1.le, hz.1.le, by linarith [hz.2]⟩
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 3 / 2 - x - y → ∀ z ∈ Ioo a b,
      z ∈ Ioo (0 : ℝ) (3 / 2 - x - y) :=
    fun ha hb z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let c1 := y; let c2 := -1 * x + 3 / 4; let c3 := x; let c4 := -1 * x + 5 / 4
  let c5 := -1 * y + 3 / 4; let c6 := (3 / 4 : ℝ); let c7 := -1 * x + -1 * y + 3 / 2
  change ∫ z in (0 : ℝ)..(3 / 2 - x - y), F_witness (x, y, z) = _
  rw [show 3 / 2 - x - y = c7 by simp [c7]; ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 c1) (hI c1 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c1 c2) (hI c2 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c2 c3) (hI c3 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c3 c4) (hI c4 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c4 c5) (hI c5 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c5 c6) (hI c6 c7)]
  simp only [c1, c2, c3, c4, c5, c6, c7, add_assoc]
  congr 1
  · exact intervalIntegral_congr_Ioo hy1.le fun z hz => by
      rw [F_witness_eq_yzx (hmem z (hsub le_rfl (by linarith) z hz)) hz.2.le (by linarith)]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz)) hz.1.le
        (by linarith [hz.2])]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz))
        (by linarith [hz.1]) hz.2.le]
      exact F_sector_eq_FB (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith) hz.1.le]
      exact F_sector_eq_FB (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FE (by linarith [hz.2]) (by linarith [hz.1])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FS (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
        (by linarith [hz.1]) hz.2
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FT (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
        (by linarith [hz.1]) hz.1.le (by linarith)

private lemma mz_J8 {x y : ℝ} (hx1 : 5 / 8 < x) (_hx2 : x < 3 / 4)
    (hy1 : 0 < y) (hy2 : y < 3 / 4 - x) :
    marginalZ F_witness x y =
      (∫ z in (0)..(y), FA y z x) +
      (∫ z in (y)..(-1 * x + 3 / 4), FA z y x) +
      (∫ z in (-1 * x + 3 / 4)..(-1 * x + 5 / 4), FB z y x) +
      (∫ z in (-1 * x + 5 / 4)..(x), FE z y x) +
      (∫ z in (x)..(-1 * y + 3 / 4), FE x y z) +
      (∫ z in (-1 * y + 3 / 4)..(3 / 4), FS x y z) +
      (∫ z in (3 / 4)..(-1 * x + -1 * y + 3 / 2), FT x y z) := by
  unfold marginalZ
  have hI : ∀ a b, IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b :=
    F_witness_intervalIntegrable_z x y
  have hmem : ∀ z ∈ Ioo (0 : ℝ) (3 / 2 - x - y), (x, y, z) ∈ simplex3 :=
    fun z hz => ⟨by linarith, hy1.le, hz.1.le, by linarith [hz.2]⟩
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 3 / 2 - x - y → ∀ z ∈ Ioo a b,
      z ∈ Ioo (0 : ℝ) (3 / 2 - x - y) :=
    fun ha hb z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let c1 := y; let c2 := -1 * x + 3 / 4; let c3 := -1 * x + 5 / 4; let c4 := x
  let c5 := -1 * y + 3 / 4; let c6 := (3 / 4 : ℝ); let c7 := -1 * x + -1 * y + 3 / 2
  change ∫ z in (0 : ℝ)..(3 / 2 - x - y), F_witness (x, y, z) = _
  rw [show 3 / 2 - x - y = c7 by simp [c7]; ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 c1) (hI c1 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c1 c2) (hI c2 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c2 c3) (hI c3 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c3 c4) (hI c4 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c4 c5) (hI c5 c7)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI c5 c6) (hI c6 c7)]
  simp only [c1, c2, c3, c4, c5, c6, c7, add_assoc]
  congr 1
  · exact intervalIntegral_congr_Ioo hy1.le fun z hz => by
      rw [F_witness_eq_yzx (hmem z (hsub le_rfl (by linarith) z hz)) hz.2.le (by linarith)]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz)) hz.1.le
        (by linarith [hz.2])]
      exact F_sector_eq_FA (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz))
        (by linarith [hz.1]) (by linarith [hz.2])]
      exact F_sector_eq_FB (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_zyx (hmem z (hsub (by linarith) (by linarith) z hz))
        (by linarith [hz.1]) hz.2.le]
      exact F_sector_eq_FE (by linarith) (by linarith [hz.1])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith) hz.1.le]
      exact F_sector_eq_FE (by linarith [hz.2]) (by linarith [hz.1])
  congr 1
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FS (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
        (by linarith [hz.1]) hz.2
  · exact intervalIntegral_congr_Ioo (by linarith) fun z hz => by
      rw [F_witness_eq_xyz (hmem z (hsub (by linarith) (by linarith) z hz)) (by linarith)
        (by linarith [hz.1])]
      exact F_sector_eq_FT (by linarith) (by linarith [hz.1]) (by linarith [hz.2])
        (by linarith [hz.1]) hz.1.le (by linarith)

/-! ### Measurability and bound helpers for `marginalZ F_witness` -/

private lemma measurable_marginalZ :
    Measurable (fun p : ℝ × ℝ => marginalZ F_witness p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => marginalZ F_witness p.1 p.2) =
      (fun p : ℝ × ℝ =>
        (∫ z : ℝ, (Ioc (0 : ℝ) (3 / 2 - p.1 - p.2)).indicator (fun z => F_witness (p.1, p.2, z)) z) -
        (∫ z : ℝ, (Ioc (3 / 2 - p.1 - p.2) (0 : ℝ)).indicator (fun z => F_witness (p.1, p.2, z)) z)) := by
    ext ⟨x, y⟩
    unfold marginalZ
    by_cases h : 0 ≤ 3 / 2 - x - y
    · rw [intervalIntegral.integral_of_le h, Ioc_eq_empty (by linarith : ¬ (3 / 2 - x - y) < 0),
        indicator_empty, integral_zero, sub_zero, integral_indicator measurableSet_Ioc]
    · push Not at h
      rw [intervalIntegral.integral_of_ge h.le, Ioc_eq_empty (by linarith : ¬ (0 : ℝ) < 3 / 2 - x - y),
        indicator_empty, integral_zero, zero_sub, integral_indicator measurableSet_Ioc]
  rw [heq]
  have hfn : Measurable (fun q : (ℝ × ℝ) × ℝ => F_witness (q.1.1, q.1.2, q.2)) :=
    F_witness_measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hs1 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Ioc (0 : ℝ) (3 / 2 - q.1.1 - q.1.2)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).sub
          (measurable_snd.comp measurable_fst)))
  have hs2 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Ioc (3 / 2 - q.1.1 - q.1.2) (0 : ℝ)} :=
    (measurableSet_lt ((measurable_const.sub (measurable_fst.comp measurable_fst)).sub
      (measurable_snd.comp measurable_fst)) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hm1 : Measurable (fun p : ℝ × ℝ =>
      ∫ z : ℝ, (Ioc (0 : ℝ) (3 / 2 - p.1 - p.2)).indicator (fun z => F_witness (p.1, p.2, z)) z) := by
    have : (fun p : ℝ × ℝ =>
        ∫ z : ℝ, (Ioc (0 : ℝ) (3 / 2 - p.1 - p.2)).indicator (fun z => F_witness (p.1, p.2, z)) z) =
        (fun p : ℝ × ℝ => ∫ z : ℝ, {q : (ℝ × ℝ) × ℝ |
          q.2 ∈ Ioc (0 : ℝ) (3 / 2 - q.1.1 - q.1.2)}.indicator
          (fun q => F_witness (q.1.1, q.1.2, q.2)) (p, z)) := by
      ext ⟨x, y⟩; congr 1
    rw [this]
    exact (hfn.indicator hs1).stronglyMeasurable.integral_prod_right'.measurable
  have hm2 : Measurable (fun p : ℝ × ℝ =>
      ∫ z : ℝ, (Ioc (3 / 2 - p.1 - p.2) (0 : ℝ)).indicator (fun z => F_witness (p.1, p.2, z)) z) := by
    have : (fun p : ℝ × ℝ =>
        ∫ z : ℝ, (Ioc (3 / 2 - p.1 - p.2) (0 : ℝ)).indicator (fun z => F_witness (p.1, p.2, z)) z) =
        (fun p : ℝ × ℝ => ∫ z : ℝ, {q : (ℝ × ℝ) × ℝ |
          q.2 ∈ Ioc (3 / 2 - q.1.1 - q.1.2) (0 : ℝ)}.indicator
          (fun q => F_witness (q.1.1, q.1.2, q.2)) (p, z)) := by
      ext ⟨x, y⟩; congr 1
    rw [this]
    exact (hfn.indicator hs2).stronglyMeasurable.integral_prod_right'.measurable
  exact hm1.sub hm2

private lemma abs_marginalZ_le {C : ℝ} (hC : ∀ p, |F_witness p| ≤ C) (x y : ℝ) :
    |marginalZ F_witness x y| ≤ |C| * |3 / 2 - x - y| := by
  unfold marginalZ
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 3 / 2 - x - y) (f := fun z => F_witness (x, y, z)) (C := |C|)
    (fun z _ => Real.norm_eq_abs _ ▸ (hC (x, y, z)).trans (le_abs_self C))
  simpa only [Real.norm_eq_abs, sub_zero] using h

/-! ### Exact evaluation of `funcJ F_witness` via swap symmetry and `J1, …, J8` -/

private lemma funcJ_eq_six_half :
    funcJ F_witness =
      6 * ((∫ x in (0 : ℝ)..(1 / 4), ∫ y in (0 : ℝ)..x, (marginalZ F_witness x y) ^ 2) +
           (∫ x in (1 / 4 : ℝ)..(3 / 8), ∫ y in (0 : ℝ)..x, (marginalZ F_witness x y) ^ 2) +
           (∫ x in (3 / 8 : ℝ)..(1 / 2), ∫ y in (0 : ℝ)..(3 / 4 - x),
              (marginalZ F_witness x y) ^ 2) +
           (∫ x in (1 / 2 : ℝ)..(5 / 8), ∫ y in (0 : ℝ)..(3 / 4 - x),
              (marginalZ F_witness x y) ^ 2) +
           (∫ x in (5 / 8 : ℝ)..(3 / 4), ∫ y in (0 : ℝ)..(3 / 4 - x),
              (marginalZ F_witness x y) ^ 2)) := by
  let g : ℝ × ℝ → ℝ := fun p => (marginalZ F_witness p.1 p.2) ^ 2
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo 0 (3 / 4) ∧ p.2 ∈ Ioo 0 (3 / 4 - p.1)}
  let Txy : Set (ℝ × ℝ) := {p | p ∈ T ∧ p.2 < p.1}
  let Tyx : Set (ℝ × ℝ) := {p | p ∈ T ∧ p.1 < p.2}
  have hmT : MeasurableSet T :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_const.sub continuous_fst))) |>.measurableSet
  have hmTxy : MeasurableSet Txy := hmT.inter (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hmTyx : MeasurableSet Tyx := hmT.inter (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hgm : Measurable g := measurable_marginalZ.pow_const 2
  obtain ⟨C, hC⟩ := F_witness_bounded
  have hg_bdd : ∀ p ∈ T, ‖g p‖ ≤ (2 * |C|) ^ 2 := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hzm : 0 ≤ 3 / 2 - x - y := by linarith
    have hzm2 : 3 / 2 - x - y ≤ 2 := by linarith
    have hmz : |marginalZ F_witness x y| ≤ 2 * |C| := calc
      |marginalZ F_witness x y| ≤ |C| * |3 / 2 - x - y| := abs_marginalZ_le hC x y
      _ = |C| * (3 / 2 - x - y) := by rw [abs_of_nonneg hzm]
      _ ≤ |C| * 2 := by nlinarith [abs_nonneg C]
      _ = 2 * |C| := by ring
    rw [abs_le] at hmz; nlinarith
  have hT_fin : (volume : Measure (ℝ × ℝ)) T < ⊤ := by
    have hsub : T ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      exact ⟨⟨hx0.le, by linarith⟩, ⟨hy0.le, by linarith⟩⟩
    refine (measure_mono hsub).trans_lt ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hgi : Integrable (T.indicator g) volume := by
    rw [integrable_indicator_iff hmT]
    refine (integrableOn_const (C := (2 * |C|) ^ 2) (hs := hT_fin.ne)).mono'
      hgm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hmT]
    filter_upwards with p hp
    exact hg_bdd p hp
  have hT_eq : ∫ p in T, g p =
      ∫ x in (0 : ℝ)..(3 / 4), ∫ y in (0 : ℝ)..(3 / 4 - x), (marginalZ F_witness x y) ^ 2 :=
    setIntegral_2d_eq_iterated hmT hgi (a := 0) (b := 3 / 4) (c := fun _ => 0)
      (d := fun x => 3 / 4 - x) (by norm_num) (fun x hx => by linarith [hx.2])
      (fun _ _ => Iff.rfl)
  have hdiag : (volume : Measure (ℝ × ℝ)) {p | p.1 = p.2} = 0 := by
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.volume_eq_prod, Measure.prod_apply hS]
    simp only [preimage_ofPred_eq,
      show ∀ x : ℝ, {y : ℝ | x = y} = {x} from fun x => by ext y; simp [eq_comm],
      Real.volume_singleton, lintegral_zero]
  have hae : (Txy ∪ Tyx : Set (ℝ × ℝ)) =ᵐ[volume] T := by
    refine Filter.EventuallyEqSet.symm (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null ?_ hdiag
      rintro ⟨x, y⟩ ⟨hp, hnot⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hnot (Or.inr ⟨hp, h⟩)
      · exact hnot (Or.inl ⟨hp, h⟩)
    · rw [sdiff_eq_empty.mpr (union_subset (s := Txy) (t := Tyx) (r := T)
        (fun _ h => h.1) (fun _ h => h.1)), measure_empty]
  have hswap : ∫ p in Tyx, g p = ∫ p in Txy, g p := by
    have hpre : (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) ⁻¹' Txy = Tyx := by
      ext ⟨x, y⟩
      simp only [Txy, Tyx, T, mem_preimage, MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk,
        Equiv.prodComm_apply, Prod.swap_prod_mk, mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, e⟩ => ⟨⟨⟨c, by linarith⟩, ⟨a, by linarith⟩⟩, e⟩,
        fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, e⟩ => ⟨⟨⟨c, by linarith⟩, ⟨a, by linarith⟩⟩, e⟩⟩
    have hmp_swap : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
        (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    have hmp := hmp_swap.setIntegral_preimage_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding g Txy
    rw [hpre] at hmp
    rw [← hmp]
    exact setIntegral_congr_fun hmTyx fun ⟨x, y⟩ _ => by
      simp only [g, MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk, Equiv.prodComm_apply,
        Prod.swap_prod_mk, marginalZ_symm]
  have hJ_half : funcJ F_witness = 6 * ∫ p in Txy, g p := by
    unfold funcJ
    rw [← hT_eq, ← setIntegral_congr_set hae, setIntegral_union (s := Txy) (t := Tyx) (by
        rw [disjoint_left]; rintro p h1 h2; linarith [h1.2, h2.2]) hmTyx
      ((integrable_indicator_iff hmT).mp hgi |>.mono_set (fun _ h => h.1))
      ((integrable_indicator_iff hmT).mp hgi |>.mono_set (fun _ h => h.1)), hswap]
    ring
  rw [hJ_half]
  congr 1
  -- Write `∫ p in Txy, g p` as iterated integral with upper bound `min x (3/4 - x)`
  have hTxy_i : Integrable (Txy.indicator g) volume := by
    rw [integrable_indicator_iff hmTxy]
    exact ((integrable_indicator_iff hmT).mp hgi).mono_set (fun _ h => h.1)
  have hTxy_iter : ∫ p in Txy, g p =
      ∫ x in (0 : ℝ)..(3 / 4), ∫ y in (0 : ℝ)..(min x (3 / 4 - x)), g (x, y) :=
    setIntegral_2d_eq_iterated hmTxy hTxy_i (a := 0) (b := 3 / 4) (c := fun _ => 0)
      (d := fun x => min x (3 / 4 - x)) (by norm_num)
      (fun x hx => le_min hx.1.le (by linarith [hx.2]))
      (fun x y => by
        simp only [Txy, T, mem_ofPred_eq, mem_Ioo, lt_min_iff]
        exact ⟨fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, e⟩ => ⟨⟨a, b⟩, c, e, d⟩,
          fun ⟨⟨a, b⟩, c, e, d⟩ => ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, e⟩⟩)
  rw [hTxy_iter]
  have hIx : ∀ a b, a ∈ Icc (0 : ℝ) (3 / 4) → b ∈ Icc (0 : ℝ) (3 / 4) →
      IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..(min x (3 / 4 - x)), g (x, y)) volume a b := by
    intro a b ha hb
    have hcomp := hTxy_i.integral_prod_left
    have hfun : ∀ x ∈ Ioo (0 : ℝ) (3 / 4),
        (∫ y : ℝ, Txy.indicator g (x, y)) = ∫ y in (0 : ℝ)..(min x (3 / 4 - x)), g (x, y) := by
      intro x hx
      have h0 : ∀ y ∉ Ioo (0 : ℝ) (min x (3 / 4 - x)), Txy.indicator g (x, y) = 0 := by
        intro y hy
        exact indicator_of_notMem (fun (hm : (x, y) ∈ Txy) => hy ⟨hm.1.2.1, lt_min hm.2 hm.1.2.2⟩) _
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (le_min hx.1.le (by linarith [hx.2]))]
      exact intervalIntegral_congr_Ioo (le_min hx.1.le (by linarith [hx.2])) fun y hy =>
        indicator_of_mem (s := Txy) ⟨⟨hx, hy.1, (lt_min_iff.mp hy.2).2⟩, (lt_min_iff.mp hy.2).1⟩ _
    have hio : IntegrableOn (fun x => ∫ y : ℝ, Txy.indicator g (x, y)) (Ioo 0 (3 / 4)) volume :=
      hcomp.integrableOn
    have hio' : IntegrableOn (fun x => ∫ y in (0 : ℝ)..(min x (3 / 4 - x)), g (x, y))
        (Ioo 0 (3 / 4)) volume :=
      hio.congr_fun (fun x hx => hfun x hx) measurableSet_Ioo
    have hi_full : IntervalIntegrable
        (fun x => ∫ y in (0 : ℝ)..(min x (3 / 4 - x)), g (x, y)) volume 0 (3 / 4) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact hio'
    exact hi_full.mono_set ((uIcc_subset_Icc ha hb).trans (by rw [uIcc_of_le (by norm_num)]))
  have hS := fun a b (ha : a ∈ Icc (0 : ℝ) (3 / 4)) (hb : b ∈ Icc (0 : ℝ) (3 / 4)) => hIx a b ha hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hS 0 (1 / 4) (by norm_num) (by norm_num)) (hS (1 / 4) (3 / 4) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hS (1 / 4) (3 / 8) (by norm_num) (by norm_num))
      (hS (3 / 8) (3 / 4) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hS (3 / 8) (1 / 2) (by norm_num) (by norm_num))
      (hS (1 / 2) (3 / 4) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hS (1 / 2) (5 / 8) (by norm_num) (by norm_num))
      (hS (5 / 8) (3 / 4) (by norm_num) (by norm_num))]
  simp only [← add_assoc]
  have hmin1 : ∀ x ∈ Ioo (0 : ℝ) (3 / 8), min x (3 / 4 - x) = x :=
    fun x hx => min_eq_left (by linarith [hx.2])
  have hmin2 : ∀ x ∈ Ioo (3 / 8 : ℝ) (3 / 4), min x (3 / 4 - x) = 3 / 4 - x :=
    fun x hx => min_eq_right (by linarith [hx.1])
  congr 1; congr 1; congr 1; congr 1
  · exact intervalIntegral_congr_Ioo (by norm_num) fun x hx => by
      rw [hmin1 x ⟨hx.1, by linarith [hx.2]⟩]
  · exact intervalIntegral_congr_Ioo (by norm_num) fun x hx => by
      rw [hmin1 x ⟨by linarith [hx.1], hx.2⟩]
  · exact intervalIntegral_congr_Ioo (by norm_num) fun x hx => by
      rw [hmin2 x ⟨hx.1, by linarith [hx.2]⟩]
  · exact intervalIntegral_congr_Ioo (by norm_num) fun x hx => by
      rw [hmin2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · exact intervalIntegral_congr_Ioo (by norm_num) fun x hx => by
      rw [hmin2 x ⟨by linarith [hx.1], hx.2⟩]

/-- Exact value of `funcJ F_witness` (Polymath8b §7.4). -/
theorem funcJ_F_witness : funcJ F_witness = 9933190664926733 / 40587440947200 := by
  have hIy : ∀ x a b, IntervalIntegrable (fun y => (marginalZ F_witness x y) ^ 2) volume a b := by
    intro x a b
    obtain ⟨C, hC⟩ := F_witness_bounded
    have hm : Measurable (fun y : ℝ => (marginalZ F_witness x y) ^ 2) :=
      (measurable_marginalZ.comp (measurable_const.prodMk measurable_id)).pow_const 2
    have hbdd : ∀ y ∈ uIcc a b, ‖(marginalZ F_witness x y) ^ 2‖ ≤
        (|C| * (|3 / 2 - x| + max |a| |b|)) ^ 2 := by
      intro y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hyb : |y| ≤ max |a| |b| := by
        rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr
            ⟨by linarith [neg_abs_le a, neg_abs_le b, le_max_left |a| |b|, le_max_right |a| |b|],
             by linarith [le_abs_self a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|]⟩
      have hmz : |marginalZ F_witness x y| ≤ |C| * (|3 / 2 - x| + max |a| |b|) := calc
        |marginalZ F_witness x y| ≤ |C| * |3 / 2 - x - y| := abs_marginalZ_le hC x y
        _ ≤ |C| * (|3 / 2 - x| + |y|) := by gcongr; exact abs_sub _ _
        _ ≤ |C| * (|3 / 2 - x| + max |a| |b|) := by gcongr
      rw [abs_le] at hmz; nlinarith
    exact ⟨(integrableOn_const (C := (|C| * (|3 / 2 - x| + max |a| |b|)) ^ 2)
        (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
            exact hbdd y (mem_uIcc.mpr (Or.inl ⟨hy.1.le, hy.2⟩))),
      (integrableOn_const (C := (|C| * (|3 / 2 - x| + max |a| |b|)) ^ 2)
        (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
            exact hbdd y (mem_uIcc.mpr (Or.inr ⟨hy.1.le, hy.2⟩)))⟩
  have hInt_slice : ∀ (a b : ℝ) (c d : ℝ → ℝ),
      0 ≤ a → a ≤ b → b ≤ 3 / 4 →
      Continuous c → Continuous d →
      (∀ x ∈ Ioo a b, 0 ≤ c x ∧ c x ≤ d x ∧ d x ≤ 3 / 4 - x) →
      IntervalIntegrable (fun x => ∫ y in c x..d x, (marginalZ F_witness x y) ^ 2) volume a b := by
    intro a b c d _ hab hb hc hd hbd
    obtain ⟨C, hC⟩ := F_witness_bounded
    have hm_int : AEStronglyMeasurable
        (fun x : ℝ => ∫ y in c x..d x, (marginalZ F_witness x y) ^ 2)
        (volume.restrict (Ioo a b)) := by
      have hs : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioc (c q.1) (d q.1)} :=
        (measurableSet_lt (hc.measurable.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hd.measurable.comp measurable_fst))
      have hm_aux : Measurable (fun x : ℝ => ∫ y : ℝ,
          {q : ℝ × ℝ | q.2 ∈ Ioc (c q.1) (d q.1)}.indicator
            (fun q => (marginalZ F_witness q.1 q.2) ^ 2) (x, y)) :=
        ((measurable_marginalZ.pow_const 2).indicator hs).stronglyMeasurable.integral_prod_right'.measurable
      refine hm_aux.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [intervalIntegral.integral_of_le (hbd x hx).2.1, ← integral_indicator measurableSet_Ioc]
      congr 1
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine (integrableOn_const (C := (2 * |C|) ^ 2) (hs := measure_Ioo_lt_top.ne)).mono'
      hm_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hc0, hcd, hd1⟩ := hbd x hx
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := c x) (b := d x)
      (f := fun y => (marginalZ F_witness x y) ^ 2) (C := (2 * |C|) ^ 2) fun y hy => by
        rw [uIoc_of_le hcd] at hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hzm : 0 ≤ 3 / 2 - x - y := by linarith [hx.2, hy.2]
        have hzm2 : 3 / 2 - x - y ≤ 2 := by linarith [hx.1, hy.1]
        have hmz : |marginalZ F_witness x y| ≤ 2 * |C| := calc
          |marginalZ F_witness x y| ≤ |C| * |3 / 2 - x - y| := abs_marginalZ_le hC x y
          _ = |C| * (3 / 2 - x - y) := by rw [abs_of_nonneg hzm]
          _ ≤ |C| * 2 := by nlinarith [abs_nonneg C]
          _ = 2 * |C| := by ring
        rw [abs_le] at hmz; nlinarith
    calc ‖∫ y in c x..d x, (marginalZ F_witness x y) ^ 2‖
        ≤ (2 * |C|) ^ 2 * |d x - c x| := hnorm
      _ ≤ (2 * |C|) ^ 2 * 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hcd)]
          have : d x - c x ≤ 1 := by linarith [hx.1, hc0, hd1]
          exact mul_le_mul_of_nonneg_left this (sq_nonneg (2 * |C|))
      _ = (2 * |C|) ^ 2 := by ring
  have h1 : (∫ x in (0 : ℝ)..(1 / 4), ∫ y in (0 : ℝ)..x, (marginalZ F_witness x y) ^ 2) =
      10130397648257 / 475634073600 := by
    rw [← J1_val]
    refine intervalIntegral_congr_Ioo (by norm_num) fun x hx => ?_
    exact intervalIntegral_congr_Ioo hx.1.le fun y hy => by
      rw [mz_J1 hx.1 hx.2 hy.1 hy.2, J1_poly]
  have h23 : (∫ x in (1 / 4 : ℝ)..(3 / 8), ∫ y in (0 : ℝ)..x, (marginalZ F_witness x y) ^ 2) =
      149584284132641 / 162349763788800 + 425262243958849 / 48704929136640 := by
    have hsplit : ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 8),
        (∫ y in (0 : ℝ)..x, (marginalZ F_witness x y) ^ 2) =
        (∫ y in (0 : ℝ)..(1 / 4), (marginalZ F_witness x y) ^ 2) +
        (∫ y in (1 / 4 : ℝ)..x, (marginalZ F_witness x y) ^ 2) :=
      fun x _ => (intervalIntegral.integral_add_adjacent_intervals
        (hIy x 0 (1 / 4)) (hIy x (1 / 4) x)).symm
    rw [intervalIntegral_congr_Ioo (by norm_num) hsplit, intervalIntegral.integral_add]
    · have hJ2 : (∫ x in (1 / 4 : ℝ)..(3 / 8), ∫ y in (1 / 4 : ℝ)..x,
          (marginalZ F_witness x y) ^ 2) = 149584284132641 / 162349763788800 := by
        rw [← J2_val]
        exact intervalIntegral_congr_Ioo (by norm_num) fun x hx =>
          intervalIntegral_congr_Ioo hx.1.le fun y hy => by
            rw [mz_J2 hx.1 hx.2 hy.1 hy.2, J2_poly]
      have hJ3 : (∫ x in (1 / 4 : ℝ)..(3 / 8), ∫ y in (0 : ℝ)..(1 / 4),
          (marginalZ F_witness x y) ^ 2) = 425262243958849 / 48704929136640 := by
        rw [← J3_val]
        exact intervalIntegral_congr_Ioo (by norm_num) fun x hx =>
          intervalIntegral_congr_Ioo (by norm_num) fun y hy => by
            rw [mz_J3 hx.1 hx.2 hy.1 hy.2, J3_poly]
      rw [hJ3, hJ2]; ring
    · exact hInt_slice (1 / 4) (3 / 8) (fun _ => 0) (fun _ => 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) continuous_const continuous_const
        (fun x hx => ⟨le_rfl, by norm_num, by linarith [hx.2]⟩)
    · exact hInt_slice (1 / 4) (3 / 8) (fun _ => 1 / 4) id (by norm_num) (by norm_num)
        (by norm_num) continuous_const continuous_id
        (fun x hx => ⟨by norm_num, hx.1.le, by change x ≤ _; linarith [hx.2]⟩)
  have h45 : (∫ x in (3 / 8 : ℝ)..(1 / 2), ∫ y in (0 : ℝ)..(3 / 4 - x),
        (marginalZ F_witness x y) ^ 2) =
      290494683274669 / 487049291366400 + 1288430621443171 / 243524645683200 := by
    have hsplit : ∀ x ∈ Ioo (3 / 8 : ℝ) (1 / 2),
        (∫ y in (0 : ℝ)..(3 / 4 - x), (marginalZ F_witness x y) ^ 2) =
        (∫ y in (0 : ℝ)..(1 / 4), (marginalZ F_witness x y) ^ 2) +
        (∫ y in (1 / 4 : ℝ)..(3 / 4 - x), (marginalZ F_witness x y) ^ 2) :=
      fun x _ => (intervalIntegral.integral_add_adjacent_intervals
        (hIy x 0 (1 / 4)) (hIy x (1 / 4) (3 / 4 - x))).symm
    rw [intervalIntegral_congr_Ioo (by norm_num) hsplit, intervalIntegral.integral_add]
    · have hJ4 : (∫ x in (3 / 8 : ℝ)..(1 / 2), ∫ y in (1 / 4 : ℝ)..(3 / 4 - x),
          (marginalZ F_witness x y) ^ 2) = 290494683274669 / 487049291366400 := by
        rw [← J4_val]
        refine intervalIntegral_congr_Ioo (by norm_num) fun x hx => ?_
        rw [show (3 / 4 - x : ℝ) = -1 * x + 3 / 4 by ring]
        exact intervalIntegral_congr_Ioo (by linarith [hx.2]) fun y hy => by
          rw [mz_J4 hx.1 hx.2 hy.1 (by linarith [hy.2]), J4_poly]
      have hJ5 : (∫ x in (3 / 8 : ℝ)..(1 / 2), ∫ y in (0 : ℝ)..(1 / 4),
          (marginalZ F_witness x y) ^ 2) = 1288430621443171 / 243524645683200 := by
        rw [← J5_val]
        exact intervalIntegral_congr_Ioo (by norm_num) fun x hx =>
          intervalIntegral_congr_Ioo (by norm_num) fun y hy => by
            rw [mz_J5 hx.1 hx.2 hy.1 hy.2, J5_poly]
      rw [hJ5, hJ4]; ring
    · exact hInt_slice (3 / 8) (1 / 2) (fun _ => 0) (fun _ => 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) continuous_const continuous_const
        (fun x hx => ⟨le_rfl, by norm_num, by linarith [hx.2]⟩)
    · exact hInt_slice (3 / 8) (1 / 2) (fun _ => 1 / 4) (fun x => 3 / 4 - x) (by norm_num)
        (by norm_num) (by norm_num) continuous_const (continuous_const.sub continuous_id)
        (fun x hx => ⟨by norm_num, by linarith [hx.2], le_rfl⟩)
  have h67 : (∫ x in (1 / 2 : ℝ)..(5 / 8), ∫ y in (0 : ℝ)..(3 / 4 - x),
        (marginalZ F_witness x y) ^ 2) =
      52624275963671 / 30440580710400 + 38357488495051 / 30440580710400 := by
    have hsplit : ∀ x ∈ Ioo (1 / 2 : ℝ) (5 / 8),
        (∫ y in (0 : ℝ)..(3 / 4 - x), (marginalZ F_witness x y) ^ 2) =
        (∫ y in (0 : ℝ)..(x - 1 / 2), (marginalZ F_witness x y) ^ 2) +
        (∫ y in (x - 1 / 2)..(3 / 4 - x), (marginalZ F_witness x y) ^ 2) :=
      fun x _ => (intervalIntegral.integral_add_adjacent_intervals
        (hIy x 0 (x - 1 / 2)) (hIy x (x - 1 / 2) (3 / 4 - x))).symm
    rw [intervalIntegral_congr_Ioo (by norm_num) hsplit, intervalIntegral.integral_add]
    · have hJ6 : (∫ x in (1 / 2 : ℝ)..(5 / 8), ∫ y in (x - 1 / 2)..(3 / 4 - x),
          (marginalZ F_witness x y) ^ 2) = 52624275963671 / 30440580710400 := by
        rw [← J6_val]
        refine intervalIntegral_congr_Ioo (by norm_num) fun x hx => ?_
        rw [show (x - 1 / 2 : ℝ) = x + (-1 / 2) by ring,
            show (3 / 4 - x : ℝ) = -1 * x + 3 / 4 by ring]
        exact intervalIntegral_congr_Ioo (by linarith [hx.2]) fun y hy => by
          rw [mz_J6 hx.1 hx.2 (by linarith [hy.1]) (by linarith [hy.2]), J6_poly]
      have hJ7 : (∫ x in (1 / 2 : ℝ)..(5 / 8), ∫ y in (0 : ℝ)..(x - 1 / 2),
          (marginalZ F_witness x y) ^ 2) = 38357488495051 / 30440580710400 := by
        rw [← J7_val]
        refine intervalIntegral_congr_Ioo (by norm_num) fun x hx => ?_
        rw [show (x - 1 / 2 : ℝ) = x + (-1 / 2) by ring]
        exact intervalIntegral_congr_Ioo (by linarith [hx.1]) fun y hy => by
          rw [mz_J7 hx.1 hx.2 hy.1 (by linarith [hy.2]), J7_poly]
      rw [hJ7, hJ6]; ring
    · exact hInt_slice (1 / 2) (5 / 8) (fun _ => 0) (fun x => x - 1 / 2) (by norm_num)
        (by norm_num) (by norm_num) continuous_const (continuous_id.sub continuous_const)
        (fun x hx => ⟨le_rfl, by linarith [hx.1], by linarith [hx.2]⟩)
    · exact hInt_slice (1 / 2) (5 / 8) (fun x => x - 1 / 2) (fun x => 3 / 4 - x) (by norm_num)
        (by norm_num) (by norm_num) (continuous_id.sub continuous_const)
        (continuous_const.sub continuous_id)
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2], le_rfl⟩)
  have h8 : (∫ x in (5 / 8 : ℝ)..(3 / 4), ∫ y in (0 : ℝ)..(3 / 4 - x),
        (marginalZ F_witness x y) ^ 2) = 234207344275661 / 243524645683200 := by
    rw [← J8_val]
    refine intervalIntegral_congr_Ioo (by norm_num) fun x hx => ?_
    rw [show (3 / 4 - x : ℝ) = -1 * x + 3 / 4 by ring]
    exact intervalIntegral_congr_Ioo (by linarith [hx.2]) fun y hy => by
      rw [mz_J8 hx.1 hx.2 hy.1 (by linarith [hy.2]), J8_poly]
  rw [funcJ_eq_six_half, h1, h23, h45, h67, h8]
  norm_num

end GEHPrimeGaps.Variational
