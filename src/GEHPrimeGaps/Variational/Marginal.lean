/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Variational.Polytopes

/-!
# Vanishing marginal condition for the Polymath8b §7.4 witness

Proves `F_witness_vanishing_marginal : VanishingMarginalZ F_witness` by checking the six
polynomial identities (135)–(140) of Polymath8b §7.4 (with `ε = 1/4`) over all
`(x, y)` satisfying `0 < x`, `0 < y`, `5/4 < x + y < 3/2`.
-/

@[expose] public section

open MeasureTheory Set

namespace GEHPrimeGaps.Variational

/-! ### Exact `z`-antiderivative evaluations for the six marginal pieces -/

private lemma int_FG_yzx (x y a b : ℝ) :
    ∫ z in a..b, FG y z x =
      ((-1632 * x ^ 3 - 9092 * x ^ 2 * y + 7240 * x ^ 2 - 12588 * x * y ^ 2 +
          26860 * x * y - 10704 * x - 5128 * y ^ 3 + 18570 * y ^ 2 - 19833 * y + 5274) * b +
        (-8288 * x ^ 2 - 30352 * x * y + 24448 * x - 20664 * y ^ 2 + 44696 * y - 18024) / 2 *
          b ^ 2 +
        (-10980 * x - 19056 * y + 16158) / 3 * b ^ 3 +
        (-4592) / 4 * b ^ 4) -
      ((-1632 * x ^ 3 - 9092 * x ^ 2 * y + 7240 * x ^ 2 - 12588 * x * y ^ 2 +
          26860 * x * y - 10704 * x - 5128 * y ^ 3 + 18570 * y ^ 2 - 19833 * y + 5274) * a +
        (-8288 * x ^ 2 - 30352 * x * y + 24448 * x - 20664 * y ^ 2 + 44696 * y - 18024) / 2 *
          a ^ 2 +
        (-10980 * x - 19056 * y + 16158) / 3 * a ^ 3 +
        (-4592) / 4 * a ^ 4) := by
  have heq : (fun z => FG y z x) = (fun z =>
      (-1632 * x ^ 3 - 9092 * x ^ 2 * y + 7240 * x ^ 2 - 12588 * x * y ^ 2 +
        26860 * x * y - 10704 * x - 5128 * y ^ 3 + 18570 * y ^ 2 - 19833 * y + 5274) +
      (-8288 * x ^ 2 - 30352 * x * y + 24448 * x - 20664 * y ^ 2 + 44696 * y - 18024) * z +
      (-10980 * x - 19056 * y + 16158) * z ^ 2 +
      (-4592) * z ^ 3) := by
    ext z; unfold FG; ring
  rw [heq]
  exact integral_poly3 a b _ _ _ _

private lemma int_FG_zyx (x y a b : ℝ) :
    ∫ z in a..b, FG z y x =
      ((-1632 * x ^ 3 - 8288 * x ^ 2 * y + 7240 * x ^ 2 - 10980 * x * y ^ 2 +
          24448 * x * y - 10704 * x - 4592 * y ^ 3 + 16158 * y ^ 2 - 18024 * y + 5274) * b +
        (-9092 * x ^ 2 - 30352 * x * y + 26860 * x - 19056 * y ^ 2 + 44696 * y - 19833) / 2 *
          b ^ 2 +
        (-12588 * x - 20664 * y + 18570) / 3 * b ^ 3 +
        (-5128) / 4 * b ^ 4) -
      ((-1632 * x ^ 3 - 8288 * x ^ 2 * y + 7240 * x ^ 2 - 10980 * x * y ^ 2 +
          24448 * x * y - 10704 * x - 4592 * y ^ 3 + 16158 * y ^ 2 - 18024 * y + 5274) * a +
        (-9092 * x ^ 2 - 30352 * x * y + 26860 * x - 19056 * y ^ 2 + 44696 * y - 19833) / 2 *
          a ^ 2 +
        (-12588 * x - 20664 * y + 18570) / 3 * a ^ 3 +
        (-5128) / 4 * a ^ 4) := by
  have heq : (fun z => FG z y x) = (fun z =>
      (-1632 * x ^ 3 - 8288 * x ^ 2 * y + 7240 * x ^ 2 - 10980 * x * y ^ 2 +
        24448 * x * y - 10704 * x - 4592 * y ^ 3 + 16158 * y ^ 2 - 18024 * y + 5274) +
      (-9092 * x ^ 2 - 30352 * x * y + 26860 * x - 19056 * y ^ 2 + 44696 * y - 19833) * z +
      (-12588 * x - 20664 * y + 18570) * z ^ 2 +
      (-5128) * z ^ 3) := by
    ext z; unfold FG; ring
  rw [heq]
  exact integral_poly3 a b _ _ _ _

private lemma int_FU_yzx (x y a b : ℝ) :
    ∫ z in a..b, FU y z x =
      ((64 * x ^ 3 - 268 * x ^ 2 * y - 128 * x ^ 2 - 2340 * x * y ^ 2 + 1422 * x * y -
          5128 * y ^ 3 + 5760 * y ^ 2 - 1823 * y + 94) * b +
        (54 - 168 * y ^ 2) / 2 * b ^ 2 +
        (105 - 192 * x) / 3 * b ^ 3 +
        0 / 4 * b ^ 4) -
      ((64 * x ^ 3 - 268 * x ^ 2 * y - 128 * x ^ 2 - 2340 * x * y ^ 2 + 1422 * x * y -
          5128 * y ^ 3 + 5760 * y ^ 2 - 1823 * y + 94) * a +
        (54 - 168 * y ^ 2) / 2 * a ^ 2 +
        (105 - 192 * x) / 3 * a ^ 3 +
        0 / 4 * a ^ 4) := by
  have heq : (fun z => FU y z x) = (fun z =>
      (64 * x ^ 3 - 268 * x ^ 2 * y - 128 * x ^ 2 - 2340 * x * y ^ 2 + 1422 * x * y -
        5128 * y ^ 3 + 5760 * y ^ 2 - 1823 * y + 94) +
      (54 - 168 * y ^ 2) * z +
      (105 - 192 * x) * z ^ 2 +
      0 * z ^ 3) := by
    ext z; unfold FU; ring
  rw [heq]
  exact integral_poly3 a b _ _ _ _

private lemma int_FT_yzx (x y a b : ℝ) :
    ∫ z in a..b, FT y z x =
      ((22 * x ^ 2 + 34 * x * y - 45 * x + 12 * y ^ 2 - 30 * y + 18) * b +
        (42 - 20 * y) / 2 * b ^ 2 +
        (-66) / 3 * b ^ 3 +
        0 / 4 * b ^ 4) -
      ((22 * x ^ 2 + 34 * x * y - 45 * x + 12 * y ^ 2 - 30 * y + 18) * a +
        (42 - 20 * y) / 2 * a ^ 2 +
        (-66) / 3 * a ^ 3 +
        0 / 4 * a ^ 4) := by
  have heq : (fun z => FT y z x) = (fun z =>
      (22 * x ^ 2 + 34 * x * y - 45 * x + 12 * y ^ 2 - 30 * y + 18) +
      (42 - 20 * y) * z +
      (-66) * z ^ 2 +
      0 * z ^ 3) := by
    ext z; unfold FT; ring
  rw [heq]
  exact integral_poly3 a b _ _ _ _

private lemma int_FE_yzx (x y a b : ℝ) :
    ∫ z in a..b, FE y z x =
      ((8 * y - 12) * b + 32 / 2 * b ^ 2 + 0 / 3 * b ^ 3 + 0 / 4 * b ^ 4) -
      ((8 * y - 12) * a + 32 / 2 * a ^ 2 + 0 / 3 * a ^ 3 + 0 / 4 * a ^ 4) := by
  have heq : (fun z => FE y z x) = (fun z => (8 * y - 12) + 32 * z + 0 * z ^ 2 + 0 * z ^ 3) := by
    ext z; unfold FE; ring
  rw [heq]
  exact integral_poly3 a b _ _ _ _

private lemma int_FS_yzx (x y a b : ℝ) :
    ∫ z in a..b, FS y z x =
      ((8 * y - 6) * b + 16 / 2 * b ^ 2 + 0 / 3 * b ^ 3 + 0 / 4 * b ^ 4) -
      ((8 * y - 6) * a + 16 / 2 * a ^ 2 + 0 / 3 * a ^ 3 + 0 / 4 * a ^ 4) := by
  have heq : (fun z => FS y z x) = (fun z => (8 * y - 6) + 16 * z + 0 * z ^ 2 + 0 * z ^ 3) := by
    ext z; unfold FS; ring
  rw [heq]
  exact integral_poly3 a b _ _ _ _

private lemma int_FH_yzx (x y a b : ℝ) :
    ∫ z in a..b, FH y z x =
      (8 * x * b + 0 / 2 * b ^ 2 + 0 / 3 * b ^ 3 + 0 / 4 * b ^ 4) -
      (8 * x * a + 0 / 2 * a ^ 2 + 0 / 3 * a ^ 3 + 0 / 4 * a ^ 4) := by
  have heq : (fun z => FH y z x) = (fun z => 8 * x + 0 * z + 0 * z ^ 2 + 0 * z ^ 3) := by
    ext z; unfold FH; ring
  rw [heq]
  exact integral_poly3 a b _ _ _ _

/-! ### Vanishing marginal theorem (Polymath8b eqs. (135)–(140)) -/

private lemma marginalZ_eq_zero_of_le {x y : ℝ}
    (hy0 : 0 < y) (hyx : y ≤ x) (hlo : 5 / 4 < x + y) (hhi : x + y < 3 / 2) :
    marginalZ F_witness x y = 0 := by
  unfold marginalZ
  set zm := 3 / 2 - x - y with hzm
  have hzm_pos : 0 < zm := by linarith
  have hzm_lt : zm < 1 / 4 := by linarith
  have hx_gt : 5 / 8 < x := by linarith
  have hmem_of : ∀ z ∈ Ioo (0 : ℝ) zm, (x, y, z) ∈ simplex3 := by
    rintro z ⟨hz0, hz1⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hI : ∀ a b, IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b :=
    F_witness_intervalIntegrable_z x y
  by_cases hy14 : y < 1 / 4
  · -- Case 1: `y < 1/4` (so `x > 1 > 3/4`)
    have hx_gt1 : 1 < x := by linarith
    by_cases hx54 : 5 / 4 ≤ x
    · by_cases hzmy : zm ≤ y
      · -- Eq. (135)
        rw [intervalIntegral_congr_Ioo hzm_pos.le (g := fun z => FG y z x)]
        · rw [int_FG_yzx]; ring
        · intro z hz
          rw [F_witness_eq_yzx (hmem_of z hz) (by linarith [hz.2]) hyx]
          exact F_sector_eq_FG (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
      · -- Eq. (136)
        push Not at hzmy
        rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 y) (hI y zm)]
        rw [intervalIntegral_congr_Ioo hy0.le (g := fun z => FG y z x)]
        · rw [intervalIntegral_congr_Ioo hzmy.le (g := fun z => FG z y x)]
          · rw [int_FG_yzx, int_FG_zyx]; ring
          · intro z hz
            have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨by linarith [hz.1], hz.2⟩
            rw [F_witness_eq_zyx (hmem_of z hzm_mem) hz.1.le (by linarith [hz.2])]
            exact F_sector_eq_FG (by linarith [hz.2]) (by linarith) hz.1.le
        · intro z hz
          have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨hz.1, hz.2.trans hzmy⟩
          rw [F_witness_eq_yzx (hmem_of z hzm_mem) hz.2.le hyx]
          exact F_sector_eq_FG (by linarith [hz.2, hzmy]) (by linarith [hz.1]) hz.2.le
    · -- `1 < x < 5/4`
      push Not at hx54
      have h54_pos : 0 < 5 / 4 - x := by linarith
      have h54_lt_y : 5 / 4 - x < y := by linarith
      have h54_lt_zm : 5 / 4 - x < zm := by linarith
      by_cases hzmy : zm ≤ y
      · -- Eq. (138)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (5 / 4 - x)) (hI (5 / 4 - x) zm)]
        rw [intervalIntegral_congr_Ioo h54_pos.le (g := fun z => FU y z x)]
        · rw [intervalIntegral_congr_Ioo h54_lt_zm.le (g := fun z => FG y z x)]
          · rw [int_FU_yzx, int_FG_yzx]; ring
          · intro z hz
            have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨by linarith [hz.1], hz.2⟩
            rw [F_witness_eq_yzx (hmem_of z hzm_mem) (by linarith [hz.2]) hyx]
            exact F_sector_eq_FG (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
        · intro z hz
          have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨hz.1, hz.2.trans h54_lt_zm⟩
          rw [F_witness_eq_yzx (hmem_of z hzm_mem) (by linarith [hz.2]) hyx]
          exact F_sector_eq_FU (by linarith [hz.2, h54_lt_zm]) (by linarith [hz.1])
            (by linarith [hz.2]) (by linarith) hy14
      · -- Eq. (137)
        push Not at hzmy
        rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (5 / 4 - x)) (hI (5 / 4 - x) zm)]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hI (5 / 4 - x) y) (hI y zm)]
        rw [intervalIntegral_congr_Ioo h54_pos.le (g := fun z => FU y z x)]
        · rw [intervalIntegral_congr_Ioo h54_lt_y.le (g := fun z => FG y z x)]
          · rw [intervalIntegral_congr_Ioo hzmy.le (g := fun z => FG z y x)]
            · rw [int_FU_yzx, int_FG_yzx, int_FG_zyx]; ring
            · intro z hz
              have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨by linarith [hz.1], hz.2⟩
              rw [F_witness_eq_zyx (hmem_of z hzm_mem) hz.1.le (by linarith [hz.2])]
              exact F_sector_eq_FG (by linarith [hz.2]) (by linarith) hz.1.le
          · intro z hz
            have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨by linarith [hz.1], hz.2.trans hzmy⟩
            rw [F_witness_eq_yzx (hmem_of z hzm_mem) hz.2.le hyx]
            exact F_sector_eq_FG (by linarith [hz.2, hzmy]) (by linarith [hz.1]) hz.2.le
        · intro z hz
          have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨hz.1, hz.2.trans h54_lt_zm⟩
          rw [F_witness_eq_yzx (hmem_of z hzm_mem) (by linarith [hz.2]) hyx]
          exact F_sector_eq_FU (by linarith [hz.2, h54_lt_zm]) (by linarith [hz.1])
            (by linarith [hz.2]) (by linarith) hy14
  · -- Case 2: `1/4 ≤ y` (so always `z < zm < 1/4 ≤ y ≤ x` and `z + x < 5/4`)
    push Not at hy14
    by_cases hx34 : 3 / 4 ≤ x
    · -- Eq. (139)
      rw [intervalIntegral_congr_Ioo hzm_pos.le (g := fun z => FT y z x)]
      · rw [int_FT_yzx]; ring
      · intro z hz
        rw [F_witness_eq_yzx (hmem_of z hz) (by linarith [hz.2]) hyx]
        exact F_sector_eq_FT (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
          (by linarith) hx34 hy14
    · -- Eq. (140)
      push Not at hx34
      have h34x_pos : 0 < 3 / 4 - x := by linarith
      have h34x_le_y : 3 / 4 - x ≤ 3 / 4 - y := by linarith
      have h34y_lt_zm : 3 / 4 - y < zm := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (3 / 4 - x)) (hI (3 / 4 - x) zm)]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI (3 / 4 - x) (3 / 4 - y))
        (hI (3 / 4 - y) zm)]
      rw [intervalIntegral_congr_Ioo h34x_pos.le (g := fun z => FE y z x)]
      · rw [intervalIntegral_congr_Ioo h34x_le_y (g := fun z => FS y z x)]
        · rw [intervalIntegral_congr_Ioo h34y_lt_zm.le (g := fun z => FH y z x)]
          · rw [int_FE_yzx, int_FS_yzx, int_FH_yzx]; ring
          · intro z hz
            have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨by linarith [hz.1], hz.2⟩
            rw [F_witness_eq_yzx (hmem_of z hzm_mem) (by linarith [hz.2]) hyx]
            exact F_sector_eq_FH (by linarith [hz.1]) (by linarith) hyx
        · intro z hz
          have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨by linarith [hz.1], hz.2.trans h34y_lt_zm⟩
          rw [F_witness_eq_yzx (hmem_of z hzm_mem) (by linarith [hz.2, h34y_lt_zm]) hyx]
          exact F_sector_eq_FS (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [hz.2])
            (by linarith) hx34
      · intro z hz
        have hzm_mem : z ∈ Ioo (0 : ℝ) zm := ⟨hz.1, hz.2.trans (h34x_le_y.trans_lt h34y_lt_zm)⟩
        rw [F_witness_eq_yzx (hmem_of z hzm_mem) (by linarith [hz.2, h34x_le_y, h34y_lt_zm]) hyx]
        exact F_sector_eq_FE (by linarith [hz.2]) (by linarith)

/-- The Polymath8b §7.4 witness satisfies the vanishing-marginal condition (eq. (129)). -/
theorem F_witness_vanishing_marginal : VanishingMarginalZ F_witness := by
  intro x y hx hy hlo hhi
  rcases le_total y x with hyx | hxy
  · exact marginalZ_eq_zero_of_le hy hyx hlo hhi
  · rw [← marginalZ_symm]
    exact marginalZ_eq_zero_of_le hx hxy (by linarith) (by linarith)

end GEHPrimeGaps.Variational
