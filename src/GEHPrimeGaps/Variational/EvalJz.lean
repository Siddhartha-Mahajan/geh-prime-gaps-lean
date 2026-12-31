/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Variational.Polytopes

/-!
# Exact `z`-integral formulas for the Polymath8b §7.4 pieces

Evaluates `∫ z in a..b, F_P(σ(x, y, z))` as explicit polynomials in `(x, y, a, b)` for each
active polynomial piece entering `J1, …, J8`.
-/

@[expose] public section

namespace GEHPrimeGaps.Variational

lemma intz_FA_yzx (x y a b : ℝ) :
    (∫ z in a..b, FA y z x) =
      (197 / 2) * b ^ 4 + (41 / 3) * b ^ 3 * x + (-275 / 3) * b ^ 3 + 36 * b ^ 2 * x ^ 2 +
      (51 / 2) * b ^ 2 * x * y + (-49) * b ^ 2 * x + 52 * b ^ 2 * y ^ 2 + (-61) * b ^ 2 * y +
      64 * b ^ 2 + 50 * b * x ^ 3 + 24 * b * x ^ 2 * y + (-112) * b * x ^ 2 + 63 * b * x * y ^ 2 +
      (-58) * b * x * y + 99 * b * x + 125 * b * y ^ 3 + (-147) * b * y ^ 2 + 96 * b * y +
      (-66) * b -
      ((197 / 2) * a ^ 4 + (41 / 3) * a ^ 3 * x + (-275 / 3) * a ^ 3 + 36 * a ^ 2 * x ^ 2 +
(51 / 2) * a ^ 2 * x * y + (-49) * a ^ 2 * x + 52 * a ^ 2 * y ^ 2 + (-61) * a ^ 2 * y +
64 * a ^ 2 + 50 * a * x ^ 3 + 24 * a * x ^ 2 * y + (-112) * a * x ^ 2 + 63 * a * x * y ^ 2 +
(-58) * a * x * y + 99 * a * x + 125 * a * y ^ 3 + (-147) * a * y ^ 2 + 96 * a * y + (-66) * a) := by
  have heq : (fun z : ℝ => FA y z x) = (fun z : ℝ =>
      (50 * x ^ 3 + 24 * x ^ 2 * y + (-112) * x ^ 2 + 63 * x * y ^ 2 + (-58) * x * y + 99 * x +
      125 * y ^ 3 + (-147) * y ^ 2 + 96 * y + (-66)) + (72 * x ^ 2 + 51 * x * y + (-98) * x +
      104 * y ^ 2 + (-122) * y + 128) * z + (41 * x + (-275)) * z ^ 2 + (394) * z ^ 3) := by
    ext z; unfold FA; ring
  rw [heq, integral_poly3]; ring

lemma intz_FA_zyx (x y a b : ℝ) :
    (∫ z in a..b, FA z y x) =
      (125 / 4) * b ^ 4 + 21 * b ^ 3 * x + (104 / 3) * b ^ 3 * y + (-49) * b ^ 3 +
      12 * b ^ 2 * x ^ 2 + (51 / 2) * b ^ 2 * x * y + (-29) * b ^ 2 * x + (-61) * b ^ 2 * y +
      48 * b ^ 2 + 50 * b * x ^ 3 + 72 * b * x ^ 2 * y + (-112) * b * x ^ 2 + 41 * b * x * y ^ 2 +
      (-98) * b * x * y + 99 * b * x + 394 * b * y ^ 3 + (-275) * b * y ^ 2 + 128 * b * y +
      (-66) * b -
      ((125 / 4) * a ^ 4 + 21 * a ^ 3 * x + (104 / 3) * a ^ 3 * y + (-49) * a ^ 3 + 12 * a ^ 2 * x ^ 2 +
(51 / 2) * a ^ 2 * x * y + (-29) * a ^ 2 * x + (-61) * a ^ 2 * y + 48 * a ^ 2 + 50 * a * x ^ 3 +
72 * a * x ^ 2 * y + (-112) * a * x ^ 2 + 41 * a * x * y ^ 2 + (-98) * a * x * y + 99 * a * x +
394 * a * y ^ 3 + (-275) * a * y ^ 2 + 128 * a * y + (-66) * a) := by
  have heq : (fun z : ℝ => FA z y x) = (fun z : ℝ =>
      (50 * x ^ 3 + 72 * x ^ 2 * y + (-112) * x ^ 2 + 41 * x * y ^ 2 + (-98) * x * y + 99 * x +
      394 * y ^ 3 + (-275) * y ^ 2 + 128 * y + (-66)) + (24 * x ^ 2 + 51 * x * y + (-58) * x +
      (-122) * y + 96) * z + (63 * x + 104 * y + (-147)) * z ^ 2 + (125) * z ^ 3) := by
    ext z; unfold FA; ring
  rw [heq, integral_poly3]; ring

lemma intz_FA_xyz (x y a b : ℝ) :
    (∫ z in a..b, FA x y z) =
      (25 / 2) * b ^ 4 + 8 * b ^ 3 * x + 24 * b ^ 3 * y + (-112 / 3) * b ^ 3 +
      (63 / 2) * b ^ 2 * x ^ 2 + (51 / 2) * b ^ 2 * x * y + (-29) * b ^ 2 * x +
      (41 / 2) * b ^ 2 * y ^ 2 + (-49) * b ^ 2 * y + (99 / 2) * b ^ 2 + 125 * b * x ^ 3 +
      104 * b * x ^ 2 * y + (-147) * b * x ^ 2 + (-122) * b * x * y + 96 * b * x +
      394 * b * y ^ 3 + (-275) * b * y ^ 2 + 128 * b * y + (-66) * b -
      ((25 / 2) * a ^ 4 + 8 * a ^ 3 * x + 24 * a ^ 3 * y + (-112 / 3) * a ^ 3 +
(63 / 2) * a ^ 2 * x ^ 2 + (51 / 2) * a ^ 2 * x * y + (-29) * a ^ 2 * x +
(41 / 2) * a ^ 2 * y ^ 2 + (-49) * a ^ 2 * y + (99 / 2) * a ^ 2 + 125 * a * x ^ 3 +
104 * a * x ^ 2 * y + (-147) * a * x ^ 2 + (-122) * a * x * y + 96 * a * x + 394 * a * y ^ 3 +
(-275) * a * y ^ 2 + 128 * a * y + (-66) * a) := by
  have heq : (fun z : ℝ => FA x y z) = (fun z : ℝ =>
      (125 * x ^ 3 + 104 * x ^ 2 * y + (-147) * x ^ 2 + (-122) * x * y + 96 * x + 394 * y ^ 3 +
      (-275) * y ^ 2 + 128 * y + (-66)) + (63 * x ^ 2 + 51 * x * y + (-58) * x + 41 * y ^ 2 +
      (-98) * y + 99) * z + (24 * x + 72 * y + (-112)) * z ^ 2 + (50) * z ^ 3) := by
    ext z; unfold FA; ring
  rw [heq, integral_poly3]; ring

lemma intz_FB_yzx (x y a b : ℝ) :
    (∫ z in a..b, FB y z x) =
      (363 / 4) * b ^ 4 + 25 * b ^ 3 * x + (56 / 3) * b ^ 3 * y + (-98) * b ^ 3 +
      13 * b ^ 2 * x ^ 2 + (-21) * b ^ 2 * x * y + (-20) * b ^ 2 * x + (71 / 2) * b ^ 2 * y ^ 2 +
      (-33) * b ^ 2 * y + 54 * b ^ 2 + 20 * b * x ^ 3 + (-24) * b * x ^ 2 * y +
      (-36) * b * x ^ 2 + 22 * b * x * y ^ 2 + 15 * b * x * y + 33 * b * x + 25 * b * y ^ 3 +
      (-73) * b * y ^ 2 + 52 * b * y + (-41) * b -
      ((363 / 4) * a ^ 4 + 25 * a ^ 3 * x + (56 / 3) * a ^ 3 * y + (-98) * a ^ 3 + 13 * a ^ 2 * x ^ 2 +
(-21) * a ^ 2 * x * y + (-20) * a ^ 2 * x + (71 / 2) * a ^ 2 * y ^ 2 + (-33) * a ^ 2 * y +
54 * a ^ 2 + 20 * a * x ^ 3 + (-24) * a * x ^ 2 * y + (-36) * a * x ^ 2 + 22 * a * x * y ^ 2 +
15 * a * x * y + 33 * a * x + 25 * a * y ^ 3 + (-73) * a * y ^ 2 + 52 * a * y + (-41) * a) := by
  have heq : (fun z : ℝ => FB y z x) = (fun z : ℝ =>
      (20 * x ^ 3 + (-24) * x ^ 2 * y + (-36) * x ^ 2 + 22 * x * y ^ 2 + 15 * x * y + 33 * x +
      25 * y ^ 3 + (-73) * y ^ 2 + 52 * y + (-41)) + (26 * x ^ 2 + (-42) * x * y + (-40) * x +
      71 * y ^ 2 + (-66) * y + 108) * z + (75 * x + 56 * y + (-294)) * z ^ 2 + (363) * z ^ 3) := by
    ext z; unfold FB; ring
  rw [heq, integral_poly3]; ring

lemma intz_FB_zyx (x y a b : ℝ) :
    (∫ z in a..b, FB z y x) =
      (25 / 4) * b ^ 4 + (22 / 3) * b ^ 3 * x + (71 / 3) * b ^ 3 * y + (-73 / 3) * b ^ 3 +
      (-12) * b ^ 2 * x ^ 2 + (-21) * b ^ 2 * x * y + (15 / 2) * b ^ 2 * x + 28 * b ^ 2 * y ^ 2 +
      (-33) * b ^ 2 * y + 26 * b ^ 2 + 20 * b * x ^ 3 + 26 * b * x ^ 2 * y + (-36) * b * x ^ 2 +
      75 * b * x * y ^ 2 + (-40) * b * x * y + 33 * b * x + 363 * b * y ^ 3 + (-294) * b * y ^ 2 +
      108 * b * y + (-41) * b -
      ((25 / 4) * a ^ 4 + (22 / 3) * a ^ 3 * x + (71 / 3) * a ^ 3 * y + (-73 / 3) * a ^ 3 +
(-12) * a ^ 2 * x ^ 2 + (-21) * a ^ 2 * x * y + (15 / 2) * a ^ 2 * x + 28 * a ^ 2 * y ^ 2 +
(-33) * a ^ 2 * y + 26 * a ^ 2 + 20 * a * x ^ 3 + 26 * a * x ^ 2 * y + (-36) * a * x ^ 2 +
75 * a * x * y ^ 2 + (-40) * a * x * y + 33 * a * x + 363 * a * y ^ 3 + (-294) * a * y ^ 2 +
108 * a * y + (-41) * a) := by
  have heq : (fun z : ℝ => FB z y x) = (fun z : ℝ =>
      (20 * x ^ 3 + 26 * x ^ 2 * y + (-36) * x ^ 2 + 75 * x * y ^ 2 + (-40) * x * y + 33 * x +
      363 * y ^ 3 + (-294) * y ^ 2 + 108 * y + (-41)) + ((-24) * x ^ 2 + (-42) * x * y + 15 * x +
      56 * y ^ 2 + (-66) * y + 52) * z + (22 * x + 71 * y + (-73)) * z ^ 2 + (25) * z ^ 3) := by
    ext z; unfold FB; ring
  rw [heq, integral_poly3]; ring

lemma intz_FB_xyz (x y a b : ℝ) :
    (∫ z in a..b, FB x y z) =
      5 * b ^ 4 + (-8) * b ^ 3 * x + (26 / 3) * b ^ 3 * y + (-12) * b ^ 3 + 11 * b ^ 2 * x ^ 2 +
      (-21) * b ^ 2 * x * y + (15 / 2) * b ^ 2 * x + (75 / 2) * b ^ 2 * y ^ 2 +
      (-20) * b ^ 2 * y + (33 / 2) * b ^ 2 + 25 * b * x ^ 3 + 71 * b * x ^ 2 * y +
      (-73) * b * x ^ 2 + 56 * b * x * y ^ 2 + (-66) * b * x * y + 52 * b * x + 363 * b * y ^ 3 +
      (-294) * b * y ^ 2 + 108 * b * y + (-41) * b -
      (5 * a ^ 4 + (-8) * a ^ 3 * x + (26 / 3) * a ^ 3 * y + (-12) * a ^ 3 + 11 * a ^ 2 * x ^ 2 +
(-21) * a ^ 2 * x * y + (15 / 2) * a ^ 2 * x + (75 / 2) * a ^ 2 * y ^ 2 + (-20) * a ^ 2 * y +
(33 / 2) * a ^ 2 + 25 * a * x ^ 3 + 71 * a * x ^ 2 * y + (-73) * a * x ^ 2 + 56 * a * x * y ^ 2 +
(-66) * a * x * y + 52 * a * x + 363 * a * y ^ 3 + (-294) * a * y ^ 2 + 108 * a * y + (-41) * a) := by
  have heq : (fun z : ℝ => FB x y z) = (fun z : ℝ =>
      (25 * x ^ 3 + 71 * x ^ 2 * y + (-73) * x ^ 2 + 56 * x * y ^ 2 + (-66) * x * y + 52 * x +
      363 * y ^ 3 + (-294) * y ^ 2 + 108 * y + (-41)) + (22 * x ^ 2 + (-42) * x * y + 15 * x +
      75 * y ^ 2 + (-40) * y + 33) * z + ((-24) * x + 26 * y + (-36)) * z ^ 2 + (20) * z ^ 3) := by
    ext z; unfold FB; ring
  rw [heq, integral_poly3]; ring

lemma intz_FC_xyz (x y a b : ℝ) :
    (∫ z in a..b, FC x y z) =
      82 * b * x ^ 2 * y + (-35) * b * x ^ 2 + 54 * b * x * y ^ 2 + (-99) * b * x * y +
      45 * b * x + 179 * b * y ^ 3 + (-140) * b * y ^ 2 + 63 * b * y + (-22) * b -
      (82 * a * x ^ 2 * y + (-35) * a * x ^ 2 + 54 * a * x * y ^ 2 + (-99) * a * x * y + 45 * a * x +
179 * a * y ^ 3 + (-140) * a * y ^ 2 + 63 * a * y + (-22) * a) := by
  have heq : (fun z : ℝ => FC x y z) = (fun z : ℝ =>
      (82 * x ^ 2 * y + (-35) * x ^ 2 + 54 * x * y ^ 2 + (-99) * x * y + 45 * x + 179 * y ^ 3 +
      (-140) * y ^ 2 + 63 * y + (-22)) + (0) * z + (0) * z ^ 2 + (0) * z ^ 3) := by
    ext z; unfold FC; ring
  rw [heq, integral_poly3]; ring

lemma intz_FE_zyx (x y a b : ℝ) :
    (∫ z in a..b, FE z y x) =
      4 * b ^ 2 + 32 * b * y + (-12) * b -
      (4 * a ^ 2 + 32 * a * y + (-12) * a) := by
  have heq : (fun z : ℝ => FE z y x) = (fun z : ℝ =>
      (32 * y + (-12)) + (8) * z + (0) * z ^ 2 + (0) * z ^ 3) := by
    ext z; unfold FE; ring
  rw [heq, integral_poly3]; ring

lemma intz_FE_xyz (x y a b : ℝ) :
    (∫ z in a..b, FE x y z) =
      8 * b * x + 32 * b * y + (-12) * b -
      (8 * a * x + 32 * a * y + (-12) * a) := by
  have heq : (fun z : ℝ => FE x y z) = (fun z : ℝ =>
      (8 * x + 32 * y + (-12)) + (0) * z + (0) * z ^ 2 + (0) * z ^ 3) := by
    ext z; unfold FE; ring
  rw [heq, integral_poly3]; ring

lemma intz_FS_xyz (x y a b : ℝ) :
    (∫ z in a..b, FS x y z) =
      8 * b * x + 16 * b * y + (-6) * b -
      (8 * a * x + 16 * a * y + (-6) * a) := by
  have heq : (fun z : ℝ => FS x y z) = (fun z : ℝ =>
      (8 * x + 16 * y + (-6)) + (0) * z + (0) * z ^ 2 + (0) * z ^ 3) := by
    ext z; unfold FS; ring
  rw [heq, integral_poly3]; ring

lemma intz_FT_xyz (x y a b : ℝ) :
    (∫ z in a..b, FT x y z) =
      (22 / 3) * b ^ 3 + 17 * b ^ 2 * x + (-45 / 2) * b ^ 2 + 12 * b * x ^ 2 + (-20) * b * x * y +
      (-30) * b * x + (-66) * b * y ^ 2 + 42 * b * y + 18 * b -
      ((22 / 3) * a ^ 3 + 17 * a ^ 2 * x + (-45 / 2) * a ^ 2 + 12 * a * x ^ 2 + (-20) * a * x * y +
(-30) * a * x + (-66) * a * y ^ 2 + 42 * a * y + 18 * a) := by
  have heq : (fun z : ℝ => FT x y z) = (fun z : ℝ =>
      (12 * x ^ 2 + (-20) * x * y + (-30) * x + (-66) * y ^ 2 + 42 * y + 18) + (34 * x +
      (-45)) * z + (22) * z ^ 2 + (0) * z ^ 3) := by
    ext z; unfold FT; ring
  rw [heq, integral_poly3]; ring

lemma intz_FU_xyz (x y a b : ℝ) :
    (∫ z in a..b, FU x y z) =
      16 * b ^ 4 + (-268 / 3) * b ^ 3 * x + (-128 / 3) * b ^ 3 + (-1170) * b ^ 2 * x ^ 2 +
      711 * b ^ 2 * x + (-96) * b ^ 2 * y ^ 2 + (-5128) * b * x ^ 3 + (-168) * b * x ^ 2 * y +
      5760 * b * x ^ 2 + (-1823) * b * x + 105 * b * y ^ 2 + 54 * b * y + 94 * b -
      (16 * a ^ 4 + (-268 / 3) * a ^ 3 * x + (-128 / 3) * a ^ 3 + (-1170) * a ^ 2 * x ^ 2 +
711 * a ^ 2 * x + (-96) * a ^ 2 * y ^ 2 + (-5128) * a * x ^ 3 + (-168) * a * x ^ 2 * y +
5760 * a * x ^ 2 + (-1823) * a * x + 105 * a * y ^ 2 + 54 * a * y + 94 * a) := by
  have heq : (fun z : ℝ => FU x y z) = (fun z : ℝ =>
      ((-5128) * x ^ 3 + (-168) * x ^ 2 * y + 5760 * x ^ 2 + (-1823) * x + 105 * y ^ 2 + 54 * y +
      94) + ((-2340) * x ^ 2 + 1422 * x + (-192) * y ^ 2) * z + ((-268) * x + (-128)) * z ^ 2 +
      (64) * z ^ 3) := by
    ext z; unfold FU; ring
  rw [heq, integral_poly3]; ring

lemma intz_FG_xyz (x y a b : ℝ) :
    (∫ z in a..b, FG x y z) =
      (-408) * b ^ 4 + (-9092 / 3) * b ^ 3 * x + (-8288 / 3) * b ^ 3 * y + (7240 / 3) * b ^ 3 +
      (-6294) * b ^ 2 * x ^ 2 + (-15176) * b ^ 2 * x * y + 13430 * b ^ 2 * x +
      (-5490) * b ^ 2 * y ^ 2 + 12224 * b ^ 2 * y + (-5352) * b ^ 2 + (-5128) * b * x ^ 3 +
      (-20664) * b * x ^ 2 * y + 18570 * b * x ^ 2 + (-19056) * b * x * y ^ 2 +
      44696 * b * x * y + (-19833) * b * x + (-4592) * b * y ^ 3 + 16158 * b * y ^ 2 +
      (-18024) * b * y + 5274 * b -
      ((-408) * a ^ 4 + (-9092 / 3) * a ^ 3 * x + (-8288 / 3) * a ^ 3 * y + (7240 / 3) * a ^ 3 +
(-6294) * a ^ 2 * x ^ 2 + (-15176) * a ^ 2 * x * y + 13430 * a ^ 2 * x + (-5490) * a ^ 2 * y ^ 2 +
12224 * a ^ 2 * y + (-5352) * a ^ 2 + (-5128) * a * x ^ 3 + (-20664) * a * x ^ 2 * y +
18570 * a * x ^ 2 + (-19056) * a * x * y ^ 2 + 44696 * a * x * y + (-19833) * a * x +
(-4592) * a * y ^ 3 + 16158 * a * y ^ 2 + (-18024) * a * y + 5274 * a) := by
  have heq : (fun z : ℝ => FG x y z) = (fun z : ℝ =>
      ((-5128) * x ^ 3 + (-20664) * x ^ 2 * y + 18570 * x ^ 2 + (-19056) * x * y ^ 2 +
      44696 * x * y + (-19833) * x + (-4592) * y ^ 3 + 16158 * y ^ 2 + (-18024) * y + 5274) +
      ((-12588) * x ^ 2 + (-30352) * x * y + 26860 * x + (-10980) * y ^ 2 + 24448 * y +
      (-10704)) * z + ((-9092) * x + (-8288) * y + 7240) * z ^ 2 + ((-1632)) * z ^ 3) := by
    ext z; unfold FG; ring
  rw [heq, integral_poly3]; ring

end GEHPrimeGaps.Variational
