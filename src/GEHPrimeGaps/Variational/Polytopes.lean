/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Variational.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Polymath8b §7.4 piecewise polynomial witness and polytope lemmas

Defines the explicit piecewise-cubic `S₃`-symmetric function `F_witness` on the enlarged
3-simplex `simplex3 = {(x, y, z) ≥ 0 : x + y + z ≤ 3/2}` at `ε = 1/4` from Polymath8b
Theorem 3.15 (§7.4), via coordinate sorting `(mid3, min3, max3)` into the fundamental sector
`0 ≤ y ≤ x ≤ z`.

Proves `support_subset`, `IsSymmetric3`, `Measurable`, `bounded`, exact branch-selection lemmas
for all 10 polytopes `A, B, C, D, E, S, T, U, G, H`, and lightweight helpers for evaluating
polynomial `intervalIntegral`s.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace GEHPrimeGaps.Variational

/-! ### Coordinate sorting for `S₃`-invariance -/

/-- Minimum of three real numbers. -/
def min3 (x y z : ℝ) : ℝ := min (min x y) z

/-- Maximum of three real numbers. -/
def max3 (x y z : ℝ) : ℝ := max (max x y) z

/-- Middle (median) of three real numbers. -/
def mid3 (x y z : ℝ) : ℝ := x + y + z - min3 x y z - max3 x y z

lemma min3_swap12 (x y z : ℝ) : min3 y x z = min3 x y z := by
  simp [min3, min_comm]

lemma min3_swap23 (x y z : ℝ) : min3 x z y = min3 x y z := by
  simp only [min3, min_assoc, min_comm y z]

lemma max3_swap12 (x y z : ℝ) : max3 y x z = max3 x y z := by
  simp [max3, max_comm]

lemma max3_swap23 (x y z : ℝ) : max3 x z y = max3 x y z := by
  simp only [max3, max_assoc, max_comm y z]

lemma mid3_swap12 (x y z : ℝ) : mid3 y x z = mid3 x y z := by
  simp only [mid3, min3_swap12, max3_swap12]
  ring

lemma mid3_swap23 (x y z : ℝ) : mid3 x z y = mid3 x y z := by
  simp only [mid3, min3_swap23, max3_swap23]
  ring

lemma min3_eq_of_le {x y z : ℝ} (hyx : y ≤ x) (hxz : x ≤ z) : min3 x y z = y := by
  simp [min3, min_eq_right hyx, min_eq_left (hyx.trans hxz)]

lemma max3_eq_of_le {x y z : ℝ} (hyx : y ≤ x) (hxz : x ≤ z) : max3 x y z = z := by
  simp [max3, max_eq_left hyx, max_eq_right hxz]

lemma mid3_eq_of_le {x y z : ℝ} (hyx : y ≤ x) (hxz : x ≤ z) : mid3 x y z = x := by
  simp only [mid3, min3_eq_of_le hyx hxz, max3_eq_of_le hyx hxz]
  ring

lemma min3_eq_yzx {x y z : ℝ} (hzy : z ≤ y) (hyx : y ≤ x) : min3 x y z = z := by
  simp only [min3, min_eq_right hyx, min_eq_right hzy]

lemma max3_eq_yzx {x y z : ℝ} (hzy : z ≤ y) (hyx : y ≤ x) : max3 x y z = x := by
  simp only [max3, max_eq_left hyx, max_eq_left (hzy.trans hyx)]

lemma mid3_eq_yzx {x y z : ℝ} (hzy : z ≤ y) (hyx : y ≤ x) : mid3 x y z = y := by
  simp only [mid3, min3_eq_yzx hzy hyx, max3_eq_yzx hzy hyx]
  ring

lemma min3_eq_zyx {x y z : ℝ} (hyz : y ≤ z) (hzx : z ≤ x) : min3 x y z = y := by
  simp only [min3, min_eq_right (hyz.trans hzx), min_eq_left hyz]

lemma max3_eq_zyx {x y z : ℝ} (hyz : y ≤ z) (hzx : z ≤ x) : max3 x y z = x := by
  simp only [max3, max_eq_left (hyz.trans hzx), max_eq_left hzx]

lemma mid3_eq_zyx {x y z : ℝ} (hyz : y ≤ z) (hzx : z ≤ x) : mid3 x y z = z := by
  simp only [mid3, min3_eq_zyx hyz hzx, max3_eq_zyx hyz hzx]
  ring

lemma min3_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ min3 x y z := by
  simp only [min3, le_min_iff]
  exact ⟨⟨hx, hy⟩, hz⟩

lemma min3_le_max3 (x y z : ℝ) : min3 x y z ≤ max3 x y z := by
  unfold min3 max3
  exact (min_le_right _ _).trans (le_max_right _ _)

lemma min3_le_mid3 (x y z : ℝ) : min3 x y z ≤ mid3 x y z := by
  unfold mid3 min3 max3
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> linarith

lemma mid3_le_max3 (x y z : ℝ) : mid3 x y z ≤ max3 x y z := by
  unfold mid3 min3 max3
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> linarith

lemma max3_le_of_le {x y z c : ℝ} (hx : x ≤ c) (hy : y ≤ c) (hz : z ≤ c) : max3 x y z ≤ c := by
  simp only [max3, max_le_iff]
  exact ⟨⟨hx, hy⟩, hz⟩

lemma mid3_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ mid3 x y z :=
  (min3_nonneg hx hy hz).trans (min3_le_mid3 x y z)

lemma max3_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ max3 x y z :=
  (min3_nonneg hx hy hz).trans (min3_le_max3 x y z)

lemma min3_le_of_le {x y z c : ℝ} (hx : x ≤ c) (hy : y ≤ c) (hz : z ≤ c) : min3 x y z ≤ c :=
  (min3_le_max3 x y z).trans (max3_le_of_le hx hy hz)

lemma mid3_le_of_le {x y z c : ℝ} (hx : x ≤ c) (hy : y ≤ c) (hz : z ≤ c) : mid3 x y z ≤ c :=
  (mid3_le_max3 x y z).trans (max3_le_of_le hx hy hz)

lemma continuous_min3 : Continuous (fun p : ℝ × ℝ × ℝ => min3 p.1 p.2.1 p.2.2) := by
  unfold min3
  fun_prop

lemma continuous_max3 : Continuous (fun p : ℝ × ℝ × ℝ => max3 p.1 p.2.1 p.2.2) := by
  unfold max3
  fun_prop

lemma continuous_mid3 : Continuous (fun p : ℝ × ℝ × ℝ => mid3 p.1 p.2.1 p.2.2) := by
  unfold mid3
  exact (((continuous_fst.add (continuous_fst.comp continuous_snd)).add
    (continuous_snd.comp continuous_snd)).sub continuous_min3).sub continuous_max3

/-! ### The nine polynomials on the fundamental sector `R_xyz` -/

/-- Polynomial on polytope `A_xyz`. -/
def FA (x y z : ℝ) : ℝ :=
  -66 + 96 * x - 147 * x ^ 2 + 125 * x ^ 3 + 128 * y - 122 * x * y + 104 * x ^ 2 * y
    - 275 * y ^ 2 + 394 * y ^ 3 + 99 * z - 58 * x * z + 63 * x ^ 2 * z - 98 * y * z
    + 51 * x * y * z + 41 * y ^ 2 * z - 112 * z ^ 2 + 24 * x * z ^ 2 + 72 * y * z ^ 2
    + 50 * z ^ 3

/-- Polynomial on polytope `B_xyz`. -/
def FB (x y z : ℝ) : ℝ :=
  -41 + 52 * x - 73 * x ^ 2 + 25 * x ^ 3 + 108 * y - 66 * x * y + 71 * x ^ 2 * y
    - 294 * y ^ 2 + 56 * x * y ^ 2 + 363 * y ^ 3 + 33 * z + 15 * x * z + 22 * x ^ 2 * z
    - 40 * y * z - 42 * x * y * z + 75 * y ^ 2 * z - 36 * z ^ 2 - 24 * x * z ^ 2
    + 26 * y * z ^ 2 + 20 * z ^ 3

/-- Polynomial on polytope `C_xyz`. -/
def FC (x y _z : ℝ) : ℝ :=
  -22 + 45 * x - 35 * x ^ 2 + 63 * y - 99 * x * y + 82 * x ^ 2 * y
    - 140 * y ^ 2 + 54 * x * y ^ 2 + 179 * y ^ 3

/-- Polynomial on polytope `E_xyz`. -/
def FE (x y _z : ℝ) : ℝ := -12 + 8 * x + 32 * y

/-- Polynomial on polytope `S_xyz`. -/
def FS (x y _z : ℝ) : ℝ := -6 + 8 * x + 16 * y

/-- Polynomial on polytope `T_xyz`. -/
def FT (x y z : ℝ) : ℝ :=
  18 - 30 * x + 12 * x ^ 2 + 42 * y - 20 * x * y - 66 * y ^ 2 - 45 * z + 34 * x * z + 22 * z ^ 2

/-- Polynomial on polytope `U_xyz`. -/
def FU (x y z : ℝ) : ℝ :=
  94 - 1823 * x + 5760 * x ^ 2 - 5128 * x ^ 3 + 54 * y - 168 * x ^ 2 * y + 105 * y ^ 2
    + 1422 * x * z - 2340 * x ^ 2 * z - 192 * y ^ 2 * z - 128 * z ^ 2 - 268 * x * z ^ 2
    + 64 * z ^ 3

/-- Polynomial on polytope `G_xyz`. -/
def FG (x y z : ℝ) : ℝ :=
  5274 - 19833 * x + 18570 * x ^ 2 - 5128 * x ^ 3 - 18024 * y + 44696 * x * y
    - 20664 * x ^ 2 * y + 16158 * y ^ 2 - 19056 * x * y ^ 2 - 4592 * y ^ 3 - 10704 * z
    + 26860 * x * z - 12588 * x ^ 2 * z + 24448 * y * z - 30352 * x * y * z
    - 10980 * y ^ 2 * z + 7240 * z ^ 2 - 9092 * x * z ^ 2 - 8288 * y * z ^ 2 - 1632 * z ^ 3

/-- Polynomial on polytope `H_xyz`. -/
def FH (_x _y z : ℝ) : ℝ := 8 * z

lemma continuous_FA : Continuous (fun p : ℝ × ℝ × ℝ => FA p.1 p.2.1 p.2.2) := by
  unfold FA; fun_prop

lemma continuous_FB : Continuous (fun p : ℝ × ℝ × ℝ => FB p.1 p.2.1 p.2.2) := by
  unfold FB; fun_prop

lemma continuous_FC : Continuous (fun p : ℝ × ℝ × ℝ => FC p.1 p.2.1 p.2.2) := by
  unfold FC; fun_prop

lemma continuous_FE : Continuous (fun p : ℝ × ℝ × ℝ => FE p.1 p.2.1 p.2.2) := by
  unfold FE; fun_prop

lemma continuous_FS : Continuous (fun p : ℝ × ℝ × ℝ => FS p.1 p.2.1 p.2.2) := by
  unfold FS; fun_prop

lemma continuous_FT : Continuous (fun p : ℝ × ℝ × ℝ => FT p.1 p.2.1 p.2.2) := by
  unfold FT; fun_prop

lemma continuous_FU : Continuous (fun p : ℝ × ℝ × ℝ => FU p.1 p.2.1 p.2.2) := by
  unfold FU; fun_prop

lemma continuous_FG : Continuous (fun p : ℝ × ℝ × ℝ => FG p.1 p.2.1 p.2.2) := by
  unfold FG; fun_prop

lemma continuous_FH : Continuous (fun p : ℝ × ℝ × ℝ => FH p.1 p.2.1 p.2.2) := by
  unfold FH; fun_prop

/-! ### Piecewise definition of `F_sector` and `F_witness` -/

/-- The witness restricted to the fundamental sector `0 ≤ y ≤ x ≤ z`, `x + y + z ≤ 3/2`. -/
noncomputable def F_sector (x y z : ℝ) : ℝ :=
  if x + z < 3 / 4 then FA x y z
  else if y + z < 3 / 4 ∧ x + z < 5 / 4 then FB x y z
  else if x + y < 3 / 4 ∧ 3 / 4 ≤ y + z ∧ x + z < 5 / 4 then FC x y z
  else if 3 / 4 ≤ x + y ∧ x + z < 5 / 4 then 0
  else if y + z < 3 / 4 ∧ 5 / 4 ≤ x + z then FE x y z
  else if x + y < 3 / 4 ∧ 3 / 4 ≤ y + z ∧ y + z < 5 / 4 ∧ 5 / 4 ≤ x + z ∧ z < 3 / 4 then
    FS x y z
  else if x + y < 3 / 4 ∧ 3 / 4 ≤ y + z ∧ y + z < 5 / 4 ∧ 5 / 4 ≤ x + z ∧
      3 / 4 ≤ z ∧ 1 / 4 ≤ x then FT x y z
  else if x + y < 3 / 4 ∧ 3 / 4 ≤ y + z ∧ y + z < 5 / 4 ∧ 5 / 4 ≤ x + z ∧ x < 1 / 4 then
    FU x y z
  else if x + y < 3 / 4 ∧ 5 / 4 ≤ y + z then FG x y z
  else if 3 / 4 ≤ x + y ∧ 5 / 4 ≤ x + z then FH x y z
  else 0

/-- The full `S₃`-symmetric Polymath8b §7.4 witness on `ℝ × ℝ × ℝ`. -/
noncomputable def F_witness (p : ℝ × ℝ × ℝ) : ℝ :=
  open Classical in
  if p ∈ simplex3 then
    F_sector (mid3 p.1 p.2.1 p.2.2) (min3 p.1 p.2.1 p.2.2) (max3 p.1 p.2.1 p.2.2)
  else 0

/-! ### Sector evaluation lemmas -/

lemma F_sector_eq_FA {x y z : ℝ} (h : x + z < 3 / 4) : F_sector x y z = FA x y z := by
  unfold F_sector; rw [if_pos h]

lemma F_sector_eq_FB {x y z : ℝ} (h1 : y + z < 3 / 4) (h2 : 3 / 4 ≤ x + z) (h3 : x + z < 5 / 4) :
    F_sector x y z = FB x y z := by
  unfold F_sector
  rw [if_neg (by linarith), if_pos ⟨h1, h3⟩]

lemma F_sector_eq_FC {x y z : ℝ} (h1 : x + y < 3 / 4) (h2 : 3 / 4 ≤ y + z) (h3 : x + z < 5 / 4)
    (hyx : y ≤ x) :
    F_sector x y z = FC x y z := by
  unfold F_sector
  rw [if_neg (by linarith), if_neg (by rintro ⟨h, _⟩; linarith), if_pos ⟨h1, h2, h3⟩]

lemma F_sector_eq_FD {x y z : ℝ} (h1 : 3 / 4 ≤ x + y) (h2 : x + z < 5 / 4)
    (hyz : y ≤ z) (hxz : x ≤ z) :
    F_sector x y z = 0 := by
  unfold F_sector
  rw [if_neg (by linarith), if_neg (by rintro ⟨h, _⟩; linarith),
    if_neg (by rintro ⟨h, _, _⟩; linarith), if_pos ⟨h1, h2⟩]

lemma F_sector_eq_FE {x y z : ℝ} (h1 : y + z < 3 / 4) (h2 : 5 / 4 ≤ x + z) :
    F_sector x y z = FE x y z := by
  unfold F_sector
  rw [if_neg (by linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨_, _, h⟩; linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_pos ⟨h1, h2⟩]

lemma F_sector_eq_FS {x y z : ℝ} (h1 : x + y < 3 / 4) (h2 : 3 / 4 ≤ y + z)
    (h3 : y + z < 5 / 4) (h4 : 5 / 4 ≤ x + z) (h5 : z < 3 / 4) :
    F_sector x y z = FS x y z := by
  unfold F_sector
  rw [if_neg (by linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨_, _, h⟩; linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨h, _⟩; linarith), if_pos ⟨h1, h2, h3, h4, h5⟩]

lemma F_sector_eq_FT {x y z : ℝ} (h1 : x + y < 3 / 4) (h2 : 3 / 4 ≤ y + z)
    (h3 : y + z < 5 / 4) (h4 : 5 / 4 ≤ x + z) (h5 : 3 / 4 ≤ z) (h6 : 1 / 4 ≤ x) :
    F_sector x y z = FT x y z := by
  unfold F_sector
  rw [if_neg (by linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨_, _, h⟩; linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨h, _⟩; linarith),
    if_neg (by rintro ⟨_, _, _, _, h⟩; linarith),
    if_pos ⟨h1, h2, h3, h4, h5, h6⟩]

lemma F_sector_eq_FU {x y z : ℝ} (h1 : x + y < 3 / 4) (h2 : 3 / 4 ≤ y + z)
    (h3 : y + z < 5 / 4) (h4 : 5 / 4 ≤ x + z) (h5 : x < 1 / 4) :
    F_sector x y z = FU x y z := by
  unfold F_sector
  rw [if_neg (by linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨_, _, h⟩; linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨h, _⟩; linarith),
    if_neg (by rintro ⟨_, _, _, _, h⟩; linarith),
    if_neg (by rintro ⟨_, _, _, _, _, h⟩; linarith),
    if_pos ⟨h1, h2, h3, h4, h5⟩]

lemma F_sector_eq_FG {x y z : ℝ} (h1 : x + y < 3 / 4) (h2 : 5 / 4 ≤ y + z) (hyx : y ≤ x) :
    F_sector x y z = FG x y z := by
  unfold F_sector
  rw [if_neg (by linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨_, _, h⟩; linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨h, _⟩; linarith),
    if_neg (by rintro ⟨_, _, h, _, _⟩; linarith),
    if_neg (by rintro ⟨_, _, h, _, _, _⟩; linarith),
    if_neg (by rintro ⟨_, _, h, _, _⟩; linarith),
    if_pos ⟨h1, h2⟩]

lemma F_sector_eq_FH {x y z : ℝ} (h1 : 3 / 4 ≤ x + y) (h2 : 5 / 4 ≤ x + z) (hxz : x ≤ z) :
    F_sector x y z = FH x y z := by
  unfold F_sector
  rw [if_neg (by linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨h, _, _⟩; linarith), if_neg (by rintro ⟨_, h⟩; linarith),
    if_neg (by rintro ⟨h, _⟩; linarith),
    if_neg (by rintro ⟨h, _, _, _, _⟩; linarith),
    if_neg (by rintro ⟨h, _, _, _, _, _⟩; linarith),
    if_neg (by rintro ⟨h, _, _, _, _⟩; linarith),
    if_neg (by rintro ⟨h, _⟩; linarith),
    if_pos ⟨h1, h2⟩]

/-! ### Evaluation of `F_witness` on ordered sectors -/

lemma F_witness_eq_xyz {x y z : ℝ} (hmem : (x, y, z) ∈ simplex3) (hyx : y ≤ x) (hxz : x ≤ z) :
    F_witness (x, y, z) = F_sector x y z := by
  simp only [F_witness, if_pos hmem, mid3_eq_of_le hyx hxz,
    min3_eq_of_le hyx hxz, max3_eq_of_le hyx hxz]

lemma F_witness_eq_yzx {x y z : ℝ} (hmem : (x, y, z) ∈ simplex3) (hzy : z ≤ y) (hyx : y ≤ x) :
    F_witness (x, y, z) = F_sector y z x := by
  simp only [F_witness, if_pos hmem, mid3_eq_yzx hzy hyx,
    min3_eq_yzx hzy hyx, max3_eq_yzx hzy hyx]

lemma F_witness_eq_zyx {x y z : ℝ} (hmem : (x, y, z) ∈ simplex3) (hyz : y ≤ z) (hzx : z ≤ x) :
    F_witness (x, y, z) = F_sector z y x := by
  simp only [F_witness, if_pos hmem, mid3_eq_zyx hyz hzx,
    min3_eq_zyx hyz hzx, max3_eq_zyx hyz hzx]

/-! ### Core witness properties: support, symmetry, measurability, boundedness -/

lemma F_witness_support_subset : ∀ p, p ∉ simplex3 → F_witness p = 0 := by
  intro p hp
  simp [F_witness, hp]

lemma simplex3_swap12 (x y z : ℝ) : (y, x, z) ∈ simplex3 ↔ (x, y, z) ∈ simplex3 := by
  simp only [simplex3, mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, h3, by linarith⟩

lemma simplex3_swap23 (x y z : ℝ) : (x, z, y) ∈ simplex3 ↔ (x, y, z) ∈ simplex3 := by
  simp only [simplex3, mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h3, h2, by linarith⟩

lemma F_witness_symmetric : IsSymmetric3 F_witness := by
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩
  · simp only [F_witness, mid3_swap12, min3_swap12, max3_swap12]
    open Classical in exact if_congr (simplex3_swap12 x y z) rfl rfl
  · simp only [F_witness, mid3_swap23, min3_swap23, max3_swap23]
    open Classical in exact if_congr (simplex3_swap23 x y z) rfl rfl

lemma measurable_F_sector :
    Measurable (fun p : ℝ × ℝ × ℝ => F_sector p.1 p.2.1 p.2.2) := by
  unfold F_sector
  have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
  have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.comp measurable_snd
  have h12 : Measurable (fun p : ℝ × ℝ × ℝ => p.1 + p.2.1) := h1.add h2
  have h23 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1 + p.2.2) := h2.add h3
  have h13 : Measurable (fun p : ℝ × ℝ × ℝ => p.1 + p.2.2) := h1.add h3
  have m_lt_13_34 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 + p.2.2 < 3 / 4} :=
    measurableSet_lt h13 measurable_const
  have m_lt_13_54 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 + p.2.2 < 5 / 4} :=
    measurableSet_lt h13 measurable_const
  have m_le_13_54 : MeasurableSet {p : ℝ × ℝ × ℝ | 5 / 4 ≤ p.1 + p.2.2} :=
    measurableSet_le measurable_const h13
  have m_lt_23_34 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 + p.2.2 < 3 / 4} :=
    measurableSet_lt h23 measurable_const
  have m_le_23_34 : MeasurableSet {p : ℝ × ℝ × ℝ | 3 / 4 ≤ p.2.1 + p.2.2} :=
    measurableSet_le measurable_const h23
  have m_lt_23_54 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 + p.2.2 < 5 / 4} :=
    measurableSet_lt h23 measurable_const
  have m_le_23_54 : MeasurableSet {p : ℝ × ℝ × ℝ | 5 / 4 ≤ p.2.1 + p.2.2} :=
    measurableSet_le measurable_const h23
  have m_lt_12_34 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 + p.2.1 < 3 / 4} :=
    measurableSet_lt h12 measurable_const
  have m_le_12_34 : MeasurableSet {p : ℝ × ℝ × ℝ | 3 / 4 ≤ p.1 + p.2.1} :=
    measurableSet_le measurable_const h12
  have m_lt_3_34 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 < 3 / 4} :=
    measurableSet_lt h3 measurable_const
  have m_le_3_34 : MeasurableSet {p : ℝ × ℝ × ℝ | 3 / 4 ≤ p.2.2} :=
    measurableSet_le measurable_const h3
  have m_lt_1_14 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 < 1 / 4} :=
    measurableSet_lt h1 measurable_const
  have m_le_1_14 : MeasurableSet {p : ℝ × ℝ × ℝ | 1 / 4 ≤ p.1} :=
    measurableSet_le measurable_const h1
  refine Measurable.ite m_lt_13_34 continuous_FA.measurable ?_
  refine Measurable.ite (m_lt_23_34.inter m_lt_13_54) continuous_FB.measurable ?_
  refine Measurable.ite (m_lt_12_34.inter (m_le_23_34.inter m_lt_13_54)) continuous_FC.measurable ?_
  refine Measurable.ite (m_le_12_34.inter m_lt_13_54) measurable_const ?_
  refine Measurable.ite (m_lt_23_34.inter m_le_13_54) continuous_FE.measurable ?_
  refine Measurable.ite
    (m_lt_12_34.inter (m_le_23_34.inter (m_lt_23_54.inter (m_le_13_54.inter m_lt_3_34))))
    continuous_FS.measurable ?_
  refine Measurable.ite
    (m_lt_12_34.inter
      (m_le_23_34.inter (m_lt_23_54.inter (m_le_13_54.inter (m_le_3_34.inter m_le_1_14)))))
    continuous_FT.measurable ?_
  refine Measurable.ite
    (m_lt_12_34.inter (m_le_23_34.inter (m_lt_23_54.inter (m_le_13_54.inter m_lt_1_14))))
    continuous_FU.measurable ?_
  refine Measurable.ite (m_lt_12_34.inter m_le_23_54) continuous_FG.measurable ?_
  refine Measurable.ite (m_le_12_34.inter m_le_13_54) continuous_FH.measurable measurable_const

lemma measurableSet_simplex3 : MeasurableSet simplex3 := by
  unfold simplex3
  have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
  have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.comp measurable_snd
  exact (measurableSet_le measurable_const h1).inter
    ((measurableSet_le measurable_const h2).inter
      ((measurableSet_le measurable_const h3).inter
        (measurableSet_le ((h1.add h2).add h3) measurable_const)))

lemma F_witness_measurable : Measurable F_witness := by
  unfold F_witness
  have hsort : Measurable (fun p : ℝ × ℝ × ℝ =>
      (mid3 p.1 p.2.1 p.2.2, min3 p.1 p.2.1 p.2.2, max3 p.1 p.2.1 p.2.2)) :=
    continuous_mid3.measurable.prodMk (continuous_min3.measurable.prodMk continuous_max3.measurable)
  exact Measurable.ite measurableSet_simplex3 (measurable_F_sector.comp hsort) measurable_const

private lemma abs_ite_le {P : Prop} [Decidable P] {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |(if P then a else b)| ≤ C := by
  by_cases h : P <;> simp [h, ha, hb]

private lemma abs_F_sector_le {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    |F_sector x y z| ≤ 2000000 := by
  have hx2' : x ^ 2 ≤ 4 := by nlinarith
  have hy2' : y ^ 2 ≤ 4 := by nlinarith
  have hz2' : z ^ 2 ≤ 4 := by nlinarith
  have hx3' : x ^ 3 ≤ 8 := by nlinarith
  have hy3' : y ^ 3 ≤ 8 := by nlinarith
  have hz3' : z ^ 3 ≤ 8 := by nlinarith
  have hxy : x * y ≤ 4 := by nlinarith
  have hxz : x * z ≤ 4 := by nlinarith
  have hyz : y * z ≤ 4 := by nlinarith
  have hx2y : x ^ 2 * y ≤ 8 := by nlinarith
  have hx2z : x ^ 2 * z ≤ 8 := by nlinarith
  have hxy2 : x * y ^ 2 ≤ 8 := by nlinarith
  have hxz2 : x * z ^ 2 ≤ 8 := by nlinarith
  have hy2z : y ^ 2 * z ≤ 8 := by nlinarith
  have hyz2 : y * z ^ 2 ≤ 8 := by nlinarith
  have hxyz : x * y * z ≤ 8 := by nlinarith
  have hnn : 0 ≤ x ^ 2 ∧ 0 ≤ y ^ 2 ∧ 0 ≤ z ^ 2 ∧ 0 ≤ x ^ 3 ∧ 0 ≤ y ^ 3 ∧ 0 ≤ z ^ 3 ∧
      0 ≤ x * y ∧ 0 ≤ x * z ∧ 0 ≤ y * z ∧ 0 ≤ x ^ 2 * y ∧ 0 ≤ x ^ 2 * z ∧
      0 ≤ x * y ^ 2 ∧ 0 ≤ x * z ^ 2 ∧ 0 ≤ y ^ 2 * z ∧ 0 ≤ y * z ^ 2 ∧ 0 ≤ x * y * z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  have hA : |FA x y z| ≤ 2000000 := by unfold FA; rw [abs_le]; constructor <;> linarith
  have hB : |FB x y z| ≤ 2000000 := by unfold FB; rw [abs_le]; constructor <;> linarith
  have hC : |FC x y z| ≤ 2000000 := by unfold FC; rw [abs_le]; constructor <;> linarith
  have hE : |FE x y z| ≤ 2000000 := by unfold FE; rw [abs_le]; constructor <;> linarith
  have hS : |FS x y z| ≤ 2000000 := by unfold FS; rw [abs_le]; constructor <;> linarith
  have hT : |FT x y z| ≤ 2000000 := by unfold FT; rw [abs_le]; constructor <;> linarith
  have hU : |FU x y z| ≤ 2000000 := by unfold FU; rw [abs_le]; constructor <;> linarith
  have hG : |FG x y z| ≤ 2000000 := by unfold FG; rw [abs_le]; constructor <;> linarith
  have hH : |FH x y z| ≤ 2000000 := by unfold FH; rw [abs_le]; constructor <;> linarith
  have h0 : |(0 : ℝ)| ≤ 2000000 := by norm_num
  unfold F_sector
  repeat' refine abs_ite_le (by assumption) ?_
  exact h0

lemma F_witness_bounded : ∃ C : ℝ, ∀ p, |F_witness p| ≤ C := by
  refine ⟨2000000, fun p => ?_⟩
  by_cases hp : p ∈ simplex3
  · rw [F_witness, if_pos hp]
    rcases hp with ⟨h1, h2, h3, hsum⟩
    have h1' : p.1 ≤ 2 := by linarith
    have h2' : p.2.1 ≤ 2 := by linarith
    have h3' : p.2.2 ≤ 2 := by linarith
    exact abs_F_sector_le (mid3_nonneg h1 h2 h3) (mid3_le_of_le h1' h2' h3')
      (min3_nonneg h1 h2 h3) (min3_le_of_le h1' h2' h3')
      (max3_nonneg h1 h2 h3) (max3_le_of_le h1' h2' h3')
  · rw [F_witness, if_neg hp, abs_zero]
    norm_num

/-! ### Reusable helpers for `intervalIntegral` evaluation -/

lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma intervalIntegral_eq_of_hasDerivAt_poly {f F : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t, HasDerivAt F (f t) t) (hcont : Continuous f) :
    ∫ t in a..b, f t = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable a b)

private lemma hasDerivAt_monom (c : ℝ) (n : ℕ) (k : ℝ) (hk : k = (n : ℝ) + 1) (t : ℝ) :
    HasDerivAt (fun u => c / k * u ^ (n + 1)) (c * t ^ n) t := by
  have h := (hasDerivAt_pow (n + 1) t).const_mul (c / k)
  have hne : k ≠ 0 := by rw [hk]; positivity
  exact h.congr_deriv (by simp only [Nat.add_sub_cancel]; rw [hk]; push_cast; field_simp [hne])

/-- Evaluate a polynomial `intervalIntegral` of degree up to 3. -/
lemma integral_poly3 (a b c₀ c₁ c₂ c₃ : ℝ) :
    ∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4) -
      (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3 + c₃ / 4 * a ^ 4) := by
  refine intervalIntegral_eq_of_hasDerivAt_poly
    (f := fun t => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)
    (F := fun u => c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4)
    (fun t => ?_) (by fun_prop)
  have h0 : HasDerivAt (fun u => c₀ * u) c₀ t := by
    simpa using (hasDerivAt_id t).const_mul c₀
  have h1 := hasDerivAt_monom c₁ 1 2 (by norm_num) t
  have h2 := hasDerivAt_monom c₂ 2 3 (by norm_num) t
  have h3 := hasDerivAt_monom c₃ 3 4 (by norm_num) t
  have hd : HasDerivAt
      (fun u => c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4)
      (c₀ + c₁ * t ^ 1 + c₂ * t ^ 2 + c₃ * t ^ 3) t :=
    ((h0.add h1).add h2).add h3
  exact hd.congr_deriv (by ring)

/-- Evaluate a polynomial `intervalIntegral` of degree up to 6. -/
lemma integral_poly6 (a b c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    ∫ t in a..b,
        (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4 +
        c₄ / 5 * b ^ 5 + c₅ / 6 * b ^ 6 + c₆ / 7 * b ^ 7) -
      (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3 + c₃ / 4 * a ^ 4 +
        c₄ / 5 * a ^ 5 + c₅ / 6 * a ^ 6 + c₆ / 7 * a ^ 7) := by
  refine intervalIntegral_eq_of_hasDerivAt_poly
    (f := fun t => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6)
    (F := fun u => c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4 +
      c₄ / 5 * u ^ 5 + c₅ / 6 * u ^ 6 + c₆ / 7 * u ^ 7)
    (fun t => ?_) (by fun_prop)
  have h0 : HasDerivAt (fun u => c₀ * u) c₀ t := by
    simpa using (hasDerivAt_id t).const_mul c₀
  have h1 := hasDerivAt_monom c₁ 1 2 (by norm_num) t
  have h2 := hasDerivAt_monom c₂ 2 3 (by norm_num) t
  have h3 := hasDerivAt_monom c₃ 3 4 (by norm_num) t
  have h4 := hasDerivAt_monom c₄ 4 5 (by norm_num) t
  have h5 := hasDerivAt_monom c₅ 5 6 (by norm_num) t
  have h6 := hasDerivAt_monom c₆ 6 7 (by norm_num) t
  have hd : HasDerivAt
      (fun u => c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4 +
        c₄ / 5 * u ^ 5 + c₅ / 6 * u ^ 6 + c₆ / 7 * u ^ 7)
      (c₀ + c₁ * t ^ 1 + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6) t :=
    (((((h0.add h1).add h2).add h3).add h4).add h5).add h6
  exact hd.congr_deriv (by ring)

/-- Evaluate a polynomial `intervalIntegral` of degree up to 9. -/
lemma integral_poly9 (a b c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) :
    ∫ t in a..b,
        (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 +
          c₆ * t ^ 6 + c₇ * t ^ 7 + c₈ * t ^ 8 + c₉ * t ^ 9) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4 +
        c₄ / 5 * b ^ 5 + c₅ / 6 * b ^ 6 + c₆ / 7 * b ^ 7 + c₇ / 8 * b ^ 8 +
        c₈ / 9 * b ^ 9 + c₉ / 10 * b ^ 10) -
      (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3 + c₃ / 4 * a ^ 4 +
        c₄ / 5 * a ^ 5 + c₅ / 6 * a ^ 6 + c₆ / 7 * a ^ 7 + c₇ / 8 * a ^ 8 +
        c₈ / 9 * a ^ 9 + c₉ / 10 * a ^ 10) := by
  refine intervalIntegral_eq_of_hasDerivAt_poly
    (f := fun t => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 +
      c₆ * t ^ 6 + c₇ * t ^ 7 + c₈ * t ^ 8 + c₉ * t ^ 9)
    (F := fun u => c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4 +
      c₄ / 5 * u ^ 5 + c₅ / 6 * u ^ 6 + c₆ / 7 * u ^ 7 + c₇ / 8 * u ^ 8 +
      c₈ / 9 * u ^ 9 + c₉ / 10 * u ^ 10)
    (fun t => ?_) (by fun_prop)
  have h0 : HasDerivAt (fun u => c₀ * u) c₀ t := by
    simpa using (hasDerivAt_id t).const_mul c₀
  have h1 := hasDerivAt_monom c₁ 1 2 (by norm_num) t
  have h2 := hasDerivAt_monom c₂ 2 3 (by norm_num) t
  have h3 := hasDerivAt_monom c₃ 3 4 (by norm_num) t
  have h4 := hasDerivAt_monom c₄ 4 5 (by norm_num) t
  have h5 := hasDerivAt_monom c₅ 5 6 (by norm_num) t
  have h6 := hasDerivAt_monom c₆ 6 7 (by norm_num) t
  have h7 := hasDerivAt_monom c₇ 7 8 (by norm_num) t
  have h8 := hasDerivAt_monom c₈ 8 9 (by norm_num) t
  have h9 := hasDerivAt_monom c₉ 9 10 (by norm_num) t
  have hd : HasDerivAt
      (fun u => c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4 +
        c₄ / 5 * u ^ 5 + c₅ / 6 * u ^ 6 + c₆ / 7 * u ^ 7 + c₇ / 8 * u ^ 8 +
        c₈ / 9 * u ^ 9 + c₉ / 10 * u ^ 10)
      (c₀ + c₁ * t ^ 1 + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 +
        c₆ * t ^ 6 + c₇ * t ^ 7 + c₈ * t ^ 8 + c₉ * t ^ 9) t :=
    ((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9
  exact hd.congr_deriv (by ring)

lemma F_witness_intervalIntegrable_z (x y a b : ℝ) :
    IntervalIntegrable (fun z => F_witness (x, y, z)) volume a b := by
  have hm : Measurable (fun z : ℝ => F_witness (x, y, z)) :=
    F_witness_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨C, hC⟩ := F_witness_bounded
  have hbound : ∀ z : ℝ, ‖F_witness (x, y, z)‖ ≤ C := fun z =>
    Real.norm_eq_abs _ ▸ hC (x, y, z)
  exact ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound),
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)⟩

lemma marginalZ_symm (x y : ℝ) : marginalZ F_witness y x = marginalZ F_witness x y := by
  unfold marginalZ
  have h1 : 3 / 2 - y - x = 3 / 2 - x - y := by ring
  rw [h1]
  refine intervalIntegral.integral_congr fun z _ => ?_
  exact F_witness_symmetric.1 x y z

end GEHPrimeGaps.Variational
