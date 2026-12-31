/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Variational.EvalI1
public import GEHPrimeGaps.Variational.EvalI2
public import GEHPrimeGaps.Variational.MeasureHelpers

/-!
# Exact evaluation of `funcI F_witness`

Partitions the open fundamental sector `R_xyz = {0 < y < x < z, x + y + z < 3/2}` into the ten
disjoint polytopes `A, B, C, D, E, S, T, U, G, H` (with `F = 0` on `D`), converts each piece to
its iterated `intervalIntegral` using `MeasureHelpers`, sums the exact rational values from
`EvalI1` and `EvalI2` to evaluate `∫ p in R_xyz, (F_witness p) ^ 2`, and multiplies by `6` via
`funcI_eq_six_R_xyz` to obtain `funcI F_witness = 62082439864241 / 507343011840`.
-/

@[expose] public section

open MeasureTheory Set

namespace GEHPrimeGaps.Variational

section PolytopeDefs

private def PA : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 (3 / 8) ∧ p.2.1 ∈ Ioo 0 p.1 ∧ p.2.2 ∈ Ioo p.1 (3 / 4 - p.1)}

private def PB1 : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ∈ Ioo (3 / 8) (5 / 8) ∧ p.1 ∈ Ioo (3 / 4 - p.2.2) p.2.2 ∧
    p.2.1 ∈ Ioo 0 (3 / 4 - p.2.2)}

private def PB2 : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ∈ Ioo (5 / 8) (3 / 4) ∧ p.1 ∈ Ioo (3 / 4 - p.2.2) (5 / 4 - p.2.2) ∧
    p.2.1 ∈ Ioo 0 (3 / 4 - p.2.2)}

private def PC1 : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Ioo 0 (1 / 8) ∧ p.1 ∈ Ioo p.2.1 (p.2.1 + 1 / 2) ∧
    p.2.2 ∈ Ioo (3 / 4 - p.2.1) (5 / 4 - p.1)}

private def PC2 : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Ioo (1 / 8) (1 / 4) ∧ p.1 ∈ Ioo p.2.1 (3 / 4 - p.2.1) ∧
    p.2.2 ∈ Ioo (3 / 4 - p.2.1) (5 / 4 - p.1)}

private def PC3 : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Ioo (1 / 4) (3 / 8) ∧ p.1 ∈ Ioo p.2.1 (3 / 4 - p.2.1) ∧
    p.2.2 ∈ Ioo (3 / 4 - p.2.1) (3 / 2 - p.1 - p.2.1)}

private def PD : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ R_xyz ∧ 3 / 4 < p.1 + p.2.1 ∧ p.1 + p.2.2 < 5 / 4}

private def PE : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ∈ Ioo (5 / 8) (3 / 4) ∧ p.1 ∈ Ioo (5 / 4 - p.2.2) p.2.2 ∧
    p.2.1 ∈ Ioo 0 (3 / 4 - p.2.2)}

private def PS1 : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Ioo 0 (1 / 8) ∧ p.2.2 ∈ Ioo (3 / 4 - p.2.1) (3 / 4) ∧
    p.1 ∈ Ioo (5 / 4 - p.2.2) (3 / 4 - p.2.1)}

private def PS2 : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Ioo (1 / 8) (1 / 4) ∧ p.2.2 ∈ Ioo (p.2.1 + 1 / 2) (3 / 4) ∧
    p.1 ∈ Ioo (5 / 4 - p.2.2) (3 / 4 - p.2.1)}

private def PT1 : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ∈ Ioo (3 / 4) 1 ∧ p.1 ∈ Ioo (5 / 4 - p.2.2) (3 / 2 - p.2.2) ∧
    p.2.1 ∈ Ioo 0 (3 / 2 - p.1 - p.2.2)}

private def PT2 : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ∈ Ioo 1 (5 / 4) ∧ p.1 ∈ Ioo (1 / 4) (3 / 2 - p.2.2) ∧
    p.2.1 ∈ Ioo 0 (3 / 2 - p.1 - p.2.2)}

private def PU : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 (1 / 4) ∧ p.2.1 ∈ Ioo 0 p.1 ∧ p.2.2 ∈ Ioo (5 / 4 - p.1) (5 / 4 - p.2.1)}

private def PG : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 (1 / 4) ∧ p.2.1 ∈ Ioo 0 p.1 ∧
    p.2.2 ∈ Ioo (5 / 4 - p.2.1) (3 / 2 - p.1 - p.2.1)}

private def PH1 : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (5 / 8) (3 / 4) ∧ p.2.1 ∈ Ioo (3 / 4 - p.1) (3 / 2 - 2 * p.1) ∧
    p.2.2 ∈ Ioo p.1 (3 / 2 - p.1 - p.2.1)}

private def PH2 : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (1 / 2) (5 / 8) ∧ p.2.1 ∈ Ioo (3 / 4 - p.1) (1 / 4) ∧
    p.2.2 ∈ Ioo (5 / 4 - p.1) (3 / 2 - p.1 - p.2.1)}

private def PB : Set (ℝ × ℝ × ℝ) := PB1 ∪ PB2
private def PC : Set (ℝ × ℝ × ℝ) := PC1 ∪ PC2 ∪ PC3
private def PS : Set (ℝ × ℝ × ℝ) := PS1 ∪ PS2
private def PT : Set (ℝ × ℝ × ℝ) := PT1 ∪ PT2
private def PH : Set (ℝ × ℝ × ℝ) := PH1 ∪ PH2

private lemma hsA : PA ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨c,d,e,by linarith⟩
private lemma hsB1 : PB1 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨e,by linarith,d,by linarith⟩
private lemma hsB2 : PB2 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨e,by linarith,by linarith,by linarith⟩
private lemma hsC1 : PC1 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨a,c,by linarith,by linarith⟩
private lemma hsC2 : PC2 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨by linarith,c,by linarith,by linarith⟩
private lemma hsC3 : PC3 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨by linarith,c,by linarith,by linarith⟩
private lemma hsD : PD ⊆ R_xyz := fun _ h => h.1
private lemma hsE : PE ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨e,by linarith,d,by linarith⟩
private lemma hsS1 : PS1 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨a,by linarith,by linarith,by linarith⟩
private lemma hsS2 : PS2 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
private lemma hsT1 : PT1 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨e,by linarith,by linarith,by linarith⟩
private lemma hsT2 : PT2 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨e,by linarith,by linarith,by linarith⟩
private lemma hsU : PU ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨c,d,by linarith,by linarith⟩
private lemma hsG : PG ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨c,d,by linarith,by linarith⟩
private lemma hsH1 : PH1 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨by linarith,by linarith,e,by linarith⟩
private lemma hsH2 : PH2 ⊆ R_xyz := by
  rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private lemma hsB : PB ⊆ R_xyz := union_subset hsB1 hsB2
private lemma hsC : PC ⊆ R_xyz := union_subset (union_subset hsC1 hsC2) hsC3
private lemma hsS : PS ⊆ R_xyz := union_subset hsS1 hsS2
private lemma hsT : PT ⊆ R_xyz := union_subset hsT1 hsT2
private lemma hsH : PH ⊆ R_xyz := union_subset hsH1 hsH2

private lemma hmA : MeasurableSet PA :=
  ms_tri continuous_const continuous_fst continuous_const
    continuous_const (continuous_fst.comp continuous_snd) continuous_fst
    continuous_fst (continuous_snd.comp continuous_snd) (continuous_const.sub continuous_fst)

private lemma hmB1 : MeasurableSet PB1 :=
  ms_tri continuous_const (continuous_snd.comp continuous_snd) continuous_const
    (continuous_const.sub (continuous_snd.comp continuous_snd)) continuous_fst
    (continuous_snd.comp continuous_snd)
    continuous_const (continuous_fst.comp continuous_snd)
    (continuous_const.sub (continuous_snd.comp continuous_snd))

private lemma hmB2 : MeasurableSet PB2 :=
  ms_tri continuous_const (continuous_snd.comp continuous_snd) continuous_const
    (continuous_const.sub (continuous_snd.comp continuous_snd)) continuous_fst
    (continuous_const.sub (continuous_snd.comp continuous_snd))
    continuous_const (continuous_fst.comp continuous_snd)
    (continuous_const.sub (continuous_snd.comp continuous_snd))

private lemma hmC1 : MeasurableSet PC1 :=
  ms_tri continuous_const (continuous_fst.comp continuous_snd) continuous_const
    (continuous_fst.comp continuous_snd) continuous_fst
    ((continuous_fst.comp continuous_snd).add continuous_const)
    (continuous_const.sub (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd) (continuous_const.sub continuous_fst)

private lemma hmC2 : MeasurableSet PC2 :=
  ms_tri continuous_const (continuous_fst.comp continuous_snd) continuous_const
    (continuous_fst.comp continuous_snd) continuous_fst
    (continuous_const.sub (continuous_fst.comp continuous_snd))
    (continuous_const.sub (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd) (continuous_const.sub continuous_fst)

private lemma hmC3 : MeasurableSet PC3 :=
  ms_tri continuous_const (continuous_fst.comp continuous_snd) continuous_const
    (continuous_fst.comp continuous_snd) continuous_fst
    (continuous_const.sub (continuous_fst.comp continuous_snd))
    (continuous_const.sub (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)
    ((continuous_const.sub continuous_fst).sub (continuous_fst.comp continuous_snd))

private lemma hmD : MeasurableSet PD := measurableSet_R_xyz.inter
  ((isOpen_lt continuous_const (continuous_fst.add (continuous_fst.comp continuous_snd))).inter
    (isOpen_lt (continuous_fst.add (continuous_snd.comp continuous_snd))
      continuous_const)).measurableSet

private lemma hmE : MeasurableSet PE :=
  ms_tri continuous_const (continuous_snd.comp continuous_snd) continuous_const
    (continuous_const.sub (continuous_snd.comp continuous_snd)) continuous_fst
    (continuous_snd.comp continuous_snd)
    continuous_const (continuous_fst.comp continuous_snd)
    (continuous_const.sub (continuous_snd.comp continuous_snd))

private lemma hmS1 : MeasurableSet PS1 :=
  ms_tri continuous_const (continuous_fst.comp continuous_snd) continuous_const
    (continuous_const.sub (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd) continuous_const
    (continuous_const.sub (continuous_snd.comp continuous_snd)) continuous_fst
    (continuous_const.sub (continuous_fst.comp continuous_snd))

private lemma hmS2 : MeasurableSet PS2 :=
  ms_tri continuous_const (continuous_fst.comp continuous_snd) continuous_const
    ((continuous_fst.comp continuous_snd).add continuous_const)
    (continuous_snd.comp continuous_snd) continuous_const
    (continuous_const.sub (continuous_snd.comp continuous_snd)) continuous_fst
    (continuous_const.sub (continuous_fst.comp continuous_snd))

private lemma hmT1 : MeasurableSet PT1 :=
  ms_tri continuous_const (continuous_snd.comp continuous_snd) continuous_const
    (continuous_const.sub (continuous_snd.comp continuous_snd)) continuous_fst
    (continuous_const.sub (continuous_snd.comp continuous_snd))
    continuous_const (continuous_fst.comp continuous_snd)
    ((continuous_const.sub continuous_fst).sub (continuous_snd.comp continuous_snd))

private lemma hmT2 : MeasurableSet PT2 :=
  ms_tri continuous_const (continuous_snd.comp continuous_snd) continuous_const
    continuous_const continuous_fst (continuous_const.sub (continuous_snd.comp continuous_snd))
    continuous_const (continuous_fst.comp continuous_snd)
    ((continuous_const.sub continuous_fst).sub (continuous_snd.comp continuous_snd))

private lemma hmU : MeasurableSet PU :=
  ms_tri continuous_const continuous_fst continuous_const
    continuous_const (continuous_fst.comp continuous_snd) continuous_fst
    (continuous_const.sub continuous_fst) (continuous_snd.comp continuous_snd)
    (continuous_const.sub (continuous_fst.comp continuous_snd))

private lemma hmG : MeasurableSet PG :=
  ms_tri continuous_const continuous_fst continuous_const
    continuous_const (continuous_fst.comp continuous_snd) continuous_fst
    (continuous_const.sub (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)
    ((continuous_const.sub continuous_fst).sub (continuous_fst.comp continuous_snd))

private lemma hmH1 : MeasurableSet PH1 :=
  ms_tri continuous_const continuous_fst continuous_const
    (continuous_const.sub continuous_fst) (continuous_fst.comp continuous_snd)
    (continuous_const.sub (continuous_const.mul continuous_fst))
    continuous_fst (continuous_snd.comp continuous_snd)
    ((continuous_const.sub continuous_fst).sub (continuous_fst.comp continuous_snd))

private lemma hmH2 : MeasurableSet PH2 :=
  ms_tri continuous_const continuous_fst continuous_const
    (continuous_const.sub continuous_fst) (continuous_fst.comp continuous_snd) continuous_const
    (continuous_const.sub continuous_fst) (continuous_snd.comp continuous_snd)
    ((continuous_const.sub continuous_fst).sub (continuous_fst.comp continuous_snd))

private lemma hmB : MeasurableSet PB := hmB1.union hmB2
private lemma hmC : MeasurableSet PC := (hmC1.union hmC2).union hmC3
private lemma hmS : MeasurableSet PS := hmS1.union hmS2
private lemma hmT : MeasurableSet PT := hmT1.union hmT2
private lemma hmH : MeasurableSet PH := hmH1.union hmH2

private lemma val_PA : ∫ p in PA, (F_witness p) ^ 2 = 510146607951 / 37580963840 := by
  refine (setIntegral_congr_fun hmA (g := fun p => (FA p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
    rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsA hp)) (hsA hp).2.1.le (hsA hp).2.2.1.le,
      F_sector_eq_FA (by linarith [hp.2.2.2])])).trans ?_
  refine (integral_polytope_xyz (fun p => (FA p.1 p.2.1 p.2.2) ^ 2) (continuous_FA.pow 2)
    PA hmA (hsA.trans R_xyz_subset_simplex3)
    (a := 0) (b := 3 / 8) (c := fun _ => 0) (d := fun x => x)
    (e := fun x _ => x) (g := fun x _ => -1 * x + 3 / 4)
    (by norm_num) (fun x hx => hx.1.le) (fun x hx _ _ => by linarith [hx.2])
    (fun _ _ _ => by simp only [PA, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
      ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
      ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩⟩)).trans int_IA

private lemma val_PB : ∫ p in PB, (F_witness p) ^ 2 = 651228330271 / 190253629440 := by
  have h1 : ∫ p in PB1, (F_witness p) ^ 2 = 45659974501 / 19025362944 := by
    refine (setIntegral_congr_fun hmB1 (g := fun p => (FB p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsB1 hp)) (hsB1 hp).2.1.le (hsB1 hp).2.2.1.le,
        F_sector_eq_FB (by linarith [hp.2.2.2]) (by linarith [hp.2.1.1])
          (by linarith [hp.1.2, hp.2.1.2])])).trans ?_
    refine (integral_polytope_zxy (fun p => (FB p.1 p.2.1 p.2.2) ^ 2) (continuous_FB.pow 2)
      PB1 hmB1 (hsB1.trans R_xyz_subset_simplex3)
      (a := 3 / 8) (b := 5 / 8) (c := fun z => -1 * z + 3 / 4) (d := fun z => z)
      (e := fun _ _ => 0) (g := fun z _ => -1 * z + 3 / 4)
      (by norm_num) (fun z hz => by linarith [hz.1]) (fun z hz _ _ => by linarith [hz.2])
      (fun _ _ _ => by simp only [PB1, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,d⟩,⟨e,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,d⟩,⟨e,by linarith⟩⟩⟩)).trans int_IB1
  have h2 : ∫ p in PB2, (F_witness p) ^ 2 = 64876195087 / 63417876480 := by
    refine (setIntegral_congr_fun hmB2 (g := fun p => (FB p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsB2 hp)) (hsB2 hp).2.1.le (hsB2 hp).2.2.1.le,
        F_sector_eq_FB (by linarith [hp.2.2.2]) (by linarith [hp.2.1.1])
          (by linarith [hp.2.1.2])])).trans ?_
    refine (integral_polytope_zxy (fun p => (FB p.1 p.2.1 p.2.2) ^ 2) (continuous_FB.pow 2)
      PB2 hmB2 (hsB2.trans R_xyz_subset_simplex3)
      (a := 5 / 8) (b := 3 / 4) (c := fun z => -1 * z + 3 / 4) (d := fun z => -1 * z + 5 / 4)
      (e := fun _ _ => 0) (g := fun z _ => -1 * z + 3 / 4)
      (by norm_num) (fun _ _ => by linarith) (fun z hz _ _ => by linarith [hz.2])
      (fun _ _ _ => by simp only [PB2, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,by linarith⟩,⟨e,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,by linarith⟩,⟨e,by linarith⟩⟩⟩)).trans
      int_IB2
  have hd : Disjoint PB1 PB2 := by
    rw [disjoint_left]; rintro p h1 h2; linarith [h1.1.2, h2.1.1]
  rw [show PB = PB1 ∪ PB2 from rfl,
    setIntegral_union hd hmB2
      (integrableOn_F_sq_simplex3.mono_set (hsB1.trans R_xyz_subset_simplex3))
      (integrableOn_F_sq_simplex3.mono_set (hsB2.trans R_xyz_subset_simplex3)), h1, h2]
  norm_num

private lemma val_PC : ∫ p in PC, (F_witness p) ^ 2 = 332520721423 / 101468602368 := by
  have h1 : ∫ p in PC1, (F_witness p) ^ 2 = 1801805723 / 754974720 := by
    refine (setIntegral_congr_fun hmC1 (g := fun p => (FC p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsC1 hp)) (hsC1 hp).2.1.le (hsC1 hp).2.2.1.le,
        F_sector_eq_FC (by linarith [hp.1.2, hp.2.1.2]) (by linarith [hp.2.2.1])
          (by linarith [hp.2.2.2]) (hsC1 hp).2.1.le])).trans ?_
    refine (integral_polytope_yxz (fun p => (FC p.1 p.2.1 p.2.2) ^ 2) (continuous_FC.pow 2)
      PC1 hmC1 (hsC1.trans R_xyz_subset_simplex3)
      (a := 0) (b := 1 / 8) (c := fun y => y) (d := fun y => y + 1 / 2)
      (e := fun y _ => -1 * y + 3 / 4) (g := fun _ x => -1 * x + 5 / 4)
      (by norm_num) (fun _ _ => by linarith) (fun _ _ x hx => by linarith [hx.2])
      (fun _ _ _ => by simp only [PC1, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩⟩)).trans int_IC1
  have h2 : ∫ p in PC2, (F_witness p) ^ 2 = 188256097591 / 253671505920 := by
    refine (setIntegral_congr_fun hmC2 (g := fun p => (FC p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsC2 hp)) (hsC2 hp).2.1.le (hsC2 hp).2.2.1.le,
        F_sector_eq_FC (by linarith [hp.2.1.2]) (by linarith [hp.2.2.1])
          (by linarith [hp.2.2.2]) (hsC2 hp).2.1.le])).trans ?_
    refine (integral_polytope_yxz (fun p => (FC p.1 p.2.1 p.2.2) ^ 2) (continuous_FC.pow 2)
      PC2 hmC2 (hsC2.trans R_xyz_subset_simplex3)
      (a := 1 / 8) (b := 1 / 4) (c := fun y => y) (d := fun y => -1 * y + 3 / 4)
      (e := fun y _ => -1 * y + 3 / 4) (g := fun _ x => -1 * x + 5 / 4)
      (by norm_num) (fun y hy => by linarith [hy.2]) (fun y hy x hx => by linarith [hy.1, hx.2])
      (fun _ _ _ => by simp only [PC2, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,by linarith⟩,⟨by linarith,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩)).trans
      int_IC2
  have h3 : ∫ p in PC3, (F_witness p) ^ 2 = 8364218453 / 56371445760 := by
    refine (setIntegral_congr_fun hmC3 (g := fun p => (FC p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsC3 hp)) (hsC3 hp).2.1.le (hsC3 hp).2.2.1.le,
        F_sector_eq_FC (by linarith [hp.2.1.2]) (by linarith [hp.2.2.1])
          (by linarith [hp.1.1, hp.2.2.2]) (hsC3 hp).2.1.le])).trans ?_
    refine (integral_polytope_yxz (fun p => (FC p.1 p.2.1 p.2.2) ^ 2) (continuous_FC.pow 2)
      PC3 hmC3 (hsC3.trans R_xyz_subset_simplex3)
      (a := 1 / 4) (b := 3 / 8) (c := fun y => y) (d := fun y => -1 * y + 3 / 4)
      (e := fun y _ => -1 * y + 3 / 4) (g := fun y x => -1 * x + -1 * y + 3 / 2)
      (by norm_num) (fun y hy => by linarith [hy.2]) (fun y hy x hx => by linarith [hy.1, hx.2])
      (fun _ _ _ => by simp only [PC3, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,by linarith⟩,⟨by linarith,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩)).trans int_IC3
  have hd12 : Disjoint PC1 PC2 := by
    rw [disjoint_left]; rintro p a b; linarith [a.1.2, b.1.1]
  have hd123 : Disjoint (PC1 ∪ PC2) PC3 := by
    rw [disjoint_left]; rintro p (a | a) b
    · linarith [a.1.2, b.1.1]
    · linarith [a.1.2, b.1.1]
  rw [show PC = (PC1 ∪ PC2) ∪ PC3 from rfl,
    setIntegral_union hd123 hmC3
      (integrableOn_F_sq_simplex3.mono_set ((union_subset hsC1 hsC2).trans R_xyz_subset_simplex3))
      (integrableOn_F_sq_simplex3.mono_set (hsC3.trans R_xyz_subset_simplex3)),
    setIntegral_union hd12 hmC2
      (integrableOn_F_sq_simplex3.mono_set (hsC1.trans R_xyz_subset_simplex3))
      (integrableOn_F_sq_simplex3.mono_set (hsC2.trans R_xyz_subset_simplex3)), h1, h2, h3]
  norm_num

private lemma val_PD : ∫ p in PD, (F_witness p) ^ 2 = 0 := by
  rw [setIntegral_congr_fun hmD (g := 0) (fun ⟨x,y,z⟩ hp => by
    simp [F_witness_eq_xyz (R_xyz_subset_simplex3 hp.1) hp.1.2.1.le hp.1.2.2.1.le,
      F_sector_eq_FD hp.2.1.le hp.2.2 (hp.1.2.1.trans hp.1.2.2.1).le hp.1.2.2.1.le])]
  simp

private lemma val_PE : ∫ p in PE, (F_witness p) ^ 2 = 367 / 15360 := by
  refine (setIntegral_congr_fun hmE (g := fun p => (FE p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
    rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsE hp)) (hsE hp).2.1.le (hsE hp).2.2.1.le,
      F_sector_eq_FE (by linarith [hp.2.2.2]) (by linarith [hp.2.1.1])])).trans ?_
  refine (integral_polytope_zxy (fun p => (FE p.1 p.2.1 p.2.2) ^ 2) (continuous_FE.pow 2)
    PE hmE (hsE.trans R_xyz_subset_simplex3)
    (a := 5 / 8) (b := 3 / 4) (c := fun z => -1 * z + 5 / 4) (d := fun z => z)
    (e := fun _ _ => 0) (g := fun z _ => -1 * z + 3 / 4)
    (by norm_num) (fun z hz => by linarith [hz.1]) (fun z hz _ _ => by linarith [hz.2])
    (fun _ _ _ => by simp only [PE, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
      ⟨⟨a,b⟩,⟨by linarith,d⟩,⟨e,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
      ⟨⟨a,b⟩,⟨by linarith,d⟩,⟨e,by linarith⟩⟩⟩)).trans int_IE

private lemma val_PS : ∫ p in PS, (F_witness p) ^ 2 = 1 / 1536 := by
  have h1 : ∫ p in PS1, (F_witness p) ^ 2 = 3 / 10240 := by
    refine (setIntegral_congr_fun hmS1 (g := fun p => (FS p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsS1 hp)) (hsS1 hp).2.1.le (hsS1 hp).2.2.1.le,
        F_sector_eq_FS (by linarith [hp.2.2.2]) (by linarith [hp.2.1.1])
          (by linarith [hp.1.2, hp.2.1.2]) (by linarith [hp.2.2.1]) hp.2.1.2])).trans ?_
    refine (integral_polytope_yzx (fun p => (FS p.1 p.2.1 p.2.2) ^ 2) (continuous_FS.pow 2)
      PS1 hmS1 (hsS1.trans R_xyz_subset_simplex3)
      (a := 0) (b := 1 / 8) (c := fun y => -1 * y + 3 / 4) (d := fun _ => 3 / 4)
      (e := fun _ z => -1 * z + 5 / 4) (g := fun y _ => -1 * y + 3 / 4)
      (by norm_num) (fun y hy => by linarith [hy.1]) (fun y hy z hz => by linarith [hy.2, hz.1])
      (fun _ _ _ => by simp only [PS1, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,d⟩,⟨by linarith,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,d⟩,⟨by linarith,by linarith⟩⟩⟩)).trans int_IS1
  have h2 : ∫ p in PS2, (F_witness p) ^ 2 = 11 / 30720 := by
    refine (setIntegral_congr_fun hmS2 (g := fun p => (FS p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsS2 hp)) (hsS2 hp).2.1.le (hsS2 hp).2.2.1.le,
        F_sector_eq_FS (by linarith [hp.2.2.2]) (by linarith [hp.1.1, hp.2.1.1])
          (by linarith [hp.1.2, hp.2.1.2]) (by linarith [hp.2.2.1]) hp.2.1.2])).trans ?_
    refine (integral_polytope_yzx (fun p => (FS p.1 p.2.1 p.2.2) ^ 2) (continuous_FS.pow 2)
      PS2 hmS2 (hsS2.trans R_xyz_subset_simplex3)
      (a := 1 / 8) (b := 1 / 4) (c := fun y => y + 1 / 2) (d := fun _ => 3 / 4)
      (e := fun _ z => -1 * z + 5 / 4) (g := fun y _ => -1 * y + 3 / 4)
      (by norm_num) (fun y hy => by linarith [hy.2]) (fun _ _ z hz => by linarith [hz.1])
      (fun _ _ _ => by simp only [PS2, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩⟩)).trans int_IS2
  have hd : Disjoint PS1 PS2 := by
    rw [disjoint_left]; rintro p h1 h2; linarith [h1.1.2, h2.1.1]
  rw [show PS = PS1 ∪ PS2 from rfl,
    setIntegral_union hd hmS2
      (integrableOn_F_sq_simplex3.mono_set (hsS1.trans R_xyz_subset_simplex3))
      (integrableOn_F_sq_simplex3.mono_set (hsS2.trans R_xyz_subset_simplex3)), h1, h2]
  norm_num

private lemma val_PT : ∫ p in PT, (F_witness p) ^ 2 = 14687 / 1290240 := by
  have h1 : ∫ p in PT1, (F_witness p) ^ 2 = 2149 / 245760 := by
    refine (setIntegral_congr_fun hmT1 (g := fun p => (FT p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsT1 hp)) (hsT1 hp).2.1.le (hsT1 hp).2.2.1.le,
        F_sector_eq_FT (by linarith [hp.1.1, hp.2.2.2]) (by linarith [hp.1.1, hp.2.2.1])
          (by linarith [hp.1.2, hp.2.1.1, hp.2.2.2]) (by linarith [hp.2.1.1]) hp.1.1.le
          (by linarith [hp.1.2, hp.2.1.1])])).trans ?_
    refine (integral_polytope_zxy (fun p => (FT p.1 p.2.1 p.2.2) ^ 2) (continuous_FT.pow 2)
      PT1 hmT1 (hsT1.trans R_xyz_subset_simplex3)
      (a := 3 / 4) (b := 1) (c := fun z => -1 * z + 5 / 4) (d := fun z => -1 * z + 3 / 2)
      (e := fun _ _ => 0) (g := fun z x => -1 * x + -1 * z + 3 / 2)
      (by norm_num) (fun _ _ => by linarith) (fun _ _ x hx => by linarith [hx.2])
      (fun _ _ _ => by simp only [PT1, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,by linarith⟩,⟨e,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,by linarith⟩,⟨e,by linarith⟩⟩⟩)).trans int_IT1
  have h2 : ∫ p in PT2, (F_witness p) ^ 2 = 13619 / 5160960 := by
    refine (setIntegral_congr_fun hmT2 (g := fun p => (FT p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsT2 hp)) (hsT2 hp).2.1.le (hsT2 hp).2.2.1.le,
        F_sector_eq_FT (by linarith [hp.1.1, hp.2.2.2]) (by linarith [hp.1.1, hp.2.2.1])
          (by linarith [hp.2.1.1, hp.2.2.2]) (by linarith [hp.1.1, hp.2.1.1])
          (by linarith [hp.1.1]) hp.2.1.1.le])).trans ?_
    refine (integral_polytope_zxy (fun p => (FT p.1 p.2.1 p.2.2) ^ 2) (continuous_FT.pow 2)
      PT2 hmT2 (hsT2.trans R_xyz_subset_simplex3)
      (a := 1) (b := 5 / 4) (c := fun _ => 1 / 4) (d := fun z => -1 * z + 3 / 2)
      (e := fun _ _ => 0) (g := fun z x => -1 * x + -1 * z + 3 / 2)
      (by norm_num) (fun z hz => by linarith [hz.2]) (fun _ _ x hx => by linarith [hx.2])
      (fun _ _ _ => by simp only [PT2, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,by linarith⟩,⟨e,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨c,by linarith⟩,⟨e,by linarith⟩⟩⟩)).trans int_IT2
  have hd : Disjoint PT1 PT2 := by
    rw [disjoint_left]; rintro p h1 h2; linarith [h1.1.2, h2.1.1]
  rw [show PT = PT1 ∪ PT2 from rfl,
    setIntegral_union hd hmT2
      (integrableOn_F_sq_simplex3.mono_set (hsT1.trans R_xyz_subset_simplex3))
      (integrableOn_F_sq_simplex3.mono_set (hsT2.trans R_xyz_subset_simplex3)), h1, h2]
  norm_num

private lemma val_PU : ∫ p in PU, (F_witness p) ^ 2 = 8574409 / 247726080 := by
  refine (setIntegral_congr_fun hmU (g := fun p => (FU p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
    rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsU hp)) (hsU hp).2.1.le (hsU hp).2.2.1.le,
      F_sector_eq_FU (by linarith [hp.1.2, hp.2.1.2]) (by linarith [hp.1.2, hp.2.1.1, hp.2.2.1])
        (by linarith [hp.2.2.2]) (by linarith [hp.2.2.1]) hp.1.2])).trans ?_
  refine (integral_polytope_xyz (fun p => (FU p.1 p.2.1 p.2.2) ^ 2) (continuous_FU.pow 2)
    PU hmU (hsU.trans R_xyz_subset_simplex3)
    (a := 0) (b := 1 / 4) (c := fun _ => 0) (d := fun x => x)
    (e := fun x _ => -1 * x + 5 / 4) (g := fun _ y => -1 * y + 5 / 4)
    (by norm_num) (fun x hx => hx.1.le) (fun _ _ y hy => by linarith [hy.2])
    (fun _ _ _ => by simp only [PU, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
      ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
      ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩⟩)).trans int_IU

private lemma val_PG : ∫ p in PG, (F_witness p) ^ 2 = 4419599 / 148635648 := by
  refine (setIntegral_congr_fun hmG (g := fun p => (FG p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
    rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsG hp)) (hsG hp).2.1.le (hsG hp).2.2.1.le,
      F_sector_eq_FG (by linarith [hp.1.2, hp.2.1.2]) (by linarith [hp.2.2.1])
        (hsG hp).2.1.le])).trans ?_
  refine (integral_polytope_xyz (fun p => (FG p.1 p.2.1 p.2.2) ^ 2) (continuous_FG.pow 2)
    PG hmG (hsG.trans R_xyz_subset_simplex3)
    (a := 0) (b := 1 / 4) (c := fun _ => 0) (d := fun x => x)
    (e := fun _ y => -1 * y + 5 / 4) (g := fun x y => -1 * x + -1 * y + 3 / 2)
    (by norm_num) (fun x hx => hx.1.le) (fun x hx _ _ => by linarith [hx.2])
    (fun _ _ _ => by simp only [PG, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
      ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
      ⟨⟨a,b⟩,⟨c,d⟩,⟨by linarith,by linarith⟩⟩⟩)).trans int_IG

private lemma val_PH : ∫ p in PH, (F_witness p) ^ 2 = 101 / 5120 := by
  have h1 : ∫ p in PH1, (F_witness p) ^ 2 = 101 / 10240 := by
    refine (setIntegral_congr_fun hmH1 (g := fun p => (FH p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsH1 hp)) (hsH1 hp).2.1.le (hsH1 hp).2.2.1.le,
        F_sector_eq_FH (by linarith [hp.2.1.1]) (by linarith [hp.1.1, hp.2.2.1])
          (hsH1 hp).2.2.1.le])).trans ?_
    refine (integral_polytope_xyz (fun p => (FH p.1 p.2.1 p.2.2) ^ 2) (continuous_FH.pow 2)
      PH1 hmH1 (hsH1.trans R_xyz_subset_simplex3)
      (a := 5 / 8) (b := 3 / 4) (c := fun x => -1 * x + 3 / 4) (d := fun x => -2 * x + 3 / 2)
      (e := fun x _ => x) (g := fun x y => -1 * x + -1 * y + 3 / 2)
      (by norm_num) (fun x hx => by linarith [hx.2]) (fun _ _ y hy => by linarith [hy.2])
      (fun _ _ _ => by simp only [PH1, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,by linarith⟩,⟨e,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,by linarith⟩,⟨e,by linarith⟩⟩⟩)).trans int_IH1
  have h2 : ∫ p in PH2, (F_witness p) ^ 2 = 101 / 10240 := by
    refine (setIntegral_congr_fun hmH2 (g := fun p => (FH p.1 p.2.1 p.2.2) ^ 2) (fun ⟨x,y,z⟩ hp => by
      rw [F_witness_eq_xyz (R_xyz_subset_simplex3 (hsH2 hp)) (hsH2 hp).2.1.le (hsH2 hp).2.2.1.le,
        F_sector_eq_FH (by linarith [hp.2.1.1]) (by linarith [hp.2.2.1])
          (hsH2 hp).2.2.1.le])).trans ?_
    refine (integral_polytope_xyz (fun p => (FH p.1 p.2.1 p.2.2) ^ 2) (continuous_FH.pow 2)
      PH2 hmH2 (hsH2.trans R_xyz_subset_simplex3)
      (a := 1 / 2) (b := 5 / 8) (c := fun x => -1 * x + 3 / 4) (d := fun _ => 1 / 4)
      (e := fun x _ => -1 * x + 5 / 4) (g := fun x y => -1 * x + -1 * y + 3 / 2)
      (by norm_num) (fun x hx => by linarith [hx.1]) (fun _ _ y hy => by linarith [hy.2])
      (fun _ _ _ => by simp only [PH2, mem_ofPred_eq, mem_Ioo]; exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,d⟩,⟨by linarith,by linarith⟩⟩, fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ =>
        ⟨⟨a,b⟩,⟨by linarith,d⟩,⟨by linarith,by linarith⟩⟩⟩)).trans int_IH2
  have hd : Disjoint PH1 PH2 := by
    rw [disjoint_left]; rintro p h1 h2; linarith [h1.1.1, h2.1.2]
  rw [show PH = PH1 ∪ PH2 from rfl,
    setIntegral_union hd hmH2
      (integrableOn_F_sq_simplex3.mono_set (hsH1.trans R_xyz_subset_simplex3))
      (integrableOn_F_sq_simplex3.mono_set (hsH2.trans R_xyz_subset_simplex3)), h1, h2]
  norm_num

/-! ### Partition of `R_xyz` and assembly of `funcI_F_witness` -/

private lemma partition10_ae :
    (PA ∪ PB ∪ PC ∪ PD ∪ PE ∪ PS ∪ PT ∪ PU ∪ PG ∪ PH : Set (ℝ × ℝ × ℝ)) =ᵐ[volume] R_xyz := by
  refine Filter.EventuallyEqSet.symm (ae_eq_set.mpr ⟨?_, ?_⟩)
  · have hnull : (volume : Measure (ℝ × ℝ × ℝ))
        ({p | p.1 = 1 / 4} ∪ {p | p.1 = 5 / 8} ∪
         {p | p.2.1 = 1 / 8} ∪ {p | p.2.1 = 1 / 4} ∪
         {p | p.2.2 = 5 / 8} ∪ {p | p.2.2 = 3 / 4} ∪ {p | p.2.2 = 1} ∪
         {p | p.1 + p.2.1 = 3 / 4} ∪ {p | p.2.1 + p.2.2 = 3 / 4} ∪
         {p | p.2.1 + p.2.2 = 5 / 4} ∪ {p | p.1 + p.2.2 = 3 / 4} ∪
         {p | p.1 + p.2.2 = 5 / 4}) = 0 := by
      repeat' apply measure_union_null
      all_goals first
        | exact volume_x_eq _ | exact volume_y_eq _ | exact volume_z_eq _
        | exact volume_xy_eq _ | exact volume_yz_eq _ | exact volume_xz_eq _
    refine measure_mono_null ?_ hnull
    rintro ⟨x, y, z⟩ ⟨⟨hy0, hyx, hxz, hsum⟩, hnot⟩
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or] at hn
    rcases hn with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx14, hx58⟩, hy18⟩, hy14⟩, hz58⟩, hz34⟩, hz1⟩,
      hxy34⟩, hyz34⟩, hyz54⟩, hxz34⟩, hxz54⟩
    apply hnot
    simp only [PA, PB, PB1, PB2, PC, PC1, PC2, PC3, PD, PE, PS, PS1, PS2, PT, PT1, PT2,
      PU, PG, PH, PH1, PH2, mem_union, mem_ofPred_eq, mem_Ioo]
    rcases lt_or_gt_of_ne hxz34 with h1 | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨⟨by linarith, by linarith⟩, ⟨hy0, hyx⟩, ⟨hxz, by linarith⟩⟩))))))))
    · rcases lt_or_gt_of_ne hxz54 with h2 | h2
      · rcases lt_or_gt_of_ne hyz34 with h3 | h3
        · rcases lt_or_gt_of_ne hz58 with h4 | h4
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Or.inl ⟨⟨by linarith, h4⟩, ⟨by linarith, hxz⟩, ⟨hy0, by linarith⟩⟩)))))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Or.inr ⟨⟨h4, by linarith⟩, ⟨by linarith, by linarith⟩,
                ⟨hy0, by linarith⟩⟩)))))))))
        · rcases lt_or_gt_of_ne hxy34 with h4 | h4
          · rcases lt_or_gt_of_ne hy18 with h5 | h5
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                (Or.inl (Or.inl ⟨⟨hy0, h5⟩, ⟨hyx, by linarith⟩,
                  ⟨by linarith, by linarith⟩⟩)))))))))
            · rcases lt_or_gt_of_ne hy14 with h6 | h6
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                  (Or.inl (Or.inr ⟨⟨h5, h6⟩, ⟨hyx, by linarith⟩,
                    ⟨by linarith, by linarith⟩⟩)))))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                  (Or.inr ⟨⟨h6, by linarith⟩, ⟨hyx, by linarith⟩,
                    ⟨by linarith, by linarith⟩⟩))))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨⟨hy0, hyx, hxz, hsum⟩, h4, h2⟩))))))
      · rcases lt_or_gt_of_ne hyz34 with h3 | h3
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hxz⟩, ⟨hy0, by linarith⟩⟩)))))
        · rcases lt_or_gt_of_ne hyz54 with h4 | h4
          · rcases lt_or_gt_of_ne hxy34 with h5 | h5
            · rcases lt_or_gt_of_ne hz34 with h6 | h6
              · rcases lt_or_gt_of_ne hy18 with h7 | h7
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
                    ⟨⟨hy0, h7⟩, ⟨by linarith, h6⟩, ⟨by linarith, by linarith⟩⟩)))))
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
                    ⟨⟨h7, by linarith⟩, ⟨by linarith, h6⟩, ⟨by linarith, by linarith⟩⟩)))))
              · rcases lt_or_gt_of_ne hx14 with h7 | h7
                · exact Or.inl (Or.inl (Or.inr
                    ⟨⟨by linarith, h7⟩, ⟨hy0, hyx⟩, ⟨by linarith, by linarith⟩⟩))
                · rcases lt_or_gt_of_ne hz1 with h8 | h8
                  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
                      ⟨⟨h6, h8⟩, ⟨by linarith, by linarith⟩, ⟨hy0, by linarith⟩⟩))))
                  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
                      ⟨⟨h8, by linarith⟩, ⟨h7, by linarith⟩, ⟨hy0, by linarith⟩⟩))))
            · rcases lt_or_gt_of_ne hx58 with h6 | h6
              · exact Or.inr (Or.inr
                  ⟨⟨by linarith, h6⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
              · exact Or.inr (Or.inl
                  ⟨⟨h6, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨hxz, by linarith⟩⟩)
          · exact Or.inl (Or.inr
              ⟨⟨by linarith, by linarith⟩, ⟨hy0, hyx⟩, ⟨by linarith, by linarith⟩⟩)
  · have h10sub : PA ∪ PB ∪ PC ∪ PD ∪ PE ∪ PS ∪ PT ∪ PU ∪ PG ∪ PH ⊆ R_xyz :=
      union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
        (union_subset (union_subset (union_subset hsA hsB) hsC) hsD) hsE) hsS) hsT) hsU) hsG) hsH
    rw [sdiff_eq_empty.mpr h10sub, measure_empty]

private lemma integral_R_xyz_eq_sum :
    ∫ p in R_xyz, (F_witness p) ^ 2 =
      (510146607951 / 37580963840 : ℝ) +
      (651228330271 / 190253629440 : ℝ) +
      (332520721423 / 101468602368 : ℝ) +
      (367 / 15360 : ℝ) +
      (1 / 1536 : ℝ) +
      (14687 / 1290240 : ℝ) +
      (8574409 / 247726080 : ℝ) +
      (4419599 / 148635648 : ℝ) +
      (101 / 5120 : ℝ) := by
  have hI : ∀ S, S ⊆ R_xyz → IntegrableOn (fun p => (F_witness p) ^ 2) S volume :=
    fun _ hs => integrableOn_F_sq_simplex3.mono_set (hs.trans R_xyz_subset_simplex3)
  have hcA : ∀ p ∈ PA, p.1 + p.2.2 < 3 / 4 := fun _ h => by linarith [h.2.2.2]
  have hcB : ∀ p ∈ PB, p.2.1 + p.2.2 < 3 / 4 ∧ 3 / 4 < p.1 + p.2.2 ∧ p.1 + p.2.2 < 5 / 4 := by
    rintro p (h | h)
    · exact ⟨by linarith [h.2.2.2], by linarith [h.2.1.1], by linarith [h.1.2, h.2.1.2]⟩
    · exact ⟨by linarith [h.2.2.2], by linarith [h.2.1.1], by linarith [h.2.1.2]⟩
  have hcC : ∀ p ∈ PC, p.1 + p.2.1 < 3 / 4 ∧ 3 / 4 < p.2.1 + p.2.2 ∧ p.1 + p.2.2 < 5 / 4 := by
    rintro p ((h | h) | h)
    · exact ⟨by linarith [h.1.2, h.2.1.2], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    · exact ⟨by linarith [h.2.1.2], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    · exact ⟨by linarith [h.2.1.2], by linarith [h.2.2.1], by linarith [h.1.1, h.2.2.2]⟩
  have hcD : ∀ p ∈ PD, 3 / 4 < p.1 + p.2.1 ∧ p.1 + p.2.2 < 5 / 4 := fun _ h => ⟨h.2.1, h.2.2⟩
  have hcE : ∀ p ∈ PE, p.2.1 + p.2.2 < 3 / 4 ∧ 5 / 4 < p.1 + p.2.2 :=
    fun _ h => ⟨by linarith [h.2.2.2], by linarith [h.2.1.1]⟩
  have hcS : ∀ p ∈ PS, p.1 + p.2.1 < 3 / 4 ∧ 3 / 4 < p.2.1 + p.2.2 ∧
      p.2.1 + p.2.2 < 5 / 4 ∧ 5 / 4 < p.1 + p.2.2 ∧ p.2.2 < 3 / 4 := by
    rintro p (h | h)
    · exact ⟨by linarith [h.2.2.2], by linarith [h.2.1.1], by linarith [h.1.2, h.2.1.2],
        by linarith [h.2.2.1], h.2.1.2⟩
    · exact ⟨by linarith [h.2.2.2], by linarith [h.1.1, h.2.1.1], by linarith [h.1.2, h.2.1.2],
        by linarith [h.2.2.1], h.2.1.2⟩
  have hcT : ∀ p ∈ PT, p.1 + p.2.1 < 3 / 4 ∧ 3 / 4 < p.2.1 + p.2.2 ∧
      p.2.1 + p.2.2 < 5 / 4 ∧ 5 / 4 < p.1 + p.2.2 ∧ 3 / 4 < p.2.2 ∧ 1 / 4 < p.1 := by
    rintro p (h | h)
    · exact ⟨by linarith [h.1.1, h.2.2.2], by linarith [h.1.1, h.2.2.1],
        by linarith [h.1.2, h.2.1.1, h.2.2.2], by linarith [h.2.1.1], h.1.1,
        by linarith [h.1.2, h.2.1.1]⟩
    · exact ⟨by linarith [h.1.1, h.2.2.2], by linarith [h.1.1, h.2.2.1],
        by linarith [h.2.1.1, h.2.2.2], by linarith [h.1.1, h.2.1.1],
        by linarith [h.1.1], h.2.1.1⟩
  have hcU : ∀ p ∈ PU, p.1 + p.2.1 < 3 / 4 ∧ 3 / 4 < p.2.1 + p.2.2 ∧
      p.2.1 + p.2.2 < 5 / 4 ∧ 5 / 4 < p.1 + p.2.2 ∧ p.1 < 1 / 4 :=
    fun _ h => ⟨by linarith [h.1.2, h.2.1.2], by linarith [h.1.2, h.2.1.1, h.2.2.1],
      by linarith [h.2.2.2], by linarith [h.2.2.1], h.1.2⟩
  have hcG : ∀ p ∈ PG, p.1 + p.2.1 < 3 / 4 ∧ 5 / 4 < p.2.1 + p.2.2 :=
    fun _ h => ⟨by linarith [h.1.2, h.2.1.2], by linarith [h.2.2.1]⟩
  have hcH : ∀ p ∈ PH, 3 / 4 < p.1 + p.2.1 ∧ 5 / 4 < p.1 + p.2.2 := by
    rintro p (h | h)
    · exact ⟨by linarith [h.2.1.1], by linarith [h.1.1, h.2.2.1]⟩
    · exact ⟨by linarith [h.2.1.1], by linarith [h.2.2.1]⟩
  have hU2 : PA ∪ PB ⊆ R_xyz := union_subset hsA hsB
  have hU3 : PA ∪ PB ∪ PC ⊆ R_xyz := union_subset hU2 hsC
  have hU4 : PA ∪ PB ∪ PC ∪ PD ⊆ R_xyz := union_subset hU3 hsD
  have hU5 : PA ∪ PB ∪ PC ∪ PD ∪ PE ⊆ R_xyz := union_subset hU4 hsE
  have hU6 : PA ∪ PB ∪ PC ∪ PD ∪ PE ∪ PS ⊆ R_xyz := union_subset hU5 hsS
  have hU7 : PA ∪ PB ∪ PC ∪ PD ∪ PE ∪ PS ∪ PT ⊆ R_xyz := union_subset hU6 hsT
  have hU8 : PA ∪ PB ∪ PC ∪ PD ∪ PE ∪ PS ∪ PT ∪ PU ⊆ R_xyz := union_subset hU7 hsU
  have hU9 : PA ∪ PB ∪ PC ∪ PD ∪ PE ∪ PS ∪ PT ∪ PU ∪ PG ⊆ R_xyz := union_subset hU8 hsG
  rw [← setIntegral_congr_set partition10_ae]
  rw [setIntegral_union (by
      rw [disjoint_left]; rintro p h hp
      have ⟨h1, h2⟩ := hcH p hp; have hr := hsH hp
      rcases h with ((((((((q | q) | q) | q) | q) | q) | q) | q) | q)
      · linarith [hcA p q]
      · linarith [(hcB p q).2.2]
      · linarith [(hcC p q).1]
      · linarith [(hcD p q).2]
      · linarith [(hcE p q).1, hr.2.2.1]
      · linarith [(hcS p q).1]
      · linarith [(hcT p q).1]
      · linarith [(hcU p q).1]
      · linarith [(hcG p q).1])
    hmH (hI _ hU9) (hI _ hsH)]
  rw [setIntegral_union (by
      rw [disjoint_left]; rintro p h hp
      have ⟨h1, h2⟩ := hcG p hp; have hr := hsG hp
      rcases h with (((((((q | q) | q) | q) | q) | q) | q) | q)
      · linarith [hcA p q, hr.2.1]
      · linarith [(hcB p q).1]
      · linarith [(hcC p q).2.2, hr.2.1]
      · linarith [(hcD p q).1]
      · linarith [(hcE p q).1]
      · linarith [(hcS p q).2.2.1]
      · linarith [(hcT p q).2.2.1]
      · linarith [(hcU p q).2.2.1])
    hmG (hI _ hU8) (hI _ hsG)]
  rw [setIntegral_union (by
      rw [disjoint_left]; rintro p h hp
      have ⟨hu1, hu2, hu3, hu4, hu5⟩ := hcU p hp
      rcases h with ((((((q | q) | q) | q) | q) | q) | q)
      · linarith [hcA p q]
      · linarith [(hcB p q).1]
      · linarith [(hcC p q).2.2]
      · linarith [(hcD p q).1]
      · linarith [(hcE p q).1]
      · linarith [(hcS p q).2.2.2.2]
      · linarith [(hcT p q).2.2.2.2.2])
    hmU (hI _ hU7) (hI _ hsU)]
  rw [setIntegral_union (by
      rw [disjoint_left]; rintro p h hp
      have ⟨_, ht2, _, ht4, ht5, _⟩ := hcT p hp
      rcases h with (((((q | q) | q) | q) | q) | q)
      · linarith [hcA p q]
      · linarith [(hcB p q).2.2]
      · linarith [(hcC p q).2.2]
      · linarith [(hcD p q).2]
      · linarith [(hcE p q).1]
      · linarith [(hcS p q).2.2.2.2])
    hmT (hI _ hU6) (hI _ hsT)]
  rw [setIntegral_union (by
      rw [disjoint_left]; rintro p h hp
      have ⟨_, hs2, _, hs4, _⟩ := hcS p hp
      rcases h with ((((q | q) | q) | q) | q)
      · linarith [hcA p q]
      · linarith [(hcB p q).1]
      · linarith [(hcC p q).2.2]
      · linarith [(hcD p q).2]
      · linarith [(hcE p q).1])
    hmS (hI _ hU5) (hI _ hsS)]
  rw [setIntegral_union (by
      rw [disjoint_left]; rintro p h hp
      have ⟨he1, he2⟩ := hcE p hp
      rcases h with (((q | q) | q) | q)
      · linarith [hcA p q]
      · linarith [(hcB p q).2.2]
      · linarith [(hcC p q).2.2]
      · linarith [(hcD p q).2])
    hmE (hI _ hU4) (hI _ hsE)]
  rw [setIntegral_union (by
      rw [disjoint_left]; rintro p h hp
      have ⟨hd1, hd2⟩ := hcD p hp
      rcases h with ((q | q) | q)
      · linarith [hcA p q, hp.1.2.1, hp.1.2.2.1]
      · linarith [(hcB p q).1, hp.1.2.2.1]
      · linarith [(hcC p q).1])
    hmD (hI _ hU3) (hI _ hsD)]
  rw [setIntegral_union (by
      rw [disjoint_left]; rintro p h hp
      have ⟨_, h2, _⟩ := hcC p hp
      rcases h with (q | q)
      · linarith [hcA p q, (hsC hp).2.1]
      · linarith [(hcB p q).1])
    hmC (hI _ hU2) (hI _ hsC)]
  rw [setIntegral_union (by
      rw [disjoint_left]; rintro p h hp
      linarith [hcA p h, (hcB p hp).2.1])
    hmB (hI _ hsA) (hI _ hsB)]
  rw [val_PA, val_PB, val_PC, val_PD, val_PE, val_PS, val_PT, val_PU, val_PG, val_PH]
  norm_num

end PolytopeDefs

/-- Exact value of `funcI F_witness` (Polymath8b §7.4). -/
theorem funcI_F_witness : funcI F_witness = 62082439864241 / 507343011840 := by
  rw [funcI_eq_six_R_xyz, integral_R_xyz_eq_sum]
  norm_num

end GEHPrimeGaps.Variational
