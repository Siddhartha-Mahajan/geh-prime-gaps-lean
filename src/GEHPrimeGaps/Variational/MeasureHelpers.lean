/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Variational.Polytopes
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measure-theoretic helpers for `funcI` and `funcJ`

Provides measure-preserving coordinate permutations on `ℝ × ℝ × ℝ`, null-measure lemmas for
affine planes, finite-volume and integrability helpers on `simplex3`, generic 2D/3D Fubini
conversion lemmas from set integrals to iterated `intervalIntegral`s, and the `S₃`-symmetry
reduction `funcI_eq_six_R_xyz`.
-/

@[expose] public section

open MeasureTheory Set

namespace GEHPrimeGaps.Variational

/-! ### Measure-preserving coordinate permutations on `ℝ × ℝ × ℝ` -/

def swap12Equiv : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
  (MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl ℝ))).trans
    MeasurableEquiv.prodAssoc

def swap23Equiv : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
  (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm

@[simp] lemma swap12Equiv_apply (p : ℝ × ℝ × ℝ) : swap12Equiv p = (p.2.1, p.1, p.2.2) := rfl
@[simp] lemma swap23Equiv_apply (p : ℝ × ℝ × ℝ) : swap23Equiv p = (p.1, p.2.2, p.2.1) := rfl

lemma measurePreserving_swap12 :
    MeasurePreserving swap12Equiv (volume : Measure (ℝ × ℝ × ℝ)) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
      volume volume := volume_preserving_prodAssoc.symm
  have h2 : MeasurePreserving
      ((MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).prodCongr (MeasurableEquiv.refl ℝ))
      volume volume := Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
      volume volume := volume_preserving_prodAssoc
  exact h3.comp (h2.comp h1)

lemma measurePreserving_swap23 :
    MeasurePreserving swap23Equiv (volume : Measure (ℝ × ℝ × ℝ)) volume :=
  (MeasurePreserving.id volume).prod Measure.measurePreserving_swap

lemma setIntegral_comp_mp {e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ)}
    (he : MeasurePreserving e volume volume) (f : ℝ × ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ × ℝ)) :
    ∫ p in e ⁻¹' S, f (e p) = ∫ p in S, f p :=
  he.setIntegral_preimage_emb e.measurableEmbedding f S

/-! ### Measure-zero affine planes in `ℝ × ℝ × ℝ` -/

lemma volume_eq_zero_of_z_eq (h : ℝ → ℝ → ℝ) (hh : Measurable (Function.uncurry h)) :
    (volume : Measure (ℝ × ℝ × ℝ)) {p | p.2.2 = h p.1 p.2.1} = 0 := by
  have hS : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 = h p.1 p.2.1} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd)
      (hh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  have hslice : ∀ x : ℝ, (volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.2 = h x q.1} = 0 := by
    intro x
    have hSx : MeasurableSet {q : ℝ × ℝ | q.2 = h x q.1} :=
      measurableSet_eq_fun measurable_snd (hh.comp (measurable_const.prodMk measurable_fst))
    rw [Measure.volume_eq_prod, Measure.prod_apply hSx]
    simp only [preimage_ofPred_eq, ofPred_eq_eq_singleton, Real.volume_singleton, lintegral_zero]
  simp only [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ × ℝ | p.2.2 = h p.1 p.2.1} =
    {q : ℝ × ℝ | q.2 = h x q.1} from fun _ => rfl, hslice, lintegral_zero]

lemma volume_x_eq (c : ℝ) : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.1 = c} = 0 := by
  have hS : {p : ℝ × ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext ⟨x, y, z⟩; simp
  rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma volume_y_eq (c : ℝ) : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.2.1 = c} = 0 := by
  have hS : {p : ℝ × ℝ × ℝ | p.2.1 = c} = swap12Equiv ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = c} := by
    ext ⟨x, y, z⟩; simp
  rw [hS, measurePreserving_swap12.measure_preimage_equiv]
  exact volume_x_eq c

lemma volume_z_eq (c : ℝ) : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.2.2 = c} = 0 :=
  volume_eq_zero_of_z_eq (fun _ _ => c) measurable_const

lemma volume_x_eq_y : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.1 = p.2.1} = 0 := by
  have hS : {p : ℝ × ℝ × ℝ | p.1 = p.2.1} = swap23Equiv ⁻¹' {p : ℝ × ℝ × ℝ | p.2.2 = p.1} := by
    ext ⟨x, y, z⟩; simp [eq_comm]
  rw [hS, measurePreserving_swap23.measure_preimage_equiv]
  exact volume_eq_zero_of_z_eq (fun x _ => x) measurable_fst

lemma volume_x_eq_z : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.1 = p.2.2} = 0 := by
  have hS : {p : ℝ × ℝ × ℝ | p.1 = p.2.2} = {p : ℝ × ℝ × ℝ | p.2.2 = p.1} := by
    ext ⟨x, y, z⟩; simp [eq_comm]
  rw [hS]
  exact volume_eq_zero_of_z_eq (fun x _ => x) measurable_fst

lemma volume_y_eq_z : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.2.1 = p.2.2} = 0 := by
  have hS : {p : ℝ × ℝ × ℝ | p.2.1 = p.2.2} = {p : ℝ × ℝ × ℝ | p.2.2 = p.2.1} := by
    ext ⟨x, y, z⟩; simp [eq_comm]
  rw [hS]
  exact volume_eq_zero_of_z_eq (fun _ y => y) measurable_snd

lemma volume_sum_eq (c : ℝ) :
    (volume : Measure (ℝ × ℝ × ℝ)) {p | p.1 + p.2.1 + p.2.2 = c} = 0 := by
  have hS : {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = c} =
      {p : ℝ × ℝ × ℝ | p.2.2 = c - p.1 - p.2.1} := by
    ext ⟨x, y, z⟩; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hS]
  exact volume_eq_zero_of_z_eq (fun x y => c - x - y)
    ((measurable_const.sub measurable_fst).sub measurable_snd)

lemma volume_xz_eq (c : ℝ) : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.1 + p.2.2 = c} = 0 := by
  have hS : {p : ℝ × ℝ × ℝ | p.1 + p.2.2 = c} = {p : ℝ × ℝ × ℝ | p.2.2 = c - p.1} := by
    ext ⟨x, y, z⟩; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hS]
  exact volume_eq_zero_of_z_eq (fun x _ => c - x) (measurable_const.sub measurable_fst)

lemma volume_yz_eq (c : ℝ) : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.2.1 + p.2.2 = c} = 0 := by
  have hS : {p : ℝ × ℝ × ℝ | p.2.1 + p.2.2 = c} = {p : ℝ × ℝ × ℝ | p.2.2 = c - p.2.1} := by
    ext ⟨x, y, z⟩; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hS]
  exact volume_eq_zero_of_z_eq (fun _ y => c - y) (measurable_const.sub measurable_snd)

lemma volume_xy_eq (c : ℝ) : (volume : Measure (ℝ × ℝ × ℝ)) {p | p.1 + p.2.1 = c} = 0 := by
  have hS : {p : ℝ × ℝ × ℝ | p.1 + p.2.1 = c} =
      swap23Equiv ⁻¹' {p : ℝ × ℝ × ℝ | p.1 + p.2.2 = c} := by
    ext ⟨x, y, z⟩; simp
  rw [hS, measurePreserving_swap23.measure_preimage_equiv]
  exact volume_xz_eq c

/-! ### Finite volume and integrability helpers -/

lemma volume_simplex3_lt_top : (volume : Measure (ℝ × ℝ × ℝ)) simplex3 < ⊤ := by
  have hsub : simplex3 ⊆ Icc (0 : ℝ) 2 ×ˢ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hsum⟩
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩, ⟨hz, by linarith⟩⟩
  refine (measure_mono hsub).trans_lt ?_
  simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

lemma integrableOn_F_sq_simplex3 :
    IntegrableOn (fun p => (F_witness p) ^ 2) simplex3 volume := by
  obtain ⟨C, hC⟩ := F_witness_bounded
  refine (integrableOn_const (C := C ^ 2) (hs := volume_simplex3_lt_top.ne)).mono'
    (F_witness_measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := hC p; rw [abs_le] at this; nlinarith

lemma integrable_indicator_of_cont_subset {f : ℝ × ℝ × ℝ → ℝ}
    (hfc : Continuous f) {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S) (hsub : S ⊆ simplex3) :
    Integrable (S.indicator f) volume := by
  have hK : IsCompact (Icc (0 : ℝ) 2 ×ˢ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
  have hfin : volume S < ⊤ := (measure_mono hsub).trans_lt volume_simplex3_lt_top
  rw [integrable_indicator_iff hS]
  refine (integrableOn_const (C := C) (hs := hfin.ne)).mono' hfc.aestronglyMeasurable ?_
  rw [ae_restrict_iff' hS]
  filter_upwards with p hp
  rcases hsub hp with ⟨hx, hy, hz, hsum⟩
  exact hC p ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩, ⟨hz, by linarith⟩⟩

/-! ### Generic 2D and 3D Fubini helpers for iterated `intervalIntegral` -/

lemma setIntegral_2d_eq_iterated {f : ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hfi : Integrable (S.indicator f) volume)
    {a b : ℝ} (hab : a ≤ b)
    {c d : ℝ → ℝ} (hcd : ∀ x ∈ Ioo a b, c x ≤ d x)
    (hiff : ∀ x y, (x, y) ∈ S ↔ x ∈ Ioo a b ∧ y ∈ Ioo (c x) (d x)) :
    ∫ p in S, f p = ∫ x in a..b, ∫ y in c x..d x, f (x, y) := by
  rw [← integral_indicator hS, Measure.volume_eq_prod, integral_prod _ hfi]
  have houter : ∀ x ∉ Ioo a b, ∫ y : ℝ, S.indicator f (x, y) = 0 := by
    intro x hx
    have : (fun y : ℝ => S.indicator f (x, y)) = 0 := by
      ext y; exact indicator_of_notMem (fun hm => hx ((hiff x y).mp hm).1) _
    simp [this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houter]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral_congr_Ioo hab fun x hx => ?_
  have hinner : ∀ y ∉ Ioo (c x) (d x), S.indicator f (x, y) = 0 := fun y hy =>
    indicator_of_notMem (fun hm => hy ((hiff x y).mp hm).2) _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hinner]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hcd x hx)]
  exact intervalIntegral_congr_Ioo (hcd x hx) fun y hy =>
    indicator_of_mem ((hiff x y).mpr ⟨hx, hy⟩) _

lemma setIntegral_3d_eq_iterated {f : ℝ × ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    (hfi : Integrable (S.indicator f) volume)
    {a b : ℝ} (hab : a ≤ b)
    {c d : ℝ → ℝ} (hcd : ∀ x ∈ Ioo a b, c x ≤ d x)
    {e g : ℝ → ℝ → ℝ} (heg : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo (c x) (d x), e x y ≤ g x y)
    (hiff : ∀ x y z, (x, y, z) ∈ S ↔
      x ∈ Ioo a b ∧ y ∈ Ioo (c x) (d x) ∧ z ∈ Ioo (e x y) (g x y)) :
    ∫ p in S, f p = ∫ x in a..b, ∫ y in c x..d x, ∫ z in e x y..g x y, f (x, y, z) := by
  rw [← integral_indicator hS, Measure.volume_eq_prod, integral_prod _ hfi]
  have houter : ∀ x ∉ Ioo a b, ∫ q : ℝ × ℝ, S.indicator f (x, q) = 0 := by
    intro x hx
    have : (fun q : ℝ × ℝ => S.indicator f (x, q)) = 0 := by
      ext ⟨y, z⟩; exact indicator_of_notMem (fun hm => hx ((hiff x y z).mp hm).1) _
    simp [this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houter]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  have hae : ∀ᵐ x : ℝ ∂volume, Integrable (fun q : ℝ × ℝ => S.indicator f (x, q)) volume :=
    hfi.prod_right_ae
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with x hix hx
  let Sx : Set (ℝ × ℝ) := {q | (x, q) ∈ S}
  have hSx : MeasurableSet Sx := hS.preimage (measurable_const.prodMk measurable_id)
  have heq_fn : (fun q : ℝ × ℝ => S.indicator f (x, q)) = Sx.indicator (fun q => f (x, q)) := by
    ext q; by_cases hq : (x, q) ∈ S <;> simp [Sx, hq]
  rw [heq_fn] at hix ⊢
  rw [integral_indicator hSx]
  exact setIntegral_2d_eq_iterated hSx hix (hcd x hx) (heg x hx)
    (fun y z => by simp [Sx, hiff x y z, hx])

lemma integral_polytope_xyz (f : ℝ × ℝ × ℝ → ℝ) (hfc : Continuous f)
    (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) (hsub : S ⊆ simplex3)
    {a b : ℝ} (hab : a ≤ b)
    {c d : ℝ → ℝ} (hcd : ∀ x ∈ Ioo a b, c x ≤ d x)
    {e g : ℝ → ℝ → ℝ} (heg : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo (c x) (d x), e x y ≤ g x y)
    (hiff : ∀ x y z, (x, y, z) ∈ S ↔
      x ∈ Ioo a b ∧ y ∈ Ioo (c x) (d x) ∧ z ∈ Ioo (e x y) (g x y)) :
    ∫ p in S, f p = ∫ x in a..b, ∫ y in c x..d x, ∫ z in e x y..g x y, f (x, y, z) :=
  setIntegral_3d_eq_iterated hS (integrable_indicator_of_cont_subset hfc hS hsub)
    hab hcd heg hiff

lemma integral_polytope_zxy (f : ℝ × ℝ × ℝ → ℝ) (hfc : Continuous f)
    (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) (hsub : S ⊆ simplex3)
    {a b : ℝ} (hab : a ≤ b)
    {c d : ℝ → ℝ} (hcd : ∀ z ∈ Ioo a b, c z ≤ d z)
    {e g : ℝ → ℝ → ℝ} (heg : ∀ z ∈ Ioo a b, ∀ x ∈ Ioo (c z) (d z), e z x ≤ g z x)
    (hiff : ∀ x y z, (x, y, z) ∈ S ↔
      z ∈ Ioo a b ∧ x ∈ Ioo (c z) (d z) ∧ y ∈ Ioo (e z x) (g z x)) :
    ∫ p in S, f p = ∫ z in a..b, ∫ x in c z..d z, ∫ y in e z x..g z x, f (x, y, z) := by
  let eqv := swap12Equiv.trans swap23Equiv
  have hmp : MeasurePreserving eqv volume volume :=
    measurePreserving_swap23.comp measurePreserving_swap12
  have h1 : ∫ p in S, f p = ∫ p in eqv ⁻¹' S, f (eqv p) := (setIntegral_comp_mp hmp f S).symm
  rw [h1]
  have hf' : Integrable ((eqv ⁻¹' S).indicator (fun p => f (eqv p))) volume := by
    have hcomp : Integrable (fun p => S.indicator f (eqv p)) volume :=
      (hmp.integrable_comp_emb eqv.measurableEmbedding).mpr
        (integrable_indicator_of_cont_subset hfc hS hsub)
    convert hcomp using 1
    ext p; by_cases hp : eqv p ∈ S <;> simp [hp]
  exact setIntegral_3d_eq_iterated (hS.preimage eqv.measurable) hf' hab hcd heg
    (fun z x y => by simpa [eqv] using hiff x y z)

lemma integral_polytope_yxz (f : ℝ × ℝ × ℝ → ℝ) (hfc : Continuous f)
    (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) (hsub : S ⊆ simplex3)
    {a b : ℝ} (hab : a ≤ b)
    {c d : ℝ → ℝ} (hcd : ∀ y ∈ Ioo a b, c y ≤ d y)
    {e g : ℝ → ℝ → ℝ} (heg : ∀ y ∈ Ioo a b, ∀ x ∈ Ioo (c y) (d y), e y x ≤ g y x)
    (hiff : ∀ x y z, (x, y, z) ∈ S ↔
      y ∈ Ioo a b ∧ x ∈ Ioo (c y) (d y) ∧ z ∈ Ioo (e y x) (g y x)) :
    ∫ p in S, f p = ∫ y in a..b, ∫ x in c y..d y, ∫ z in e y x..g y x, f (x, y, z) := by
  let eqv := swap12Equiv
  have hmp : MeasurePreserving eqv volume volume := measurePreserving_swap12
  have h1 : ∫ p in S, f p = ∫ p in eqv ⁻¹' S, f (eqv p) := (setIntegral_comp_mp hmp f S).symm
  rw [h1]
  have hf' : Integrable ((eqv ⁻¹' S).indicator (fun p => f (eqv p))) volume := by
    have hcomp : Integrable (fun p => S.indicator f (eqv p)) volume :=
      (hmp.integrable_comp_emb eqv.measurableEmbedding).mpr
        (integrable_indicator_of_cont_subset hfc hS hsub)
    convert hcomp using 1
    ext p; by_cases hp : eqv p ∈ S <;> simp [hp]
  exact setIntegral_3d_eq_iterated (hS.preimage eqv.measurable) hf' hab hcd heg
    (fun y x z => by simpa [eqv] using hiff x y z)

lemma integral_polytope_yzx (f : ℝ × ℝ × ℝ → ℝ) (hfc : Continuous f)
    (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) (hsub : S ⊆ simplex3)
    {a b : ℝ} (hab : a ≤ b)
    {c d : ℝ → ℝ} (hcd : ∀ y ∈ Ioo a b, c y ≤ d y)
    {e g : ℝ → ℝ → ℝ} (heg : ∀ y ∈ Ioo a b, ∀ z ∈ Ioo (c y) (d y), e y z ≤ g y z)
    (hiff : ∀ x y z, (x, y, z) ∈ S ↔
      y ∈ Ioo a b ∧ z ∈ Ioo (c y) (d y) ∧ x ∈ Ioo (e y z) (g y z)) :
    ∫ p in S, f p = ∫ y in a..b, ∫ z in c y..d y, ∫ x in e y z..g y z, f (x, y, z) := by
  let eqv := swap23Equiv.trans swap12Equiv
  have hmp : MeasurePreserving eqv volume volume :=
    measurePreserving_swap12.comp measurePreserving_swap23
  have h1 : ∫ p in S, f p = ∫ p in eqv ⁻¹' S, f (eqv p) := (setIntegral_comp_mp hmp f S).symm
  rw [h1]
  have hf' : Integrable ((eqv ⁻¹' S).indicator (fun p => f (eqv p))) volume := by
    have hcomp : Integrable (fun p => S.indicator f (eqv p)) volume :=
      (hmp.integrable_comp_emb eqv.measurableEmbedding).mpr
        (integrable_indicator_of_cont_subset hfc hS hsub)
    convert hcomp using 1
    ext p; by_cases hp : eqv p ∈ S <;> simp [hp]
  exact setIntegral_3d_eq_iterated (hS.preimage eqv.measurable) hf' hab hcd heg
    (fun y z x => by simpa [eqv] using hiff x y z)

/-! ### Measurability helper for open 3D regions -/

lemma ms_Ioo3 {u v w : ℝ × ℝ × ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    MeasurableSet {p : ℝ × ℝ × ℝ | v p ∈ Ioo (u p) (w p)} :=
  ((isOpen_lt hu hv).inter (isOpen_lt hv hw)).measurableSet

lemma ms_tri {u1 v1 w1 u2 v2 w2 u3 v3 w3 : ℝ × ℝ × ℝ → ℝ}
    (h1 : Continuous u1) (h2 : Continuous v1) (h3 : Continuous w1)
    (h4 : Continuous u2) (h5 : Continuous v2) (h6 : Continuous w2)
    (h7 : Continuous u3) (h8 : Continuous v3) (h9 : Continuous w3) :
    MeasurableSet {p : ℝ × ℝ × ℝ |
      v1 p ∈ Ioo (u1 p) (w1 p) ∧ v2 p ∈ Ioo (u2 p) (w2 p) ∧ v3 p ∈ Ioo (u3 p) (w3 p)} :=
  (ms_Ioo3 h1 h2 h3).inter ((ms_Ioo3 h4 h5 h6).inter (ms_Ioo3 h7 h8 h9))

/-! ### Reduction of `funcI F_witness` to the open fundamental sector `R_xyz` -/

def R_xyz : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.1 ∧ p.2.1 < p.1 ∧ p.1 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 3 / 2}

lemma R_xyz_subset_simplex3 : R_xyz ⊆ simplex3 := by
  rintro ⟨x, y, z⟩ ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma measurableSet_R_xyz : MeasurableSet R_xyz := by
  unfold R_xyz
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have h3 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  exact ((isOpen_lt continuous_const h2).inter
    ((isOpen_lt h2 h1).inter
      ((isOpen_lt h1 h3).inter
        (isOpen_lt ((h1.add h2).add h3) continuous_const)))).measurableSet

private lemma F_sq_symm_swap12 (p : ℝ × ℝ × ℝ) :
    (F_witness (swap12Equiv p)) ^ 2 = (F_witness p) ^ 2 := by
  rw [swap12Equiv_apply, F_witness_symmetric.1]

private lemma F_sq_symm_swap23 (p : ℝ × ℝ × ℝ) :
    (F_witness (swap23Equiv p)) ^ 2 = (F_witness p) ^ 2 := by
  rw [swap23Equiv_apply, F_witness_symmetric.2]

private lemma setIntegral_perm_eq_R_xyz (e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ))
    (he : MeasurePreserving e volume volume)
    (hsym : ∀ p, (F_witness (e p)) ^ 2 = (F_witness p) ^ 2) :
    ∫ p in e ⁻¹' R_xyz, (F_witness p) ^ 2 = ∫ p in R_xyz, (F_witness p) ^ 2 := by
  calc ∫ p in e ⁻¹' R_xyz, (F_witness p) ^ 2
      = ∫ p in e ⁻¹' R_xyz, (F_witness (e p)) ^ 2 := by simp_rw [hsym]
    _ = ∫ p in R_xyz, (F_witness p) ^ 2 :=
          setIntegral_comp_mp he (fun p => (F_witness p) ^ 2) R_xyz

lemma funcI_eq_six_R_xyz :
    funcI F_witness = 6 * ∫ p in R_xyz, (F_witness p) ^ 2 := by
  let g : ℝ × ℝ × ℝ → ℝ := fun p => (F_witness p) ^ 2
  let e1 := MeasurableEquiv.refl (ℝ × ℝ × ℝ)
  let e2 := swap12Equiv
  let e3 := swap23Equiv
  let e4 := swap12Equiv.trans swap23Equiv
  let e5 := swap23Equiv.trans swap12Equiv
  let e6 := (swap12Equiv.trans swap23Equiv).trans swap12Equiv
  let S1 := e1 ⁻¹' R_xyz; let S2 := e2 ⁻¹' R_xyz; let S3 := e3 ⁻¹' R_xyz
  let S4 := e4 ⁻¹' R_xyz; let S5 := e5 ⁻¹' R_xyz; let S6 := e6 ⁻¹' R_xyz
  have hM2 : MeasurableSet S2 := e2.measurable measurableSet_R_xyz
  have hM3 : MeasurableSet S3 := e3.measurable measurableSet_R_xyz
  have hM4 : MeasurableSet S4 := e4.measurable measurableSet_R_xyz
  have hM5 : MeasurableSet S5 := e5.measurable measurableSet_R_xyz
  have hM6 : MeasurableSet S6 := e6.measurable measurableSet_R_xyz
  have hsub : S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ⊆ simplex3 := by
    rintro ⟨x, y, z⟩ h
    simp only [S1, S2, S3, S4, S5, S6, e1, e2, e3, e4, e5, e6, R_xyz,
      mem_union, mem_preimage, mem_ofPred_eq, MeasurableEquiv.trans_apply,
      MeasurableEquiv.refl_apply, swap12Equiv_apply, swap23Equiv_apply] at h
    rcases h with (((((⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) | ⟨a, b, c, d⟩) |
      ⟨a, b, c, d⟩) | ⟨a, b, c, d⟩) | ⟨a, b, c, d⟩) <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hae_eq : (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 : Set (ℝ × ℝ × ℝ)) =ᵐ[volume] simplex3 := by
    refine Filter.EventuallyEqSet.symm (ae_eq_set.mpr ⟨?_, ?_⟩)
    · have hnull : (volume : Measure (ℝ × ℝ × ℝ))
          ({p | p.1 = 0} ∪ {p | p.2.1 = 0} ∪ {p | p.2.2 = 0} ∪
           {p | p.1 = p.2.1} ∪ {p | p.1 = p.2.2} ∪ {p | p.2.1 = p.2.2} ∪
           {p | p.1 + p.2.1 + p.2.2 = 3 / 2}) = 0 := by
        repeat' apply measure_union_null
        all_goals first
          | exact volume_x_eq 0 | exact volume_y_eq 0 | exact volume_z_eq 0
          | exact volume_x_eq_y | exact volume_x_eq_z | exact volume_y_eq_z
          | exact volume_sum_eq (3 / 2)
      refine measure_mono_null ?_ hnull
      rintro ⟨x, y, z⟩ ⟨⟨hx, hy, hz, hsum⟩, hnot⟩
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hz0⟩, hxy⟩, hxz⟩, hyz⟩, hs⟩
      have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have hz' : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
      have hs' : x + y + z < 3 / 2 := lt_of_le_of_ne hsum hs
      apply hnot
      simp only [S1, S2, S3, S4, S5, S6, e1, e2, e3, e4, e5, e6, R_xyz,
        mem_union, mem_preimage, mem_ofPred_eq, MeasurableEquiv.trans_apply,
        MeasurableEquiv.refl_apply, swap12Equiv_apply, swap23Equiv_apply]
      rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
        rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
        rcases lt_or_gt_of_ne hyz with h3 | h3
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hx', h1, h3, by linarith⟩))))
      · exact Or.inl (Or.inr ⟨hx', h2, h3, by linarith⟩)
      · linarith
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz', h2, h1, by linarith⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hy', h1, h2, by linarith⟩))))
      · linarith
      · exact Or.inr ⟨hy', h3, h2, by linarith⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hz', h3, h1, by linarith⟩))
    · rw [sdiff_eq_empty.mpr hsub, measure_empty]
  have hI : ∀ S, S ⊆ simplex3 → IntegrableOn g S volume :=
    fun _ hs => integrableOn_F_sq_simplex3.mono_set hs
  have hS1_sub : S1 ⊆ simplex3 := fun _ hp => hsub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp)))))
  have hS2_sub : S2 ⊆ simplex3 := fun _ hp => hsub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hp)))))
  have hS3_sub : S3 ⊆ simplex3 := fun _ hp => hsub (Or.inl (Or.inl (Or.inl (Or.inr hp))))
  have hS4_sub : S4 ⊆ simplex3 := fun _ hp => hsub (Or.inl (Or.inl (Or.inr hp)))
  have hS5_sub : S5 ⊆ simplex3 := fun _ hp => hsub (Or.inl (Or.inr hp))
  have hS6_sub : S6 ⊆ simplex3 := fun _ hp => hsub (Or.inr hp)
  have hd : ∀ x y z : ℝ,
      ¬ (x < y ∧ y < z ∧ z < x) := fun _ _ _ ⟨a, b, c⟩ => by linarith
  have hopen : ∀ p : ℝ × ℝ × ℝ,
      (p ∈ S1 ↔ 0 < p.2.1 ∧ p.2.1 < p.1 ∧ p.1 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 3 / 2) ∧
      (p ∈ S2 ↔ 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 3 / 2) ∧
      (p ∈ S3 ↔ 0 < p.2.2 ∧ p.2.2 < p.1 ∧ p.1 < p.2.1 ∧ p.1 + p.2.1 + p.2.2 < 3 / 2) ∧
      (p ∈ S4 ↔ 0 < p.2.2 ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ p.1 + p.2.1 + p.2.2 < 3 / 2) ∧
      (p ∈ S5 ↔ 0 < p.1 ∧ p.1 < p.2.2 ∧ p.2.2 < p.2.1 ∧ p.1 + p.2.1 + p.2.2 < 3 / 2) ∧
      (p ∈ S6 ↔ 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < p.1 ∧ p.1 + p.2.1 + p.2.2 < 3 / 2) := by
    rintro ⟨x, y, z⟩
    simp only [S1, S2, S3, S4, S5, S6, e1, e2, e3, e4, e5, e6, R_xyz,
      mem_preimage, mem_ofPred_eq, MeasurableEquiv.trans_apply,
      MeasurableEquiv.refl_apply, swap12Equiv_apply, swap23Equiv_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> rintro ⟨a, b, c, d⟩ <;>
      exact ⟨a, b, c, by linarith⟩
  have hd12 : Disjoint S1 S2 := by
    rw [disjoint_left]; intro p a b
    linarith [((hopen p).1.mp a).2.1, ((hopen p).2.1.mp b).2.1]
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [disjoint_left]; rintro p (a | a) b
    · linarith [((hopen p).1.mp a).2.2.1, ((hopen p).2.2.1.mp b).2.1]
    · linarith [((hopen p).2.1.mp a).2.1, ((hopen p).2.1.mp a).2.2.1,
        ((hopen p).2.2.1.mp b).2.1, ((hopen p).2.2.1.mp b).2.2.1]
  have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [disjoint_left]; rintro p ((a | a) | a) b
    · linarith [((hopen p).1.mp a).2.1, ((hopen p).1.mp a).2.2.1,
        ((hopen p).2.2.2.1.mp b).2.1, ((hopen p).2.2.2.1.mp b).2.2.1]
    · linarith [((hopen p).2.1.mp a).2.1, ((hopen p).2.1.mp a).2.2.1,
        ((hopen p).2.2.2.1.mp b).2.1, ((hopen p).2.2.2.1.mp b).2.2.1]
    · linarith [((hopen p).2.2.1.mp a).2.2.1, ((hopen p).2.2.2.1.mp b).2.1,
        ((hopen p).2.2.2.1.mp b).2.2.1]
  have hd12345 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4) S5 := by
    rw [disjoint_left]; rintro p (((a | a) | a) | a) b
    · linarith [((hopen p).1.mp a).2.1, ((hopen p).2.2.2.2.1.mp b).2.1,
        ((hopen p).2.2.2.2.1.mp b).2.2.1]
    · linarith [((hopen p).2.1.mp a).2.2.1, ((hopen p).2.2.2.2.1.mp b).2.2.1]
    · linarith [((hopen p).2.2.1.mp a).2.1, ((hopen p).2.2.2.2.1.mp b).2.1]
    · linarith [((hopen p).2.2.2.1.mp a).2.1, ((hopen p).2.2.2.1.mp a).2.2.1,
        ((hopen p).2.2.2.2.1.mp b).2.1, ((hopen p).2.2.2.2.1.mp b).2.2.1]
  have hd123456 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6 := by
    rw [disjoint_left]; rintro p ((((a | a) | a) | a) | a) b
    · linarith [((hopen p).1.mp a).2.2.1, ((hopen p).2.2.2.2.2.mp b).2.2.1]
    · linarith [((hopen p).2.1.mp a).2.1, ((hopen p).2.2.2.2.2.mp b).2.1,
        ((hopen p).2.2.2.2.2.mp b).2.2.1]
    · linarith [((hopen p).2.2.1.mp a).2.1, ((hopen p).2.2.1.mp a).2.2.1,
        ((hopen p).2.2.2.2.2.mp b).2.1, ((hopen p).2.2.2.2.2.mp b).2.2.1]
    · linarith [((hopen p).2.2.2.1.mp a).2.1, ((hopen p).2.2.2.2.2.mp b).2.1]
    · linarith [((hopen p).2.2.2.2.1.mp a).2.1, ((hopen p).2.2.2.2.2.mp b).2.2.1]
  unfold funcI
  rw [← setIntegral_congr_set hae_eq]
  rw [setIntegral_union hd123456 hM6 (hI _ (subset_union_left.trans hsub)) (hI _ hS6_sub)]
  rw [setIntegral_union hd12345 hM5
    (hI _ ((subset_union_left.trans subset_union_left).trans hsub)) (hI _ hS5_sub)]
  rw [setIntegral_union hd1234 hM4
    (hI _ (((subset_union_left.trans subset_union_left).trans subset_union_left).trans hsub))
    (hI _ hS4_sub)]
  rw [setIntegral_union hd123 hM3
    (hI _ ((((subset_union_left.trans subset_union_left).trans subset_union_left).trans
      subset_union_left).trans hsub))
    (hI _ hS3_sub)]
  rw [setIntegral_union hd12 hM2 (hI _ hS1_sub) (hI _ hS2_sub)]
  have h1 : ∫ p in S1, g p = ∫ p in R_xyz, g p := rfl
  have h2 : ∫ p in S2, g p = ∫ p in R_xyz, g p :=
    setIntegral_perm_eq_R_xyz e2 measurePreserving_swap12 F_sq_symm_swap12
  have h3 : ∫ p in S3, g p = ∫ p in R_xyz, g p :=
    setIntegral_perm_eq_R_xyz e3 measurePreserving_swap23 F_sq_symm_swap23
  have h4 : ∫ p in S4, g p = ∫ p in R_xyz, g p :=
    setIntegral_perm_eq_R_xyz e4 (measurePreserving_swap23.comp measurePreserving_swap12)
      (fun p => by
        change (F_witness (swap23Equiv (swap12Equiv p))) ^ 2 = (F_witness p) ^ 2
        rw [F_sq_symm_swap23, F_sq_symm_swap12])
  have h5 : ∫ p in S5, g p = ∫ p in R_xyz, g p :=
    setIntegral_perm_eq_R_xyz e5 (measurePreserving_swap12.comp measurePreserving_swap23)
      (fun p => by
        change (F_witness (swap12Equiv (swap23Equiv p))) ^ 2 = (F_witness p) ^ 2
        rw [F_sq_symm_swap12, F_sq_symm_swap23])
  have h6 : ∫ p in S6, g p = ∫ p in R_xyz, g p :=
    setIntegral_perm_eq_R_xyz e6
      (measurePreserving_swap12.comp (measurePreserving_swap23.comp measurePreserving_swap12))
      (fun p => by
        change (F_witness (swap12Equiv (swap23Equiv (swap12Equiv p)))) ^ 2 = (F_witness p) ^ 2
        rw [F_sq_symm_swap12, F_sq_symm_swap23, F_sq_symm_swap12])
  rw [h1, h2, h3, h4, h5, h6]
  ring

end GEHPrimeGaps.Variational
