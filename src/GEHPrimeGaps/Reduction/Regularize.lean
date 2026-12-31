/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Variational.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Smooth regularization of a variational witness (Polymath8b §5.4)

Given a variational witness `w : Variational.VariationalWitness` and `ϑ ∈ (0, 1)` with
`2 * funcI w.F < ϑ * funcJ w.F`, constructs a smooth (`C^∞`), `S₃`-symmetric function
`F₃ : ℝ × ℝ × ℝ → ℝ` and `δ₂ ∈ (0, (ϑ / 2) / 8)` such that:

1. `F₃` is supported in `{δ₂ / 2 ≤ x, y, z ∧ x + y + z ≤ (3 / 2) * (ϑ / 2) - δ₂ / 2}`.
2. For all `x, y : ℝ` with `(5 / 4) * (ϑ / 2) - δ₂ / 2 ≤ x + y`, `∫ z : ℝ, F₃ (x, y, z) = 0`.
3. `0 < ∫ p, (F₃ p) ^ 2` and
   `∫ p, (F₃ p) ^ 2 < 3 * ∫_{x+y ≤ (3/4)*(ϑ/2)} (∫ z, F₃ (x, y, z))^2`.

The construction follows Polymath8b §5.4: rescale by `c = ϑ / 2 - η`, translate by
`(δ₂, δ₂, δ₂)` with `δ₂ = η / 4`, and convolve with a symmetric tensor-product bump
`ρ_r(x) ρ_r(y) ρ_r(z)` for sufficiently small `r ∈ (0, δ₂ / 2]`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace GEHPrimeGaps.Reduction

/-! ### Generic `L²` approximate-identity lemmas -/

private lemma isAddLeftInvariant_prod {G H : Type*} [AddGroup G] [AddGroup H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableAdd G] [MeasurableAdd H]
    (μ : Measure G) (ν : Measure H) [SigmaFinite μ] [SigmaFinite ν]
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] : (μ.prod ν).IsAddLeftInvariant :=
  ⟨fun ⟨a, b⟩ => ((measurePreserving_add_left μ a).prod (measurePreserving_add_left ν b)).map_eq⟩

private lemma isAddRightInvariant_prod {G H : Type*} [AddGroup G] [AddGroup H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableAdd G] [MeasurableAdd H]
    (μ : Measure G) (ν : Measure H) [SigmaFinite μ] [SigmaFinite ν]
    [μ.IsAddRightInvariant] [ν.IsAddRightInvariant] : (μ.prod ν).IsAddRightInvariant :=
  ⟨fun ⟨a, b⟩ => ((measurePreserving_add_right μ a).prod (measurePreserving_add_right ν b)).map_eq⟩

private lemma isNegInvariant_prod {G H : Type*} [AddGroup G] [AddGroup H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableNeg G] [MeasurableNeg H]
    (μ : Measure G) (ν : Measure H) [SigmaFinite μ] [SigmaFinite ν]
    [μ.IsNegInvariant] [ν.IsNegInvariant] : (μ.prod ν).IsNegInvariant :=
  ⟨by
    have h1 : Measure.map Neg.neg μ = μ := Measure.map_neg_eq_self μ
    have h2 : Measure.map Neg.neg ν = ν := Measure.map_neg_eq_self ν
    have := Measure.map_prod_map μ ν (measurable_neg (G := G)) (measurable_neg (G := H))
    rw [h1, h2] at this
    exact this.symm⟩

private lemma isAddHaarMeasure_prod {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    [ProperSpace G] [ProperSpace H]
    (μ : Measure G) (ν : Measure H) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    (μ.prod ν).IsAddHaarMeasure := by
  haveI : (μ.prod ν).IsAddLeftInvariant := isAddLeftInvariant_prod μ ν
  haveI : IsFiniteMeasureOnCompacts (μ.prod ν) := inferInstance
  haveI : Measure.IsOpenPosMeasure (μ.prod ν) := inferInstance
  exact {}

/-- Elementary Cauchy–Schwarz / Jensen inequality for a nonnegative probability weight `K`:
`(∫ K * h)² ≤ ∫ K * h²`. -/
private lemma sq_integral_mul_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K h : E → ℝ} (hK_nonneg : ∀ x, 0 ≤ K x) (hK_int : Integrable K μ) (hK_one : ∫ x, K x ∂μ = 1)
    (hKh_int : Integrable (fun x => K x * h x) μ)
    (hKh2_int : Integrable (fun x => K x * (h x) ^ 2) μ) :
    (∫ x, K x * h x ∂μ) ^ 2 ≤ ∫ x, K x * (h x) ^ 2 ∂μ := by
  set c := ∫ x, K x * h x ∂μ
  have hnn : 0 ≤ ∫ x, K x * (h x - c) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (hK_nonneg x) (sq_nonneg _)
  have hexp : (fun x => K x * (h x - c) ^ 2) =
      fun x => (K x * (h x) ^ 2 - 2 * c * (K x * h x)) + c ^ 2 * K x := by
    ext x; ring
  have h1 : Integrable (fun x => K x * (h x) ^ 2 - 2 * c * (K x * h x)) μ :=
    hKh2_int.sub (hKh_int.const_mul (2 * c))
  have h2 : Integrable (fun x => c ^ 2 * K x) μ := hK_int.const_mul (c ^ 2)
  rw [hexp, integral_add h1 h2, integral_sub hKh2_int (hKh_int.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, hK_one] at hnn
  linarith

/-- For a bounded measurable compactly supported function `f : E → ℝ`, the `L²` translation error
`∫ x, (f (x - q) - f x)²` can be made arbitrarily small for `‖q‖` sufficiently small. -/
private lemma exists_delta_l2_translate_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [ProperSpace E]
    [Measure.IsAddLeftInvariant (volume : Measure E)]
    [Measure.IsAddRightInvariant (volume : Measure E)]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf_supp : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : E, ‖q‖ < δ → ∫ x : E, (f (x - q) - f x) ^ 2 ≤ ε := by
  have hmemLp : MemLp f 2 (volume : Measure E) := by
    rcases hf_bdd with ⟨C, hC⟩
    have hfin : volume (tsupport f) < ⊤ := hf_supp.isCompact.measure_lt_top
    refine MemLp.mono' (memLp_indicator_const 2 (isClosed_tsupport f).measurableSet.nullMeasurableSet C
      (Or.inr hfin.ne)) hf_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport f
    · simp [Set.indicator_of_mem hx, hC x]
    · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  have hη_pos : 0 < Real.sqrt ε / 3 := by positivity
  obtain ⟨g, hg_supp, hg_dist, hg_cont, -⟩ :=
    hmemLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤)
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hg_memLp : MemLp g 2 (volume : Measure E) := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hfg_memLp : MemLp (f - g) 2 (volume : Measure E) := hmemLp.sub hg_memLp
  have hfg_int : Integrable (fun x => (f x - g x) ^ 2) volume := hfg_memLp.integrable_sq
  have hfg_l2 : ∫ x : E, (f x - g x) ^ 2 ≤ (Real.sqrt ε / 3) ^ 2 := by
    have h1 : (eLpNorm (f - g) 2 (volume : Measure E)).toReal ≤ Real.sqrt ε / 3 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
      rwa [ENNReal.toReal_ofReal hη_pos.le] at this
    have hsq : ∫ x : E, (f x - g x) ^ 2 = (eLpNorm (f - g) 2 (volume : Measure E)).toReal ^ 2 := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤) hfg_memLp.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
      have hl : (∫⁻ x : E, ‖(f - g) x‖ₑ ^ (2 : ℕ)) =
          ∫⁻ x : E, ENNReal.ofReal ((f x - g x) ^ 2) := by
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, Real.norm_eq_abs, Pi.sub_apply,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      have hsq_eq : (∫⁻ x : E, ‖(f - g) x‖ₑ ^ (2 : ℕ)).toReal = ∫ x : E, (f x - g x) ^ 2 := by
        rw [hl, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
          hfg_int.aestronglyMeasurable]
      exact hsq_eq.symm
    rw [hsq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  set K : Set E := Metric.cthickening 1 (tsupport g)
  have hK_compact : IsCompact K := hg_supp.isCompact.cthickening
  have hK_fin : volume K < ⊤ := hK_compact.measure_lt_top
  set M : ℝ := (volume K).toReal + 1
  have hM_pos : 0 < M := by positivity
  set α : ℝ := Real.sqrt ε / (3 * Real.sqrt M)
  have hα_pos : 0 < α := by positivity
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hg_uc α hα_pos
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun q hq => ?_⟩
  have hq0 : ‖q‖ < δ₀ := hq.trans_le (min_le_left _ _)
  have hq1 : ‖q‖ < 1 := hq.trans_le (min_le_right _ _)
  have hpt_g : ∀ x : E, (g (x - q) - g x) ^ 2 ≤ K.indicator (fun _ => α ^ 2) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hd : dist (x - q) x < δ₀ := by simpa [dist_eq_norm] using hq0
      have hlt : |g (x - q) - g x| < α := by simpa [Real.dist_eq] using hδ₀ hd
      calc (g (x - q) - g x) ^ 2 = |g (x - q) - g x| ^ 2 := (sq_abs _).symm
        _ ≤ α ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
    · rw [Set.indicator_of_notMem hx]
      have h1 : x ∉ tsupport g := fun h => hx (Metric.self_subset_cthickening _ h)
      have h2 : x - q ∉ tsupport g := by
        intro h; apply hx; refine Metric.mem_cthickening_iff.mpr ?_
        calc Metric.infEDist x (tsupport g) ≤ edist x (x - q) :=
              Metric.infEDist_le_edist_of_mem h
          _ = ENNReal.ofReal ‖x - (x - q)‖ := by rw [edist_dist, dist_eq_norm]
          _ = ENNReal.ofReal ‖q‖ := by rw [sub_sub_cancel]
          _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hq1.le
      simp [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  have hind_int : Integrable (K.indicator (fun _ => α ^ 2)) volume :=
    (integrable_indicator_iff hK_compact.measurableSet).mpr (integrableOn_const (hs := hK_fin.ne))
  have hgg_int : Integrable (fun x : E => (g (x - q) - g x) ^ 2) volume :=
    hind_int.mono'
      (((hg_cont.comp (continuous_id.sub continuous_const)).sub hg_cont).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_g x)
  have hgq_l2 : ∫ x : E, (g (x - q) - g x) ^ 2 ≤ (Real.sqrt ε / 3) ^ 2 :=
    calc ∫ x : E, (g (x - q) - g x) ^ 2
        ≤ ∫ x : E, K.indicator (fun _ => α ^ 2) x := integral_mono hgg_int hind_int hpt_g
      _ = (volume K).toReal * α ^ 2 := by
          rw [integral_indicator_const _ hK_compact.measurableSet, smul_eq_mul, Measure.real]
      _ ≤ M * α ^ 2 := by gcongr; dsimp [M]; linarith
      _ = (Real.sqrt ε / 3) ^ 2 := by
          dsimp [α]; field_simp; rw [Real.sq_sqrt hM_pos.le]
  have hf_shift_int : Integrable (fun x : E => (f (x - q) - g (x - q)) ^ 2) volume :=
    hfg_int.comp_sub_right q
  have hfg_shift_eq : ∫ x : E, (f (x - q) - g (x - q)) ^ 2 = ∫ x : E, (f x - g x) ^ 2 :=
    integral_sub_right_eq_self (fun x => (f x - g x) ^ 2) q
  have hpt3 : ∀ x : E, (f (x - q) - f x) ^ 2 ≤
      3 * ((f (x - q) - g (x - q)) ^ 2 + (g (x - q) - g x) ^ 2 + (f x - g x) ^ 2) := by
    intro x
    nlinarith [sq_nonneg ((f (x - q) - g (x - q)) - (g (x - q) - g x)),
      sq_nonneg ((f (x - q) - g (x - q)) + (f x - g x)),
      sq_nonneg ((g (x - q) - g x) + (f x - g x))]
  have hsum_int : Integrable (fun x : E =>
      3 * ((f (x - q) - g (x - q)) ^ 2 + (g (x - q) - g x) ^ 2 + (f x - g x) ^ 2)) volume :=
    ((hf_shift_int.add hgg_int).add hfg_int).const_mul 3
  have hf_diff_int : Integrable (fun x : E => (f (x - q) - f x) ^ 2) volume :=
    hsum_int.mono'
      (((hf_meas.comp (measurable_id.sub measurable_const)).sub hf_meas).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt3 x)
  have hfg_gg_int : Integrable (fun x : E =>
      (f (x - q) - g (x - q)) ^ 2 + (g (x - q) - g x) ^ 2) volume := hf_shift_int.add hgg_int
  have h1_int : ∫ x : E, ((f (x - q) - g (x - q)) ^ 2 + (g (x - q) - g x) ^ 2 + (f x - g x) ^ 2) =
      (∫ x : E, (f (x - q) - g (x - q)) ^ 2) + (∫ x : E, (g (x - q) - g x) ^ 2) +
        (∫ x : E, (f x - g x) ^ 2) := by
    rw [integral_add hfg_gg_int hfg_int, integral_add hf_shift_int hgg_int]
  calc ∫ x : E, (f (x - q) - f x) ^ 2
      ≤ ∫ x : E, 3 * ((f (x - q) - g (x - q)) ^ 2 + (g (x - q) - g x) ^ 2 + (f x - g x) ^ 2) :=
        integral_mono hf_diff_int hsum_int hpt3
    _ = 3 * ∫ x : E, ((f (x - q) - g (x - q)) ^ 2 + (g (x - q) - g x) ^ 2 + (f x - g x) ^ 2) :=
        integral_const_mul _ _
    _ = 3 * ((∫ x : E, (f (x - q) - g (x - q)) ^ 2) + (∫ x : E, (g (x - q) - g x) ^ 2) +
          (∫ x : E, (f x - g x) ^ 2)) := by rw [h1_int]
    _ = 3 * (2 * (∫ x : E, (f x - g x) ^ 2) + (∫ x : E, (g (x - q) - g x) ^ 2)) := by
        rw [hfg_shift_eq]; ring
    _ ≤ 3 * (2 * (Real.sqrt ε / 3) ^ 2 + (Real.sqrt ε / 3) ^ 2) := by linarith
    _ = ε := by rw [div_pow, Real.sq_sqrt hε.le]; ring

/-- Helper: a bounded measurable compactly supported function is integrable and square-integrable. -/
private lemma integrable_of_bdd_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [ProperSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf_supp : HasCompactSupport f) :
    Integrable f volume ∧ Integrable (fun x => (f x) ^ 2) volume := by
  rcases hf_bdd with ⟨C, hC⟩
  have hf_int : Integrable f volume := by
    refine ((integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
      (integrableOn_const (C := C) (hs := hf_supp.isCompact.measure_lt_top.ne)
        (hC := enorm_ne_top))).mono'
      hf_meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport f
    · simp [Set.indicator_of_mem hx, hC x]
    · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨hf_int, (hf_int.norm.const_mul C).mono' (hf_meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

/-- Convolution of a bounded compactly supported measurable function `f : E → ℝ` with a
nonnegative probability kernel `K : E → ℝ` supported in `{‖q‖ < δ}` satisfies
`∫ (f * K - f)² ≤ ε` whenever `sup_{‖q‖ < δ} ∫ (f(x - q) - f(x))² ≤ ε`. -/
private lemma l2_conv_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [ProperSpace E]
    [Measure.IsAddLeftInvariant (volume : Measure E)]
    [Measure.IsAddRightInvariant (volume : Measure E)]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {f K : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf_supp : HasCompactSupport f)
    (hK_nonneg : ∀ q, 0 ≤ K q) (hK_cont : Continuous K) (hK_supp : HasCompactSupport K)
    (hK_one : ∫ q : E, K q = 1) {δ ε : ℝ} (hε : 0 ≤ ε)
    (hK_rad : ∀ q : E, δ ≤ ‖q‖ → K q = 0)
    (h_trans : ∀ q : E, ‖q‖ < δ → ∫ x : E, (f (x - q) - f x) ^ 2 ≤ ε) :
    ∫ x : E, ((∫ q : E, K q * f (x - q)) - f x) ^ 2 ≤ ε := by
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  rcases hf_bdd with ⟨C, hC⟩
  have ⟨_, hf2_int⟩ := integrable_of_bdd_compact hf_meas ⟨C, hC⟩ hf_supp
  have hjoint_int : Integrable (fun p : E × E => K p.2 * (f (p.1 - p.2) - f p.1) ^ 2)
      (volume.prod volume) := by
    have hmeas : Measurable (fun p : E × E => K p.2 * (f (p.1 - p.2) - f p.1) ^ 2) :=
      (hK_cont.measurable.comp measurable_snd).mul
        (((hf_meas.comp (measurable_fst.sub measurable_snd)).sub
          (hf_meas.comp measurable_fst)).pow_const 2)
    have hdom1 : Integrable (fun p : E × E => 2 * (K p.2 * (f (p.1 - p.2)) ^ 2))
        (volume.prod volume) := by
      have hm : Measurable (fun p : E × E => 2 * (K p.2 * (f (p.1 - p.2)) ^ 2)) :=
        measurable_const.mul ((hK_cont.measurable.comp measurable_snd).mul
          ((hf_meas.comp (measurable_fst.sub measurable_snd)).pow_const 2))
      rw [integrable_prod_iff' hm.aestronglyMeasurable]
      constructor
      · refine ae_of_all _ fun q => ((hf2_int.comp_sub_right q).const_mul (K q)).const_mul 2
      · refine (hK_int.mul_const (2 * ∫ x : E, (f x) ^ 2)).congr (ae_of_all _ fun q => ?_)
        have hpt : ∀ x : E, ‖2 * (K q * (f (x - q)) ^ 2)‖ = (2 * K q) * (f (x - q)) ^ 2 := by
          intro x; rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (hK_nonneg q),
            abs_of_nonneg (sq_nonneg _)]; ring
        change K q * (2 * ∫ x : E, (f x) ^ 2) = ∫ x : E, ‖2 * (K q * (f (x - q)) ^ 2)‖
        simp_rw [hpt, integral_const_mul, integral_sub_right_eq_self (fun x => (f x) ^ 2) q]
        ring
    have hdom2 : Integrable (fun p : E × E => 2 * (K p.2 * (f p.1) ^ 2))
        (volume.prod volume) :=
      ((hf2_int.mul_prod hK_int).const_mul 2).congr (ae_of_all _ fun p => by dsimp; ring)
    refine (hdom1.add hdom2).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nonneg p.2) (sq_nonneg _))]
    have hsq : (f (p.1 - p.2) - f p.1) ^ 2 ≤ 2 * (f (p.1 - p.2)) ^ 2 + 2 * (f p.1) ^ 2 := by
      nlinarith [sq_nonneg (f (p.1 - p.2) + f p.1)]
    have := mul_le_mul_of_nonneg_left hsq (hK_nonneg p.2)
    dsimp only [Pi.add_apply]; linarith
  have hpt : ∀ x : E, ((∫ q : E, K q * f (x - q)) - f x) ^ 2 ≤
      ∫ q : E, K q * (f (x - q) - f x) ^ 2 := by
    intro x
    have hKfx : Integrable (fun q : E => K q * f (x - q)) volume :=
      (hK_int.mul_const C).mono'
        (hK_cont.measurable.mul (hf_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg q)]
          exact mul_le_mul_of_nonneg_left (hC _) (hK_nonneg q))
    have hKh : Integrable (fun q : E => K q * (f (x - q) - f x)) volume := by
      have : (fun q : E => K q * (f (x - q) - f x)) =
          fun q => K q * f (x - q) - f x * K q := by ext q; ring
      rw [this]; exact hKfx.sub (hK_int.const_mul (f x))
    have hKh2 : Integrable (fun q : E => K q * (f (x - q) - f x) ^ 2) volume :=
      (hK_int.mul_const ((2 * C) ^ 2)).mono'
        (hK_cont.measurable.mul
          (((hf_meas.comp (measurable_const.sub measurable_id)).sub measurable_const).pow_const 2)).aestronglyMeasurable
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg q), abs_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (hK_nonneg q)
          have hsub : |f (x - q) - f x| ≤ 2 * C := by
            calc |f (x - q) - f x| ≤ |f (x - q)| + |f x| := abs_sub _ _
              _ ≤ C + C := add_le_add (hC _) (hC _)
              _ = 2 * C := by ring
          calc (f (x - q) - f x) ^ 2 = |f (x - q) - f x| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsub 2)
    have hdiff_eq : (∫ q : E, K q * f (x - q)) - f x = ∫ q : E, K q * (f (x - q) - f x) := by
      have h1 : (fun q : E => K q * (f (x - q) - f x)) =
          fun q => K q * f (x - q) - f x * K q := by ext q; ring
      rw [h1, integral_sub hKfx (hK_int.const_mul (f x)), integral_const_mul, hK_one, mul_one]
    rw [hdiff_eq]
    exact sq_integral_mul_le hK_nonneg hK_int hK_one hKh hKh2
  have hRHS_int : Integrable (fun x : E => ∫ q : E, K q * (f (x - q) - f x) ^ 2) volume :=
    hjoint_int.integral_prod_left
  have hconv_meas : Measurable (fun x : E => ∫ q : E, K q * f (x - q)) :=
    ((hK_cont.measurable.comp measurable_snd).mul
      (hf_meas.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right
      |>.measurable
  have hLHS_int : Integrable (fun x : E => ((∫ q : E, K q * f (x - q)) - f x) ^ 2) volume :=
    hRHS_int.mono' ((hconv_meas.sub hf_meas).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  calc ∫ x : E, ((∫ q : E, K q * f (x - q)) - f x) ^ 2
      ≤ ∫ x : E, ∫ q : E, K q * (f (x - q) - f x) ^ 2 := integral_mono hLHS_int hRHS_int hpt
    _ = ∫ q : E, ∫ x : E, K q * (f (x - q) - f x) ^ 2 := integral_integral_swap hjoint_int
    _ = ∫ q : E, K q * ∫ x : E, (f (x - q) - f x) ^ 2 := by
        congr 1; ext q; exact integral_const_mul _ _
    _ ≤ ∫ q : E, K q * ε := by
        refine integral_mono ?_ (hK_int.mul_const ε) fun q => ?_
        · exact hjoint_int.integral_prod_right.congr
            (ae_of_all _ fun q => by dsimp only; exact integral_const_mul _ _)
        · by_cases hq : ‖q‖ < δ
          · exact mul_le_mul_of_nonneg_left (h_trans q hq) (hK_nonneg q)
          · push Not at hq; simp [hK_rad q hq]
    _ = ε := by rw [integral_mul_const, hK_one, one_mul]

/-- `L²` difference bound `|∫ f² - ∫ g²| ≤ √(∫ (f - g)²) * √(2 ∫ f² + 2 ∫ g²)`. -/
private lemma abs_integral_sq_sub_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg2 : Integrable (fun x => (f x - g x) ^ 2) μ) :
    |∫ x, (f x) ^ 2 ∂μ - ∫ x, (g x) ^ 2 ∂μ| ≤
      Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) *
        Real.sqrt (2 * ∫ x, (f x) ^ 2 ∂μ + 2 * ∫ x, (g x) ^ 2 ∂μ) := by
  have hprod : Integrable (fun x => (f x - g x) * (f x + g x)) μ := by
    have : (fun x => (f x - g x) * (f x + g x)) = fun x => (f x) ^ 2 - (g x) ^ 2 := by ext x; ring
    rw [this]; exact hf2.sub hg2
  have heq : ∫ x, (f x) ^ 2 ∂μ - ∫ x, (g x) ^ 2 ∂μ = ∫ x, (f x - g x) * (f x + g x) ∂μ := by
    rw [← integral_sub hf2 hg2]; congr 1; ext x; ring
  have hsum2 : Integrable (fun x => (f x + g x) ^ 2) μ := by
    refine ((hf2.const_mul 2).add (hg2.const_mul 2)).mono'
      (by
        have h1 : (fun x => (f x + g x) ^ 2) =
            fun x => 2 * (f x) ^ 2 + 2 * (g x) ^ 2 - (f x - g x) ^ 2 := by ext x; ring
        rw [h1]; exact (((hf2.const_mul 2).add (hg2.const_mul 2)).sub hfg2).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f x - g x)])
  have hcs : (∫ x, (f x - g x) * (f x + g x) ∂μ) ^ 2 ≤
      (∫ x, (f x - g x) ^ 2 ∂μ) * (∫ x, (f x + g x) ^ 2 ∂μ) := by
    set A := ∫ x, (f x - g x) ^ 2 ∂μ
    set B := ∫ x, (f x - g x) * (f x + g x) ∂μ
    set C := ∫ x, (f x + g x) ^ 2 ∂μ
    have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * A - 2 * a * b * B + b ^ 2 * C := by
      intro a b
      have hnn : 0 ≤ ∫ x, (a * (f x - g x) - b * (f x + g x)) ^ 2 ∂μ :=
        integral_nonneg fun _ => sq_nonneg _
      have hi1 : Integrable (fun x => a ^ 2 * (f x - g x) ^ 2 -
          2 * a * b * ((f x - g x) * (f x + g x))) μ :=
        (hfg2.const_mul (a ^ 2)).sub (hprod.const_mul (2 * a * b))
      have hi2 : Integrable (fun x => b ^ 2 * (f x + g x) ^ 2) μ := hsum2.const_mul (b ^ 2)
      have heq_q : (fun x => (a * (f x - g x) - b * (f x + g x)) ^ 2) =
          fun x => (a ^ 2 * (f x - g x) ^ 2 - 2 * a * b * ((f x - g x) * (f x + g x))) +
            b ^ 2 * (f x + g x) ^ 2 := by ext x; ring
      rw [heq_q, integral_add hi1 hi2,
        integral_sub (hfg2.const_mul _) (hprod.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hnn
      exact hnn
    by_cases hA : A = 0
    · have hB : B = 0 := by
        by_contra hBne
        have := hquad ((C + 1) / (2 * B)) 1
        rw [hA] at this
        have : 2 * ((C + 1) / (2 * B)) * 1 * B = C + 1 := by field_simp
        linarith
      simp [hA, hB]
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have := hquad B A
      nlinarith
  have hsum_le : ∫ x, (f x + g x) ^ 2 ∂μ ≤ 2 * ∫ x, (f x) ^ 2 ∂μ + 2 * ∫ x, (g x) ^ 2 ∂μ := by
    calc ∫ x, (f x + g x) ^ 2 ∂μ
        ≤ ∫ x, (2 * (f x) ^ 2 + 2 * (g x) ^ 2) ∂μ :=
          integral_mono hsum2 ((hf2.const_mul 2).add (hg2.const_mul 2)) fun x => by
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f x - g x)]
      _ = 2 * ∫ x, (f x) ^ 2 ∂μ + 2 * ∫ x, (g x) ^ 2 ∂μ := by
          rw [integral_add (hf2.const_mul 2) (hg2.const_mul 2),
            integral_const_mul, integral_const_mul]
  rw [heq]
  have hsq_le : (∫ x, (f x - g x) * (f x + g x) ∂μ) ^ 2 ≤
      (∫ x, (f x - g x) ^ 2 ∂μ) * (2 * ∫ x, (f x) ^ 2 ∂μ + 2 * ∫ x, (g x) ^ 2 ∂μ) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum_le (integral_nonneg fun _ => sq_nonneg _))
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  calc |∫ x, (f x - g x) * (f x + g x) ∂μ|
      = Real.sqrt ((∫ x, (f x - g x) * (f x + g x) ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ x, (f x - g x) ^ 2 ∂μ) *
          (2 * ∫ x, (f x) ^ 2 ∂μ + 2 * ∫ x, (g x) ^ 2 ∂μ)) := Real.sqrt_le_sqrt hsq_le

/-! ### Helper: normalized 1D bump function -/

private noncomputable def bump1D (r : ℝ) (hr : 0 < r) : ℝ → ℝ :=
  (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (0 : ℝ)).normed volume

private lemma bump1D_contDiff (r : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (bump1D r hr) := by
  unfold bump1D
  exact ContDiffBump.contDiff_normed (μ := (volume : Measure ℝ)) (n := (⊤ : ℕ∞)) _

private lemma bump1D_nonneg (r : ℝ) (hr : 0 < r) (t : ℝ) : 0 ≤ bump1D r hr t :=
  ContDiffBump.nonneg_normed _ t

private lemma bump1D_integral (r : ℝ) (hr : 0 < r) : ∫ t : ℝ, bump1D r hr t = 1 :=
  ContDiffBump.integral_normed _

private lemma bump1D_hasCompactSupport (r : ℝ) (hr : 0 < r) : HasCompactSupport (bump1D r hr) :=
  ContDiffBump.hasCompactSupport_normed _

private lemma bump1D_zero_of_le_abs (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : r ≤ |t|) :
    bump1D r hr t = 0 := by
  unfold bump1D ContDiffBump.normed
  have h := ContDiffBump.zero_of_le_dist
    (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (0 : ℝ)) (x := t)
    (by simpa [Real.dist_eq] using ht)
  simp [h]

private lemma bump1D_integrable (r : ℝ) (hr : 0 < r) : Integrable (bump1D r hr) volume :=
  (bump1D_contDiff r hr).continuous.integrable_of_hasCompactSupport (bump1D_hasCompactSupport r hr)

/-! ### Helper: `L²` norm closeness after convolution -/

private lemma l2_sq_diff_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    {I₀ η_l2 : ℝ} (hI₀_def : I₀ = ∫ x, (g x) ^ 2 ∂μ) (hI₀_nn : 0 ≤ I₀) (hη_nn : 0 ≤ η_l2)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg2 : Integrable (fun x => (f x - g x) ^ 2) μ)
    (hε1 : ∫ x, (f x - g x) ^ 2 ∂μ ≤ 1)
    (hεη : ∫ x, (f x - g x) ^ 2 ∂μ ≤ (η_l2 / (Real.sqrt (6 * I₀ + 4) + 1)) ^ 2) :
    |∫ x, (f x) ^ 2 ∂μ - I₀| ≤ η_l2 := by
  have hbound := abs_integral_sq_sub_le hf2 hg2 hfg2
  have hf_le : ∫ x, (f x) ^ 2 ∂μ ≤ 2 * I₀ + 2 * ∫ x, (f x - g x) ^ 2 ∂μ := by
    rw [hI₀_def]
    calc ∫ x, (f x) ^ 2 ∂μ
        ≤ ∫ x, (2 * (g x) ^ 2 + 2 * (f x - g x) ^ 2) ∂μ :=
          integral_mono hf2 ((hg2.const_mul 2).add (hfg2.const_mul 2))
            fun x => by
              change (f x) ^ 2 ≤ 2 * (g x) ^ 2 + 2 * (f x - g x) ^ 2
              nlinarith [sq_nonneg (f x - 2 * g x)]
      _ = 2 * ∫ x, (g x) ^ 2 ∂μ + 2 * ∫ x, (f x - g x) ^ 2 ∂μ := by
          rw [integral_add (hg2.const_mul 2) (hfg2.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hsum_le : 2 * ∫ x, (f x) ^ 2 ∂μ + 2 * ∫ x, (g x) ^ 2 ∂μ ≤ 6 * I₀ + 4 := by
    have : ∫ x, (g x) ^ 2 ∂μ = I₀ := hI₀_def.symm
    linarith
  have hsqrt_le : Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) ≤ η_l2 / (Real.sqrt (6 * I₀ + 4) + 1) := by
    calc Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ)
        ≤ Real.sqrt ((η_l2 / (Real.sqrt (6 * I₀ + 4) + 1)) ^ 2) := Real.sqrt_le_sqrt hεη
      _ = η_l2 / (Real.sqrt (6 * I₀ + 4) + 1) := Real.sqrt_sq (by positivity)
  have hstep : |∫ x, (f x) ^ 2 ∂μ - I₀| ≤
      Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) * Real.sqrt (2 * ∫ x, (f x) ^ 2 ∂μ + 2 * I₀) := by
    rw [hI₀_def]; exact hbound
  calc |∫ x, (f x) ^ 2 ∂μ - I₀|
      ≤ Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) * Real.sqrt (2 * ∫ x, (f x) ^ 2 ∂μ + 2 * I₀) := hstep
    _ ≤ (η_l2 / (Real.sqrt (6 * I₀ + 4) + 1)) * Real.sqrt (6 * I₀ + 4) :=
        mul_le_mul hsqrt_le (Real.sqrt_le_sqrt (by
          have : ∫ x, (g x) ^ 2 ∂μ = I₀ := hI₀_def.symm
          linarith))
          (Real.sqrt_nonneg _) (by positivity)
    _ ≤ η_l2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (6 * I₀ + 4)]

/-! ### Helper: `marginalZ w.F` equals the full-line integral on the first quadrant -/

private lemma marginalZ_eq_integral (w : Variational.VariationalWitness)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Variational.marginalZ w.F x y = ∫ z : ℝ, w.F (x, y, z) := by
  unfold Variational.marginalZ
  by_cases hxy : 0 ≤ 3 / 2 - x - y
  · rw [intervalIntegral.integral_of_le hxy, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with z hz
    have hz0 : z ≠ 0 := by simpa using hz
    by_cases h : z ∈ Set.Ioc 0 (3 / 2 - x - y)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; symm; apply w.support_subset
      intro ⟨_, _, hzn, hzsum⟩
      exact h ⟨lt_of_le_of_ne hzn (Ne.symm hz0), by linarith⟩
  · push Not at hxy
    have hRHS : ∫ z : ℝ, w.F (x, y, z) = 0 := by
      apply integral_eq_zero_of_ae; filter_upwards with z
      apply w.support_subset; intro ⟨_, _, hz0, hzsum⟩; linarith
    have hLHS : ∫ z in (0 : ℝ)..(3 / 2 - x - y), w.F (x, y, z) = 0 := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxy.le]
      rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z _ =>
        w.support_subset _ fun ⟨_, _, hz0, hzsum⟩ => by linarith]
      simp
    rw [hLHS, hRHS]

private lemma marginalZ_abs_le (w : Variational.VariationalWitness) {CF : ℝ}
    (hCF : ∀ p, |w.F p| ≤ CF) (x y : ℝ) :
    |Variational.marginalZ w.F x y| ≤ (3 / 2) * CF := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  by_cases h1 : 0 ≤ x ∧ 0 ≤ y
  · by_cases hxy : 0 ≤ 3 / 2 - x - y
    · unfold Variational.marginalZ
      calc |∫ z in (0 : ℝ)..(3 / 2 - x - y), w.F (x, y, z)|
          = ‖∫ z in (0 : ℝ)..(3 / 2 - x - y), w.F (x, y, z)‖ := (Real.norm_eq_abs _).symm
        _ ≤ CF * |3 / 2 - x - y - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => by
              simpa [Real.norm_eq_abs] using hCF _
        _ = CF * (3 / 2 - x - y) := by rw [sub_zero, abs_of_nonneg hxy]
        _ ≤ CF * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith [h1.1, h1.2]) hCF0
        _ = (3 / 2) * CF := by ring
    · push Not at hxy
      rw [marginalZ_eq_integral w h1.1 h1.2]
      have : ∫ z : ℝ, w.F (x, y, z) = 0 := by
        apply integral_eq_zero_of_ae; filter_upwards with z
        apply w.support_subset; intro ⟨_, _, hz0, hzsum⟩; linarith
      rw [this, abs_zero]; positivity
  · unfold Variational.marginalZ
    have hneg : x < 0 ∨ y < 0 := by by_contra hc; push Not at hc; exact h1 hc
    have h0 : ∀ z : ℝ, w.F (x, y, z) = 0 := fun z =>
      w.support_subset _ fun ⟨a, b, _, _⟩ => by rcases hneg with h | h <;> linarith
    simp [h0]; positivity

private lemma integral_triangle_eq {R : ℝ} (hR : 0 ≤ R) {g : ℝ × ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ q, |g q| ≤ B) :
    (∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..(R - x), g (x, y)) =
      ∫ q in {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ R}, g q := by
  set T : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ R}
  have hT_meas : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  rcases hg_bdd with ⟨B, hB⟩
  have hT_sub : T ⊆ Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) R := fun q ⟨h1, h2, h3⟩ =>
    ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  have hT_fin : volume T < ⊤ :=
    lt_of_le_of_lt (measure_mono hT_sub)
      (by rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top)
  have hgi : Integrable (T.indicator g) (volume.prod volume) :=
    ((integrable_indicator_iff hT_meas).mpr
      (integrableOn_const (C := B) (hs := hT_fin.ne) (hC := enorm_ne_top))).mono'
      (hg_meas.indicator hT_meas).aestronglyMeasurable
      (ae_of_all _ fun q => by
        by_cases hq : q ∈ T <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hq, hB q])
  rw [← integral_indicator hT_meas, Measure.volume_eq_prod, integral_prod _ hgi]
  rw [intervalIntegral.integral_of_le hR, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with x hx
  have hx0 : x ≠ 0 := by simpa using hx
  by_cases hmem : x ∈ Set.Ioc 0 R
  · rw [Set.indicator_of_mem hmem, intervalIntegral.integral_of_le (by linarith [hmem.2]),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with y hy
    have hy0 : y ≠ 0 := by simpa using hy
    by_cases hymem : y ∈ Set.Ioc 0 (R - x)
    · rw [Set.indicator_of_mem hymem, Set.indicator_of_mem (show (x, y) ∈ T from
        ⟨hmem.1.le, hymem.1.le, by linarith [hymem.2]⟩)]
    · rw [Set.indicator_of_notMem hymem, Set.indicator_of_notMem (fun ht : (x, y) ∈ T =>
        hymem ⟨lt_of_le_of_ne ht.2.1 (Ne.symm hy0), by linarith [ht.2.2]⟩)]
  · rw [Set.indicator_of_notMem hmem]; symm
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    exact Set.indicator_of_notMem (fun ht : (x, y) ∈ T =>
      hmem ⟨lt_of_le_of_ne ht.1 (Ne.symm hx0), by linarith [ht.2.1, ht.2.2]⟩) g

/-! ### Step 1: Rescale and translate the variational witness -/

private lemma rescale_translate_witness (w : Variational.VariationalWitness)
    {R₀ c δ₂ : ℝ} (hR₀_lt : R₀ < 1 / 2) (hc_pos : 0 < c) (hδ₂_pos : 0 < δ₂)
    (h_sum_le : (3 / 2) * c + 3 * δ₂ ≤ (3 / 2) * R₀)
    (h_tri : 2 * δ₂ + (3 / 4) * c ≤ (3 / 4) * R₀) :
    ∃ (F₂ : ℝ × ℝ × ℝ → ℝ) (CF CM : ℝ),
      Measurable F₂ ∧
      (∀ p, |F₂ p| ≤ CF) ∧
      (∀ p, F₂ p ≠ 0 → δ₂ < p.1 ∧ δ₂ < p.2.1 ∧ δ₂ < p.2.2 ∧
        p.1 + p.2.1 + p.2.2 ≤ (3 / 2) * c + 3 * δ₂) ∧
      HasCompactSupport F₂ ∧
      Variational.IsSymmetric3 F₂ ∧
      (∀ x y, (5 / 4) * c + 2 * δ₂ < x + y → ∫ z : ℝ, F₂ (x, y, z) = 0) ∧
      (∫ p : ℝ × ℝ × ℝ, (F₂ p) ^ 2 = c ^ 3 * Variational.funcI w.F) ∧
      Measurable (fun q : ℝ × ℝ => ∫ z : ℝ, F₂ (q.1, q.2, z)) ∧
      (∀ q : ℝ × ℝ, |∫ z : ℝ, F₂ (q.1, q.2, z)| ≤ CM) ∧
      HasCompactSupport (fun q : ℝ × ℝ => ∫ z : ℝ, F₂ (q.1, q.2, z)) ∧
      c ^ 4 * Variational.funcJ w.F ≤
        3 * ∫ q in {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ (3 / 4) * R₀},
          (∫ z : ℝ, F₂ (q.1, q.2, z)) ^ 2 := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := isAddLeftInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := isAddRightInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ)).IsNegInvariant := isNegInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant := isAddLeftInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsAddRightInvariant := isAddRightInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsNegInvariant := isNegInvariant_prod volume volume
  obtain ⟨CF, hCF⟩ := w.bounded
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  let F₁ : ℝ × ℝ × ℝ → ℝ := fun p =>
    if 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 then w.F (p.1 / c, p.2.1 / c, p.2.2 / c) else 0
  let F₂ : ℝ × ℝ × ℝ → ℝ := fun p => F₁ (p.1 - δ₂, p.2.1 - δ₂, p.2.2 - δ₂)
  have hF₂_meas : Measurable F₂ := by
    have h1 : Measurable F₁ := Measurable.ite
      ((measurableSet_Ioi.preimage measurable_fst).inter
        ((measurableSet_Ioi.preimage (measurable_fst.comp measurable_snd)).inter
          (measurableSet_Ioi.preimage (measurable_snd.comp measurable_snd))))
      (w.measurable.comp ((measurable_fst.div_const c).prodMk
        (((measurable_fst.comp measurable_snd).div_const c).prodMk
          ((measurable_snd.comp measurable_snd).div_const c))))
      measurable_const
    exact h1.comp ((measurable_fst.sub measurable_const).prodMk
      (((measurable_fst.comp measurable_snd).sub measurable_const).prodMk
        ((measurable_snd.comp measurable_snd).sub measurable_const)))
  have hF₂_bdd : ∀ p, |F₂ p| ≤ CF := fun p => by
    dsimp [F₂, F₁]; split_ifs; exact hCF _; simp [hCF0]
  have hF₂_supp : ∀ p, F₂ p ≠ 0 →
      δ₂ < p.1 ∧ δ₂ < p.2.1 ∧ δ₂ < p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ (3 / 2) * c + 3 * δ₂ := by
    intro p hp; dsimp [F₂, F₁] at hp; split_ifs at hp with h
    · have hmem : ((p.1 - δ₂) / c, (p.2.1 - δ₂) / c, (p.2.2 - δ₂) / c) ∈ Variational.simplex3 := by
        by_contra hc'; exact hp (w.support_subset _ hc')
      refine ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2], ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hmem.2.2.2 hc_pos.le
      have heq : ((p.1 - δ₂) / c + (p.2.1 - δ₂) / c + (p.2.2 - δ₂) / c) * c =
          p.1 + p.2.1 + p.2.2 - 3 * δ₂ := by field_simp; ring
      linarith
    · exact absurd rfl hp
  have hF₂_cs : HasCompactSupport F₂ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
        IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) ?_
    intro p hp; have ⟨h1, h2, h3, h4⟩ := hF₂_supp p hp
    exact ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hF₂_symm : Variational.IsSymmetric3 F₂ := by
    constructor <;> intro x y z <;> dsimp [F₂, F₁]
    · split_ifs with h1 h2 h2
      · exact w.symmetric.1 _ _ _
      · exact absurd ⟨h1.2.1, h1.1, h1.2.2⟩ h2
      · exact absurd ⟨h2.2.1, h2.1, h2.2.2⟩ h1
      · rfl
    · split_ifs with h1 h2 h2
      · exact w.symmetric.2 _ _ _
      · exact absurd ⟨h1.1, h1.2.2, h1.2.1⟩ h2
      · exact absurd ⟨h2.1, h2.2.2, h2.2.1⟩ h1
      · rfl
  have hF₂_vanish : ∀ x y, (5 / 4) * c + 2 * δ₂ < x + y → ∫ z : ℝ, F₂ (x, y, z) = 0 := by
    intro x y hxy
    by_cases h1 : 0 < x - δ₂ ∧ 0 < y - δ₂
    · by_cases h2 : (x - δ₂) / c + (y - δ₂) / c < 3 / 2
      · have hgt : 5 / 4 < (x - δ₂) / c + (y - δ₂) / c := by
          rw [← add_div, lt_div_iff₀ hc_pos]; linarith
        have hv : Variational.marginalZ w.F ((x - δ₂) / c) ((y - δ₂) / c) = 0 :=
          w.vanishing_marginal _ _ (div_pos h1.1 hc_pos) (div_pos h1.2 hc_pos) hgt h2
        rw [marginalZ_eq_integral w (div_pos h1.1 hc_pos).le (div_pos h1.2 hc_pos).le] at hv
        have heq2 : ∫ z : ℝ, F₂ (x, y, z) =
            ∫ z : ℝ, w.F ((x - δ₂) / c, (y - δ₂) / c, (z - δ₂) / c) := by
          refine integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({δ₂} : Set ℝ) = 0)] with z hz
          dsimp [F₂, F₁]; split_ifs with h
          · rfl
          · symm; apply w.support_subset; intro ⟨_, _, h3, _⟩
            have hzle : z ≤ δ₂ := by
              by_contra hg; push Not at hg; exact h ⟨h1.1, h1.2, by linarith⟩
            have : (z - δ₂) / c < 0 :=
              div_neg_of_neg_of_pos (by linarith [lt_of_le_of_ne hzle (by simpa using hz)]) hc_pos
            linarith
        rw [heq2, integral_sub_right_eq_self (fun t => w.F ((x - δ₂) / c, (y - δ₂) / c, t / c)) δ₂]
        have hdiv : ∫ t : ℝ, w.F ((x - δ₂) / c, (y - δ₂) / c, t / c) =
            c * ∫ t : ℝ, w.F ((x - δ₂) / c, (y - δ₂) / c, t) := by
          have := Measure.integral_comp_mul_left
            (fun t => w.F ((x - δ₂) / c, (y - δ₂) / c, t)) c⁻¹
          simp only [inv_inv, abs_of_pos hc_pos, smul_eq_mul] at this
          simpa only [div_eq_inv_mul] using this
        rw [hdiv, hv, mul_zero]
      · push Not at h2
        apply integral_eq_zero_of_ae; filter_upwards with z; dsimp [F₂, F₁]
        split_ifs with h
        · apply w.support_subset; intro ⟨_, _, _, hsum⟩
          have : 0 < (z - δ₂) / c := div_pos h.2.2 hc_pos; linarith
        · rfl
    · apply integral_eq_zero_of_ae; filter_upwards with z; dsimp [F₂, F₁]
      split_ifs with h; exact absurd ⟨h.1, h.2.1⟩ h1; rfl
  have hI_F₂ : ∫ p : ℝ × ℝ × ℝ, (F₂ p) ^ 2 = c ^ 3 * Variational.funcI w.F := by
    rw [show ∫ p : ℝ × ℝ × ℝ, (F₂ p) ^ 2 = ∫ p : ℝ × ℝ × ℝ, (F₁ p) ^ 2 from
      integral_sub_right_eq_self (fun p : ℝ × ℝ × ℝ => (F₁ p) ^ 2) (δ₂, δ₂, δ₂)]
    have hbad : volume ({p : ℝ × ℝ × ℝ | p.1 = 0} ∪ {p | p.2.1 = 0} ∪ {p | p.2.2 = 0}) = 0 := by
      have h1 : volume {p : ℝ × ℝ × ℝ | p.1 = 0} = 0 := by
        rw [show {p : ℝ × ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ by ext p; simp,
          Measure.volume_eq_prod, Measure.prod_prod]; simp
      have h2 : volume {p : ℝ × ℝ × ℝ | p.2.1 = 0} = 0 := by
        rw [show {p : ℝ × ℝ × ℝ | p.2.1 = 0} =
            (Set.univ : Set ℝ) ×ˢ (({0} : Set ℝ) ×ˢ Set.univ) by ext p; simp,
          Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]; simp
      have h3 : volume {p : ℝ × ℝ × ℝ | p.2.2 = 0} = 0 := by
        rw [show {p : ℝ × ℝ × ℝ | p.2.2 = 0} =
            (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) by ext p; simp,
          Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]; simp
      exact measure_union_null (measure_union_null h1 h2) h3
    have hpos_ae : ∫ p : ℝ × ℝ × ℝ, (F₁ p) ^ 2 =
        ∫ p : ℝ × ℝ × ℝ, (w.F (p.1 / c, p.2.1 / c, p.2.2 / c)) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hbad] with p hp
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or] at hp
      dsimp [F₁]; split_ifs with h
      · rfl
      · have hneg : p.1 / c < 0 ∨ p.2.1 / c < 0 ∨ p.2.2 / c < 0 := by
          by_contra hc'; push Not at hc'
          have h1 : 0 ≤ p.1 := by nlinarith [div_mul_cancel₀ p.1 hc_pos.ne']
          have h2 : 0 ≤ p.2.1 := by nlinarith [div_mul_cancel₀ p.2.1 hc_pos.ne']
          have h3 : 0 ≤ p.2.2 := by nlinarith [div_mul_cancel₀ p.2.2 hc_pos.ne']
          exact h ⟨lt_of_le_of_ne h1 (Ne.symm hp.1.1),
            lt_of_le_of_ne h2 (Ne.symm hp.1.2), lt_of_le_of_ne h3 (Ne.symm hp.2)⟩
        have h0 : w.F (p.1 / c, p.2.1 / c, p.2.2 / c) = 0 :=
          w.support_subset _ fun ⟨a, b, d, _⟩ => by rcases hneg with hn | hn | hn <;> linarith
        simp [h0]
    rw [hpos_ae]
    have hsmul : (fun p : ℝ × ℝ × ℝ => (w.F (p.1 / c, p.2.1 / c, p.2.2 / c)) ^ 2) =
        fun p => (fun q => (w.F q) ^ 2) (c⁻¹ • p) := by
      ext p; simp [Prod.smul_def, div_eq_inv_mul]
    rw [hsmul]
    have hcomp := Measure.integral_comp_smul (μ := (volume : Measure (ℝ × ℝ × ℝ)))
      (f := fun q => (w.F q) ^ 2) c⁻¹
    rw [hcomp]
    have hfd : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
    rw [hfd, inv_pow, inv_inv, abs_of_pos (pow_pos hc_pos 3), smul_eq_mul]
    congr 1; unfold Variational.funcI
    have hs_meas : MeasurableSet Variational.simplex3 :=
      (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
          ((measurableSet_le measurable_const (measurable_snd.comp measurable_snd)).inter
            (measurableSet_le ((measurable_fst.add (measurable_fst.comp measurable_snd)).add
              (measurable_snd.comp measurable_snd)) measurable_const)))
    rw [← integral_indicator hs_meas]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ Variational.simplex3
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; simp [w.support_subset p hp]
  let M₂ : ℝ × ℝ → ℝ := fun q => ∫ z : ℝ, F₂ (q.1, q.2, z)
  have hM₂_eq : ∀ x y, M₂ (x, y) =
      if δ₂ < x ∧ δ₂ < y then c * Variational.marginalZ w.F ((x - δ₂) / c) ((y - δ₂) / c)
      else 0 := by
    intro x y; dsimp [M₂]; split_ifs with h
    · have h1 : 0 < (x - δ₂) / c := div_pos (by linarith) hc_pos
      have h2 : 0 < (y - δ₂) / c := div_pos (by linarith) hc_pos
      rw [marginalZ_eq_integral w h1.le h2.le]
      have heq : ∫ z : ℝ, F₂ (x, y, z) =
          ∫ z : ℝ, w.F ((x - δ₂) / c, (y - δ₂) / c, (z - δ₂) / c) := by
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({δ₂} : Set ℝ) = 0)] with z hz
        dsimp [F₂, F₁]; split_ifs with h'
        · rfl
        · symm; apply w.support_subset; intro ⟨_, _, hz0, _⟩
          have hzle : z ≤ δ₂ := by
            by_contra hg; push Not at hg; exact h' ⟨by linarith, by linarith, by linarith⟩
          have : (z - δ₂) / c < 0 :=
            div_neg_of_neg_of_pos (by linarith [lt_of_le_of_ne hzle (by simpa using hz)]) hc_pos
          linarith
      rw [heq, integral_sub_right_eq_self (fun t => w.F ((x - δ₂) / c, (y - δ₂) / c, t / c)) δ₂]
      have hdiv : ∫ t : ℝ, w.F ((x - δ₂) / c, (y - δ₂) / c, t / c) =
          c * ∫ t : ℝ, w.F ((x - δ₂) / c, (y - δ₂) / c, t) := by
        have := Measure.integral_comp_mul_left
          (fun t => w.F ((x - δ₂) / c, (y - δ₂) / c, t)) c⁻¹
        simp only [inv_inv, abs_of_pos hc_pos, smul_eq_mul] at this
        simpa only [div_eq_inv_mul] using this
      exact hdiv
    · apply integral_eq_zero_of_ae; filter_upwards with z; dsimp [F₂, F₁]
      split_ifs with h'; exact absurd ⟨by linarith, by linarith⟩ h; rfl
  have hM₂_meas : Measurable M₂ := by
    have hm : Measurable (Function.uncurry fun (q : ℝ × ℝ) (z : ℝ) => F₂ (q.1, q.2, z)) :=
      hF₂_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  set CM : ℝ := c * ((3 / 2) * CF)
  have hM₂_bdd : ∀ q : ℝ × ℝ, |M₂ q| ≤ CM := fun ⟨x, y⟩ => by
    rw [hM₂_eq]; split_ifs
    · rw [abs_mul, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (marginalZ_abs_le w hCF _ _) hc_pos.le
    · simp; positivity
  have hM₂_cs : HasCompactSupport M₂ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ?_
    intro ⟨x, y⟩ hq
    have hq' : M₂ (x, y) ≠ 0 := hq
    rw [hM₂_eq] at hq'; split_ifs at hq' with h
    · have hsum : x + y ≤ (3 / 2) * c + 2 * δ₂ := by
        by_contra hgt; push Not at hgt
        have h0 : Variational.marginalZ w.F ((x - δ₂) / c) ((y - δ₂) / c) = 0 := by
          rw [marginalZ_eq_integral w (div_pos (by linarith) hc_pos).le
            (div_pos (by linarith) hc_pos).le]
          apply integral_eq_zero_of_ae; filter_upwards with z
          apply w.support_subset; intro ⟨_, _, hz0, hsum'⟩
          have : (x - δ₂) / c + (y - δ₂) / c > 3 / 2 := by
            rw [← add_div, gt_iff_lt, lt_div_iff₀ hc_pos]; linarith
          linarith
        exact hq' (by simp [h0])
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact absurd rfl hq'
  have ⟨_, hM₂_sq_int⟩ := integrable_of_bdd_compact hM₂_meas ⟨CM, hM₂_bdd⟩ hM₂_cs
  have hJ_F₂ : c ^ 4 * Variational.funcJ w.F ≤
      3 * ∫ q in {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ (3 / 4) * R₀}, (M₂ q) ^ 2 := by
    set T₀ : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 3 / 4}
    set T' : Set (ℝ × ℝ) := {q | δ₂ < q.1 ∧ δ₂ < q.2 ∧ q.1 + q.2 ≤ 2 * δ₂ + (3 / 4) * c}
    set T : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ (3 / 4) * R₀}
    have hT₀_meas : MeasurableSet T₀ :=
      (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
    have hT'_meas : MeasurableSet T' :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
    have hT'_sub : T' ⊆ T := fun q ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩
    have hmono : ∫ q in T', (M₂ q) ^ 2 ≤ ∫ q in T, (M₂ q) ^ 2 :=
      setIntegral_mono_set hM₂_sq_int.integrableOn
        (ae_of_all _ fun _ => sq_nonneg _) hT'_sub.eventuallySubset
    have hM_meas_w : Measurable (fun q : ℝ × ℝ => (Variational.marginalZ w.F q.1 q.2) ^ 2) := by
      have hm0 : Measurable (Function.uncurry fun (q : ℝ × ℝ) (z : ℝ) => w.F (q.1, q.2, z)) :=
        w.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hm1 : Measurable (fun q : ℝ × ℝ => ∫ z : ℝ, w.F (q.1, q.2, z)) :=
        hm0.stronglyMeasurable.integral_prod_right.measurable
      have hite : Measurable (fun q : ℝ × ℝ =>
          (if q ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) then ∫ z : ℝ, w.F (q.1, q.2, z) else 0) ^ 2) :=
        (Measurable.ite (measurableSet_Ici.prod measurableSet_Ici) hm1 measurable_const).pow_const 2
      have hEq : (fun q : ℝ × ℝ => (Variational.marginalZ w.F q.1 q.2) ^ 2) =
          fun q => (if q ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) then ∫ z : ℝ, w.F (q.1, q.2, z) else 0) ^ 2 := by
        ext q; by_cases h : 0 ≤ q.1 ∧ 0 ≤ q.2
        · have hmem : q ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := h
          rw [if_pos hmem, marginalZ_eq_integral w h.1 h.2]
        · have hneg : q.1 < 0 ∨ q.2 < 0 := by by_contra hc; push Not at hc; exact h hc
          have hmem : q ∉ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := h
          have h0 : Variational.marginalZ w.F q.1 q.2 = 0 := by
            unfold Variational.marginalZ
            have : ∀ z : ℝ, w.F (q.1, q.2, z) = 0 := fun z =>
              w.support_subset _ fun ⟨a, b, _, _⟩ => by rcases hneg with h1 | h2 <;> linarith
            simp [this]
          rw [if_neg hmem, h0]
      rw [hEq]; exact hite
    have hT₀_eq : Variational.funcJ w.F = 3 * ∫ q in T₀, (Variational.marginalZ w.F q.1 q.2) ^ 2 := by
      unfold Variational.funcJ; congr 1
      exact integral_triangle_eq (by norm_num) hM_meas_w
        ⟨((3 / 2) * CF) ^ 2, fun q => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (marginalZ_abs_le w hCF q.1 q.2) 2⟩
    have heval : ∫ q in T', (M₂ q) ^ 2 =
        c ^ 4 * ∫ q in T₀, (Variational.marginalZ w.F q.1 q.2) ^ 2 := by
      rw [← integral_indicator hT'_meas, ← integral_indicator hT₀_meas,
        ← integral_add_right_eq_self (fun q : ℝ × ℝ => T'.indicator (fun p => (M₂ p) ^ 2) q) (δ₂, δ₂)]
      have hscale : (fun q : ℝ × ℝ => T'.indicator (fun p => (M₂ p) ^ 2) (q + (δ₂, δ₂))) =
          fun q => c ^ 2 * (fun u : ℝ × ℝ =>
            ({u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2 ∧ u.1 + u.2 ≤ 3 / 4}).indicator
              (fun u => (Variational.marginalZ w.F u.1 u.2) ^ 2) u) (c⁻¹ • q) := by
        ext ⟨q1, q2⟩
        change T'.indicator (fun p => (M₂ p) ^ 2) (q1 + δ₂, q2 + δ₂) =
          c ^ 2 * ({u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2 ∧ u.1 + u.2 ≤ 3 / 4}).indicator
            (fun u => (Variational.marginalZ w.F u.1 u.2) ^ 2) (c⁻¹ * q1, c⁻¹ * q2)
        simp_rw [← div_eq_inv_mul]
        by_cases h : (q1 + δ₂, q2 + δ₂) ∈ T'
        · have h' : (q1 / c, q2 / c) ∈ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2 ∧ u.1 + u.2 ≤ 3 / 4} :=
            ⟨div_pos (by linarith [h.1]) hc_pos, div_pos (by linarith [h.2.1]) hc_pos, by
              rw [← add_div, div_le_iff₀ hc_pos]; linarith [h.2.2]⟩
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h', hM₂_eq]
          simp only [h.1, h.2.1, and_self, ite_true, add_sub_cancel_right]; ring
        · have h' : (q1 / c, q2 / c) ∉ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2 ∧ u.1 + u.2 ≤ 3 / 4} := by
            intro ⟨a, b, d⟩; apply h
            have ha : 0 < q1 := by have := mul_pos a hc_pos; rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
            have hb : 0 < q2 := by have := mul_pos b hc_pos; rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
            have hd : q1 + q2 ≤ (3 / 4) * c := by rw [← add_div, div_le_iff₀ hc_pos] at d; exact d
            exact ⟨by linarith, by linarith, by linarith⟩
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero]
      haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_prod volume volume
      rw [hscale, integral_const_mul, Measure.integral_comp_smul]
      have hfd : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
      rw [hfd, inv_pow, inv_inv, abs_of_pos (pow_pos hc_pos 2), smul_eq_mul, ← mul_assoc,
        show c ^ 2 * c ^ 2 = c ^ 4 by ring]
      congr 1; refine integral_congr_ae ?_
      have hbad : volume ({q : ℝ × ℝ | q.1 = 0} ∪ {q : ℝ × ℝ | q.2 = 0}) = 0 := by
        have h1 : volume {q : ℝ × ℝ | q.1 = 0} = 0 := by
          rw [show {q : ℝ × ℝ | q.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ by ext q; simp,
            Measure.volume_eq_prod, Measure.prod_prod]; simp
        have h2 : volume {q : ℝ × ℝ | q.2 = 0} = 0 := by
          rw [show {q : ℝ × ℝ | q.2 = 0} = (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) by ext q; simp,
            Measure.volume_eq_prod, Measure.prod_prod]; simp
        exact measure_union_null h1 h2
      filter_upwards [compl_mem_ae_iff.mpr hbad] with q hq
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or] at hq
      by_cases h : q ∈ T₀
      · have hq_in : q ∈ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2 ∧ u.1 + u.2 ≤ 3 / 4} :=
          ⟨lt_of_le_of_ne h.1 (Ne.symm hq.1), lt_of_le_of_ne h.2.1 (Ne.symm hq.2), h.2.2⟩
        rw [Set.indicator_of_mem hq_in, Set.indicator_of_mem h]
      · have hq_out : q ∉ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2 ∧ u.1 + u.2 ≤ 3 / 4} :=
          fun ⟨a, b, d⟩ => h ⟨a.le, b.le, d⟩
        rw [Set.indicator_of_notMem hq_out, Set.indicator_of_notMem h]
    rw [hT₀_eq]; linarith
  exact ⟨F₂, CF, CM, hF₂_meas, hF₂_bdd, hF₂_supp, hF₂_cs, hF₂_symm, hF₂_vanish,
    hI_F₂, hM₂_meas, hM₂_bdd, hM₂_cs, hJ_F₂⟩

/-! ### Main regularization theorem -/

/-- Polymath8b §5.4 regularization for `k = 3`, `m = 1`, `ε = 1/4`. -/
theorem exists_regularized_witness (w : Variational.VariationalWitness) (ϑ : ℝ)
    (hϑ_pos : 0 < ϑ) (hϑ_lt : ϑ < 1)
    (h_ratio : 2 * Variational.funcI w.F < ϑ * Variational.funcJ w.F) :
    ∃ (F₃ : ℝ × ℝ × ℝ → ℝ) (δ₂ : ℝ),
      0 < δ₂ ∧
      δ₂ < (ϑ / 2) / 8 ∧
      ContDiff ℝ ∞ F₃ ∧
      (∀ p, F₃ p ≠ 0 →
        δ₂ / 2 ≤ p.1 ∧ δ₂ / 2 ≤ p.2.1 ∧ δ₂ / 2 ≤ p.2.2 ∧
        p.1 + p.2.1 + p.2.2 ≤ (3 / 2) * (ϑ / 2) - δ₂ / 2) ∧
      Variational.IsSymmetric3 F₃ ∧
      (∀ x y : ℝ, (5 / 4) * (ϑ / 2) - δ₂ / 2 ≤ x + y → ∫ z : ℝ, F₃ (x, y, z) = 0) ∧
      0 < ∫ p : ℝ × ℝ × ℝ, (F₃ p) ^ 2 ∧
      ∫ p : ℝ × ℝ × ℝ, (F₃ p) ^ 2 <
        3 * ∫ x in (0 : ℝ)..((3 / 4) * (ϑ / 2)),
          ∫ y in (0 : ℝ)..((3 / 4) * (ϑ / 2) - x), (∫ z : ℝ, F₃ (x, y, z)) ^ 2 := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := isAddLeftInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := isAddRightInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ)).IsNegInvariant := isNegInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant := isAddLeftInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsAddRightInvariant := isAddRightInvariant_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_prod volume volume
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsNegInvariant := isNegInvariant_prod volume volume
  set R₀ : ℝ := ϑ / 2 with hR₀_def
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_lt : R₀ < 1 / 2 := by rw [hR₀_def]; linarith
  have h_ratio' : Variational.funcI w.F < R₀ * Variational.funcJ w.F := by rw [hR₀_def]; linarith
  have hJ_pos : 0 < Variational.funcJ w.F := pos_of_mul_pos_right (w.I_pos.trans h_ratio') hR₀_pos.le
  set gap : ℝ := R₀ * Variational.funcJ w.F - Variational.funcI w.F
  have hgap_pos : 0 < gap := sub_pos.mpr h_ratio'
  set η : ℝ := min (R₀ / 4) (gap / (2 * Variational.funcJ w.F))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_R : η ≤ R₀ / 4 := min_le_left _ _
  have hη_le_gap : η ≤ gap / (2 * Variational.funcJ w.F) := min_le_right _ _
  set c : ℝ := R₀ - η
  have hc_pos : 0 < c := by linarith
  set δ₂ : ℝ := η / 4 with hδ₂_def
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hδ₂_lt : δ₂ < R₀ / 8 := by rw [hδ₂_def]; linarith
  set R : ℝ := (3 / 4) * R₀
  have hR_pos : 0 < R := by positivity
  have h_c_ratio : c ^ 3 * Variational.funcI w.F < c ^ 4 * Variational.funcJ w.F := by
    have h1 : Variational.funcI w.F < c * Variational.funcJ w.F := by
      have : η * Variational.funcJ w.F ≤ gap / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * Variational.funcJ w.F)).mp hη_le_gap
        linarith
      dsimp [c, gap] at this ⊢; linarith
    exact by nlinarith [pow_pos hc_pos 3]
  obtain ⟨F₂, CF, CM, hF₂_meas, hF₂_bdd, hF₂_supp, hF₂_cs, hF₂_symm, hF₂_vanish,
      hI_F₂, hM₂_meas, hM₂_bdd, hM₂_cs, hJ_F₂⟩ :=
    rescale_translate_witness w hR₀_lt hc_pos hδ₂_pos
      (by dsimp [c, δ₂]; linarith) (by dsimp [c, δ₂]; linarith)
  set M₂ : ℝ × ℝ → ℝ := fun q => ∫ z : ℝ, F₂ (q.1, q.2, z)
  set T : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ R}
  set I₂ : ℝ := ∫ p : ℝ × ℝ × ℝ, (F₂ p) ^ 2
  set J₂ : ℝ := ∫ q in T, (M₂ q) ^ 2
  have hI₂_pos : 0 < I₂ := by rw [hI_F₂]; exact mul_pos (pow_pos hc_pos 3) w.I_pos
  have hJ₂_nn : 0 ≤ J₂ := integral_nonneg fun _ => sq_nonneg _
  have hgap₂ : 0 < 3 * J₂ - I₂ := by linarith
  set η_l2 : ℝ := min (I₂ / 2) ((3 * J₂ - I₂) / 4)
  have hη_l2_pos : 0 < η_l2 := lt_min (by positivity) (by positivity)
  set ε_I : ℝ := (η_l2 / (Real.sqrt (6 * I₂ + 4) + 1)) ^ 2
  set ε_J : ℝ := (η_l2 / (3 * (Real.sqrt (6 * J₂ + 4) + 1))) ^ 2
  set ε_all : ℝ := min ε_I (min ε_J 1)
  have hε_all_pos : 0 < ε_all := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  obtain ⟨δ_3, hδ_3_pos, h_trans_3⟩ := exists_delta_l2_translate_le hF₂_meas ⟨CF, hF₂_bdd⟩ hF₂_cs hε_all_pos
  obtain ⟨δ_2, hδ_2_pos, h_trans_2⟩ := exists_delta_l2_translate_le hM₂_meas ⟨CM, hM₂_bdd⟩ hM₂_cs hε_all_pos
  set r : ℝ := min (δ₂ / 2) (min δ_3 δ_2)
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min hδ_3_pos hδ_2_pos)
  have hr_le_d2 : r ≤ δ₂ / 2 := min_le_left _ _
  have hr_le_3 : r ≤ δ_3 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_2 : r ≤ δ_2 := (min_le_right _ _).trans (min_le_right _ _)
  let ρ : ℝ → ℝ := bump1D r hr_pos
  let K₃ : ℝ × ℝ × ℝ → ℝ := fun q => ρ q.1 * (ρ q.2.1 * ρ q.2.2)
  let K₂ : ℝ × ℝ → ℝ := fun q => ρ q.1 * ρ q.2
  have hρ_cd : ContDiff ℝ ∞ ρ := bump1D_contDiff r hr_pos
  have hρ_nn : ∀ t, 0 ≤ ρ t := bump1D_nonneg r hr_pos
  have hρ_one : ∫ t : ℝ, ρ t = 1 := bump1D_integral r hr_pos
  have hρ_zero : ∀ t, r ≤ |t| → ρ t = 0 := fun _ => bump1D_zero_of_le_abs r hr_pos
  have hK₃_cd : ContDiff ℝ ∞ K₃ :=
    (hρ_cd.comp contDiff_fst).mul ((hρ_cd.comp (contDiff_fst.comp contDiff_snd)).mul
      (hρ_cd.comp (contDiff_snd.comp contDiff_snd)))
  have hK₃_nn : ∀ q, 0 ≤ K₃ q := fun q => mul_nonneg (hρ_nn _) (mul_nonneg (hρ_nn _) (hρ_nn _))
  have hK₃_cs : HasCompactSupport K₃ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
        IsCompact (Set.Icc (-r) r ×ˢ (Set.Icc (-r) r ×ˢ Set.Icc (-r) r))) ?_
    intro q hq; dsimp [K₃] at hq
    have h1 : |q.1| < r := by by_contra h; push Not at h; exact hq (by simp [hρ_zero _ h])
    have h2 : |q.2.1| < r := by by_contra h; push Not at h; exact hq (by simp [hρ_zero _ h])
    have h3 : |q.2.2| < r := by by_contra h; push Not at h; exact hq (by simp [hρ_zero _ h])
    rw [abs_lt] at h1 h2 h3
    exact ⟨⟨h1.1.le, h1.2.le⟩, ⟨⟨h2.1.le, h2.2.le⟩, ⟨h3.1.le, h3.2.le⟩⟩⟩
  have hK₃_one : ∫ q : ℝ × ℝ × ℝ, K₃ q = 1 := by
    change ∫ q : ℝ × (ℝ × ℝ), ρ q.1 * (ρ q.2.1 * ρ q.2.2) ∂(volume.prod (volume.prod volume)) = 1
    rw [integral_prod_mul (f := ρ) (g := fun p : ℝ × ℝ => ρ p.1 * ρ p.2),
      integral_prod_mul (f := ρ) (g := ρ), hρ_one, mul_one, mul_one]
  have hK₃_rad : ∀ q : ℝ × ℝ × ℝ, r ≤ ‖q‖ → K₃ q = 0 := by
    intro q hq; dsimp [K₃]; rw [Prod.norm_def, Prod.norm_def, le_max_iff, le_max_iff] at hq
    rcases hq with h1 | h2 | h3
    · simp [hρ_zero q.1 (by simpa [Real.norm_eq_abs] using h1)]
    · simp [hρ_zero q.2.1 (by simpa [Real.norm_eq_abs] using h2)]
    · simp [hρ_zero q.2.2 (by simpa [Real.norm_eq_abs] using h3)]
  have hK₂_cont : Continuous K₂ :=
    (hρ_cd.continuous.comp continuous_fst).mul (hρ_cd.continuous.comp continuous_snd)
  have hK₂_nn : ∀ q, 0 ≤ K₂ q := fun q => mul_nonneg (hρ_nn _) (hρ_nn _)
  have hK₂_cs : HasCompactSupport K₂ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-r) r ×ˢ Set.Icc (-r) r)) ?_
    intro q hq; dsimp [K₂] at hq
    have h1 : |q.1| < r := by by_contra h; push Not at h; exact hq (by simp [hρ_zero _ h])
    have h2 : |q.2| < r := by by_contra h; push Not at h; exact hq (by simp [hρ_zero _ h])
    rw [abs_lt] at h1 h2; exact ⟨⟨h1.1.le, h1.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩
  have hK₂_one : ∫ q : ℝ × ℝ, K₂ q = 1 := by
    rw [Measure.volume_eq_prod, integral_prod_mul, hρ_one, mul_one]
  have hK₂_rad : ∀ q : ℝ × ℝ, r ≤ ‖q‖ → K₂ q = 0 := by
    intro q hq; dsimp [K₂]; rw [Prod.norm_def, le_max_iff] at hq
    rcases hq with h1 | h2
    · simp [hρ_zero q.1 (by simpa [Real.norm_eq_abs] using h1)]
    · simp [hρ_zero q.2 (by simpa [Real.norm_eq_abs] using h2)]
  have ⟨hF₂_int, hF₂_sq_int⟩ := integrable_of_bdd_compact hF₂_meas ⟨CF, hF₂_bdd⟩ hF₂_cs
  have ⟨_, hM₂_sq_int⟩ := integrable_of_bdd_compact hM₂_meas ⟨CM, hM₂_bdd⟩ hM₂_cs
  let F₃ : ℝ × ℝ × ℝ → ℝ := convolution F₂ K₃ (ContinuousLinearMap.mul ℝ ℝ) volume
  have hF₃_cd : ContDiff ℝ ∞ F₃ :=
    hK₃_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hF₂_int.locallyIntegrable hK₃_cd
  have hF₃_eq_q : ∀ p : ℝ × ℝ × ℝ, F₃ p = ∫ q : ℝ × ℝ × ℝ, K₃ q * F₂ (p - q) := by
    intro p; change ∫ s : ℝ × ℝ × ℝ, F₂ s * K₃ (p - s) = _
    have heq : ∫ q : ℝ × ℝ × ℝ, F₂ (p - q) * K₃ q = ∫ s : ℝ × ℝ × ℝ, F₂ s * K₃ (p - s) := by
      have := integral_sub_left_eq_self (fun s : ℝ × ℝ × ℝ => F₂ s * K₃ (p - s)) volume p
      simpa only [sub_sub_cancel] using this
    rw [← heq]; congr 1; ext q; ring
  have hF₃_supp : ∀ p : ℝ × ℝ × ℝ, F₃ p ≠ 0 →
      δ₂ / 2 ≤ p.1 ∧ δ₂ / 2 ≤ p.2.1 ∧ δ₂ / 2 ≤ p.2.2 ∧
      p.1 + p.2.1 + p.2.2 ≤ (3 / 2) * R₀ - δ₂ / 2 := by
    intro p hp; by_contra hbad; apply hp; rw [hF₃_eq_q]
    apply integral_eq_zero_of_ae; filter_upwards with q
    by_cases hq : r ≤ ‖q‖
    · simp [hK₃_rad q hq]
    · push Not at hq; rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff] at hq
      have hq1 : |q.1| < r := by simpa [Real.norm_eq_abs] using hq.1
      have hq2 : |q.2.1| < r := by simpa [Real.norm_eq_abs] using hq.2.1
      have hq3 : |q.2.2| < r := by simpa [Real.norm_eq_abs] using hq.2.2
      rw [abs_lt] at hq1 hq2 hq3
      have hF0 : F₂ (p - q) = 0 := by
        by_contra hne
        have ⟨s1, s2, s3, s4⟩ := hF₂_supp (p - q) hne
        simp only [Prod.fst_sub, Prod.snd_sub] at s1 s2 s3 s4
        exact hbad ⟨by linarith, by linarith, by linarith, by dsimp [c, δ₂] at s4 ⊢; linarith⟩
      simp [hF0]
  have hF₃_symm : Variational.IsSymmetric3 F₃ := by
    constructor <;> intro x y z
    · rw [hF₃_eq_q, hF₃_eq_q]
      have h1 := (MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ)
          (volume : Measure ℝ) (volume : Measure ℝ)).symm
      have h2 := ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id (volume : Measure ℝ)))
      have h3 := MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ)
          (volume : Measure ℝ) (volume : Measure ℝ)
      let e2 : ((ℝ × ℝ) × ℝ) ≃ᵐ ((ℝ × ℝ) × ℝ) :=
        MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ)
      have h2e : MeasurePreserving e2 ((volume.prod volume).prod volume)
          ((volume.prod volume).prod volume) := h2
      have hstep1 := h3.integral_comp' (g := fun q : ℝ × ℝ × ℝ => K₃ q * F₂ ((x, y, z) - q))
      have hstep2 := h2e.integral_comp' (g := fun p : (ℝ × ℝ) × ℝ =>
        K₃ (p.1.1, p.1.2, p.2) * F₂ ((x, y, z) - (p.1.1, p.1.2, p.2)))
      have hstep3 := h1.integral_comp' (g := fun p : (ℝ × ℝ) × ℝ =>
        K₃ (p.1.2, p.1.1, p.2) * F₂ ((x, y, z) - (p.1.2, p.1.1, p.2)))
      calc ∫ q : ℝ × ℝ × ℝ, K₃ q * F₂ ((y, x, z) - q)
          = ∫ q : ℝ × ℝ × ℝ, K₃ (q.2.1, q.1, q.2.2) * F₂ ((x, y, z) - (q.2.1, q.1, q.2.2)) := by
              congr 1; ext ⟨a, b, d⟩; dsimp [K₃]; rw [hF₂_symm.1 (y - a) (x - b) (z - d)]; ring
        _ = ∫ p : (ℝ × ℝ) × ℝ, K₃ (p.1.2, p.1.1, p.2) * F₂ ((x, y, z) - (p.1.2, p.1.1, p.2)) := by
              exact hstep3
        _ = ∫ p : (ℝ × ℝ) × ℝ, K₃ (p.1.1, p.1.2, p.2) * F₂ ((x, y, z) - (p.1.1, p.1.2, p.2)) := by
              have he2 : ∀ p : (ℝ × ℝ) × ℝ, e2 p = ((p.1.2, p.1.1), p.2) := fun _ => rfl
              simp_rw [he2] at hstep2; exact hstep2
        _ = ∫ q : ℝ × ℝ × ℝ, K₃ q * F₂ ((x, y, z) - q) := by
              exact hstep1
    · rw [hF₃_eq_q, hF₃_eq_q]
      let e3 : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
        MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm
      have hmp : MeasurePreserving e3 (volume.prod (volume.prod volume))
          (volume.prod (volume.prod volume)) :=
        (MeasurePreserving.id (volume : Measure ℝ)).prod
          (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
      have hstep := hmp.integral_comp' (g := fun q : ℝ × ℝ × ℝ => K₃ q * F₂ ((x, y, z) - q))
      have he3 : ∀ q : ℝ × ℝ × ℝ, e3 q = (q.1, q.2.2, q.2.1) := fun _ => rfl
      simp_rw [he3] at hstep
      change ∫ q : ℝ × ℝ × ℝ, K₃ q * F₂ ((x, z, y) - q) ∂(volume.prod (volume.prod volume)) =
        ∫ q : ℝ × ℝ × ℝ, K₃ q * F₂ ((x, y, z) - q) ∂(volume.prod (volume.prod volume))
      rw [← hstep]
      congr 1; ext ⟨a, b, d⟩; dsimp [K₃]; rw [hF₂_symm.2 (x - a) (y - d) (z - b)]; ring
  have hK₃_int : Integrable K₃ volume := hK₃_cd.continuous.integrable_of_hasCompactSupport hK₃_cs
  have hK₂_int : Integrable K₂ volume := hK₂_cont.integrable_of_hasCompactSupport hK₂_cs
  have hM₃_eq : ∀ x y : ℝ, (∫ z : ℝ, F₃ (x, y, z)) =
      ∫ q : ℝ × ℝ, K₂ q * M₂ ((x, y) - q) := by
    intro x y
    have hswap : Integrable (fun p : ℝ × (ℝ × ℝ × ℝ) => K₃ p.2 * F₂ ((x, y, p.1) - p.2))
        (volume.prod volume) := by
      have hm : Measurable (fun p : ℝ × (ℝ × ℝ × ℝ) => K₃ p.2 * F₂ ((x, y, p.1) - p.2)) :=
        (hK₃_cd.continuous.measurable.comp measurable_snd).mul
          (hF₂_meas.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).sub
            measurable_snd))
      have hdom : Integrable (fun p : ℝ × (ℝ × ℝ × ℝ) =>
          K₃ p.2 * (Set.Icc (0 : ℝ) 1).indicator (fun _ => CF) (p.1 - p.2.2.2))
          (volume.prod volume) := by
        have hdm : Measurable (fun p : ℝ × (ℝ × ℝ × ℝ) =>
            K₃ p.2 * (Set.Icc (0 : ℝ) 1).indicator (fun _ => CF) (p.1 - p.2.2.2)) :=
          (hK₃_cd.continuous.measurable.comp measurable_snd).mul
            ((measurable_const.indicator measurableSet_Icc).comp
              (measurable_fst.sub (measurable_snd.comp (measurable_snd.comp measurable_snd))))
        rw [integrable_prod_iff' hdm.aestronglyMeasurable]
        constructor
        · refine ae_of_all _ fun q =>
            (((integrable_indicator_iff measurableSet_Icc).mpr
              (integrableOn_const (C := CF) (hs := measure_Icc_lt_top.ne)
                (hC := enorm_ne_top))).comp_sub_right q.2.2).const_mul (K₃ q)
        · refine (hK₃_int.mul_const (∫ u : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ => CF) u)).congr
            (ae_of_all _ fun q => ?_)
          have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hF₂_bdd 0)
          have hpt : ∀ z : ℝ, ‖K₃ q * (Set.Icc (0 : ℝ) 1).indicator (fun _ => CF) (z - q.2.2)‖ =
              K₃ q * (Set.Icc (0 : ℝ) 1).indicator (fun _ => CF) (z - q.2.2) := by
            intro z; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK₃_nn q)]
            congr 1; exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hCF0) _)
          change K₃ q * _ = ∫ z : ℝ, ‖K₃ q * (Set.Icc (0 : ℝ) 1).indicator (fun _ => CF) (z - q.2.2)‖
          simp_rw [hpt, integral_const_mul, integral_sub_right_eq_self]
      refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨z, q⟩ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK₃_nn q)]
      refine mul_le_mul_of_nonneg_left ?_ (hK₃_nn q)
      by_cases hz : z - q.2.2 ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hz]; exact hF₂_bdd _
      · rw [Set.indicator_of_notMem hz]
        have h0 : F₂ ((x, y, z) - q) = 0 := by
          by_contra hne
          have ⟨s1, s2, s3, s4⟩ := hF₂_supp ((x, y, z) - q) hne
          simp only [Prod.fst_sub, Prod.snd_sub] at s1 s2 s3 s4
          exact hz ⟨by linarith, by linarith⟩
        simp [h0]
    simp_rw [hF₃_eq_q]
    rw [integral_integral_swap hswap]
    have hpull : (fun q : ℝ × ℝ × ℝ => ∫ z : ℝ, K₃ q * F₂ ((x, y, z) - q)) =
        fun q => (ρ q.1 * ρ q.2.1) * (ρ q.2.2 * M₂ (x - q.1, y - q.2.1)) := by
      ext ⟨a, b, d⟩; dsimp [K₃, M₂]
      have : (fun z : ℝ => (ρ a * (ρ b * ρ d)) * F₂ (x - a, y - b, z - d)) =
          fun z => (ρ a * (ρ b * ρ d)) * F₂ (x - a, y - b, z - d) := rfl
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun z => F₂ (x - a, y - b, z)) d]; ring
    rw [hpull]
    have hmp := (MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ)
      (volume : Measure ℝ) (volume : Measure ℝ)).symm
    have hstep := hmp.integral_comp' (g := fun p : (ℝ × ℝ) × ℝ =>
      (ρ p.1.1 * ρ p.1.2) * (ρ p.2 * M₂ (x - p.1.1, y - p.1.2)))
    rw [show (∫ q : ℝ × ℝ × ℝ, (ρ q.1 * ρ q.2.1) * (ρ q.2.2 * M₂ (x - q.1, y - q.2.1))) =
        ∫ p : (ℝ × ℝ) × ℝ, (ρ p.1.1 * ρ p.1.2) * (ρ p.2 * M₂ (x - p.1.1, y - p.1.2)) from hstep]
    have : (fun p : (ℝ × ℝ) × ℝ =>
        (ρ p.1.1 * ρ p.1.2) * (ρ p.2 * M₂ (x - p.1.1, y - p.1.2))) =
        fun p => (K₂ p.1 * M₂ ((x, y) - p.1)) * ρ p.2 := by ext ⟨⟨a, b⟩, u⟩; dsimp [K₂]; ring
    rw [this]
    exact (integral_prod_mul (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))
      (f := fun p : ℝ × ℝ => K₂ p * M₂ ((x, y) - p)) (g := ρ)).trans
      (by rw [hρ_one, mul_one])
  have hF₃_vanish : ∀ x y : ℝ, (5 / 4) * R₀ - δ₂ / 2 ≤ x + y → ∫ z : ℝ, F₃ (x, y, z) = 0 := by
    intro x y hxy; rw [hM₃_eq]
    apply integral_eq_zero_of_ae; filter_upwards with q
    by_cases hq : r ≤ ‖q‖
    · simp [hK₂_rad q hq]
    · push Not at hq; rw [Prod.norm_def, max_lt_iff] at hq
      have hq1 : |q.1| < r := by simpa [Real.norm_eq_abs] using hq.1
      have hq2 : |q.2| < r := by simpa [Real.norm_eq_abs] using hq.2
      rw [abs_lt] at hq1 hq2
      have hgt : (5 / 4) * c + 2 * δ₂ < (x - q.1) + (y - q.2) := by dsimp [c, δ₂] at *; linarith
      simp [show M₂ ((x, y) - q) = 0 from hF₂_vanish (x - q.1) (y - q.2) hgt]
  have hF₃_bdd : ∀ p, |F₃ p| ≤ CF := fun p => by
    rw [hF₃_eq_q]
    calc |∫ q : ℝ × ℝ × ℝ, K₃ q * F₂ (p - q)|
        = ‖∫ q : ℝ × ℝ × ℝ, K₃ q * F₂ (p - q)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ q : ℝ × ℝ × ℝ, ‖K₃ q * F₂ (p - q)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q : ℝ × ℝ × ℝ, K₃ q * CF := by
          refine integral_mono ?_ (hK₃_int.mul_const CF) fun q => ?_
          · exact (hK₃_int.mul_const CF).mono'
              ((hK₃_cd.continuous.measurable.mul
                (hF₂_meas.comp (measurable_const.sub measurable_id))).norm.aestronglyMeasurable)
              (ae_of_all _ fun q => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
                  abs_mul, abs_of_nonneg (hK₃_nn q)]
                exact mul_le_mul_of_nonneg_left (hF₂_bdd _) (hK₃_nn q))
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK₃_nn q)]
            exact mul_le_mul_of_nonneg_left (hF₂_bdd _) (hK₃_nn q)
      _ = CF := by rw [integral_mul_const, hK₃_one, one_mul]
  have hF₃_cs : HasCompactSupport F₃ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
        IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) ?_
    intro p hp; have ⟨h1, h2, h3, h4⟩ := hF₃_supp p hp
    exact ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  let M₃ : ℝ × ℝ → ℝ := fun q => ∫ z : ℝ, F₃ (q.1, q.2, z)
  have hM₃_meas : Measurable M₃ := by
    have hm : Measurable (Function.uncurry fun (q : ℝ × ℝ) (z : ℝ) => F₃ (q.1, q.2, z)) :=
      hF₃_cd.continuous.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hM₃_bdd : ∀ q : ℝ × ℝ, |M₃ q| ≤ CM := fun ⟨x, y⟩ => by
    change |∫ z : ℝ, F₃ (x, y, z)| ≤ CM; rw [hM₃_eq]
    calc |∫ q : ℝ × ℝ, K₂ q * M₂ ((x, y) - q)|
        = ‖∫ q : ℝ × ℝ, K₂ q * M₂ ((x, y) - q)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ q : ℝ × ℝ, ‖K₂ q * M₂ ((x, y) - q)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q : ℝ × ℝ, K₂ q * CM := by
          refine integral_mono ?_ (hK₂_int.mul_const CM) fun q => ?_
          · exact (hK₂_int.mul_const CM).mono'
              ((hK₂_cont.measurable.mul
                (hM₂_meas.comp (measurable_const.sub measurable_id))).norm.aestronglyMeasurable)
              (ae_of_all _ fun q => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
                  abs_mul, abs_of_nonneg (hK₂_nn q)]
                exact mul_le_mul_of_nonneg_left (hM₂_bdd _) (hK₂_nn q))
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK₂_nn q)]
            exact mul_le_mul_of_nonneg_left (hM₂_bdd _) (hK₂_nn q)
      _ = CM := by rw [integral_mul_const, hK₂_one, one_mul]
  have hM₃_cs : HasCompactSupport M₃ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ?_
    intro ⟨x, y⟩ hxy; by_contra hbad; apply hxy
    change ∫ z : ℝ, F₃ (x, y, z) = 0
    apply integral_eq_zero_of_ae; filter_upwards with z
    by_contra hne; have ⟨h1, h2, h3, h4⟩ := hF₃_supp (x, y, z) hne
    exact hbad ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have ⟨_, hF₃_sq_int⟩ := integrable_of_bdd_compact hF₃_cd.continuous.measurable ⟨CF, hF₃_bdd⟩ hF₃_cs
  have ⟨_, hF_diff_sq⟩ := integrable_of_bdd_compact (hF₃_cd.continuous.measurable.sub hF₂_meas)
    ⟨CF + CF, fun p => (abs_sub _ _).trans (add_le_add (hF₃_bdd p) (hF₂_bdd p))⟩ (hF₃_cs.sub hF₂_cs)
  have ⟨_, hM₃_sq_int⟩ := integrable_of_bdd_compact hM₃_meas ⟨CM, hM₃_bdd⟩ hM₃_cs
  have ⟨_, hM_diff_sq⟩ := integrable_of_bdd_compact (hM₃_meas.sub hM₂_meas)
    ⟨CM + CM, fun q => (abs_sub _ _).trans (add_le_add (hM₃_bdd q) (hM₂_bdd q))⟩ (hM₃_cs.sub hM₂_cs)
  have hl2_F : ∫ p : ℝ × ℝ × ℝ, (F₃ p - F₂ p) ^ 2 ≤ ε_all := by
    have : (fun p => (F₃ p - F₂ p) ^ 2) = fun p => ((∫ q, K₃ q * F₂ (p - q)) - F₂ p) ^ 2 := by
      ext p; rw [hF₃_eq_q]
    rw [this]
    exact l2_conv_sub_le hF₂_meas ⟨CF, hF₂_bdd⟩ hF₂_cs hK₃_nn hK₃_cd.continuous hK₃_cs
      hK₃_one hε_all_pos.le hK₃_rad (fun q hq => h_trans_3 q (hq.trans_le hr_le_3))
  have hl2_M : ∫ q in T, (M₃ q - M₂ q) ^ 2 ≤ ε_all := by
    refine (setIntegral_le_integral hM_diff_sq (ae_of_all _ fun _ => sq_nonneg _)).trans ?_
    have : (fun q : ℝ × ℝ => (M₃ - M₂) q ^ 2) =
        fun q => ((∫ u : ℝ × ℝ, K₂ u * M₂ (q - u)) - M₂ q) ^ 2 := by
      ext ⟨x, y⟩; change ((∫ z : ℝ, F₃ (x, y, z)) - M₂ (x, y)) ^ 2 = _; rw [hM₃_eq]
    rw [this]
    exact l2_conv_sub_le hM₂_meas ⟨CM, hM₂_bdd⟩ hM₂_cs hK₂_nn hK₂_cont hK₂_cs
      hK₂_one hε_all_pos.le hK₂_rad (fun q hq => h_trans_2 q (hq.trans_le hr_le_2))
  have hI_diff : |(∫ p : ℝ × ℝ × ℝ, (F₃ p) ^ 2) - I₂| ≤ η_l2 :=
    l2_sq_diff_le rfl (integral_nonneg fun _ => sq_nonneg _) hη_l2_pos.le
      hF₃_sq_int hF₂_sq_int hF_diff_sq
      (hl2_F.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hl2_F.trans (min_le_left _ _))
  have hJ_diff : |(∫ q in T, (M₃ q) ^ 2) - J₂| ≤ η_l2 / 3 := by
    have hεJ : ∫ q in T, (M₃ q - M₂ q) ^ 2 ≤
        ((η_l2 / 3) / (Real.sqrt (6 * J₂ + 4) + 1)) ^ 2 := by
      have heq : (η_l2 / 3) / (Real.sqrt (6 * J₂ + 4) + 1) =
          η_l2 / (3 * (Real.sqrt (6 * J₂ + 4) + 1)) := by field_simp
      rw [heq]; exact hl2_M.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact l2_sq_diff_le rfl hJ₂_nn (by positivity)
      hM₃_sq_int.integrableOn hM₂_sq_int.integrableOn hM_diff_sq.integrableOn
      (hl2_M.trans ((min_le_right _ _).trans (min_le_right _ _))) hεJ
  have hJ₃_eq : (∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..(R - x), (M₃ (x, y)) ^ 2) =
      ∫ q in T, (M₃ q) ^ 2 :=
    integral_triangle_eq hR_pos.le (hM₃_meas.pow_const 2)
      ⟨CM ^ 2, fun q => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM₃_bdd q) 2⟩
  refine ⟨F₃, δ₂, hδ₂_pos, hδ₂_lt, hF₃_cd, hF₃_supp, hF₃_symm, hF₃_vanish, ?_, ?_⟩
  · have h1 := (abs_le.mp hI_diff).1
    have h2 : η_l2 ≤ I₂ / 2 := min_le_left _ _
    linarith
  · rw [show (∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..(R - x), (∫ z : ℝ, F₃ (x, y, z)) ^ 2) =
      ∫ q in T, (M₃ q) ^ 2 from hJ₃_eq]
    have h1 := (abs_le.mp hI_diff).2
    have h2 := (abs_le.mp hJ_diff).1
    have h3 : η_l2 ≤ (3 * J₂ - I₂) / 4 := min_le_right _ _
    linarith

end GEHPrimeGaps.Reduction
