/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GEHPrimeGaps.Sieve.Weights
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Fourier representations and modified zeta estimates (Polymath8b Lemma 4.1)

Provides the analytic ingredients for Polymath8b §4.0 Lemma 4.1:
1. For any smooth compactly supported `F : ℝ → ℝ`, the rescaled Fourier transform `fourierRep F`
   of `t ↦ exp t * F t` is continuous, rapidly decreasing (`O((1 + |ξ|)^{-A})` for every `A`),
   satisfies `(F t : ℂ) = ∫ ξ, exp(-t(1 + iξ)) * fourierRep F ξ` (and hence the `d^{-s}`
   representation for `F (logBase x d)`), differentiates under the integral sign, and obeys the
   bilinear integral identity
   `∫∫ ((1 + iξ)(1 + iξ') / (2 + iξ + iξ')) f(ξ) g(ξ') = ∫_0^∞ F'(t) G'(t) dt`.
2. The modified Riemann zeta function `modZeta M s = ζ(s) ∏_{p ∣ M} (1 - p^{-s})`, with:
   * Euler product `HasProd` for `1 < s.re` and `M ≠ 0`,
   * crude bounds `‖modZeta M s‖, ‖modZeta M s‖⁻¹ ≤ (riemannZeta s.re).re ≤ 1 + 1 / (s.re - 1)`,
   * uniform simple-pole asymptotic for `ζ(1 + (a + iξ) / log x)` on `|ξ| ≤ 2 * √(log x)`,
   * uniform finite-factor asymptotic for `∏_{p ∣ M} (1 - p^{-(1 + (a + iξ) / log x)})` whenever
     `log M ≤ C * (log x) ^ K` and `|ξ| ≤ 2 * √(log x)`.
-/

@[expose] public section

open Filter MeasureTheory Finset Real Complex
open scoped Topology FourierTransform SchwartzMap ContDiff

namespace GEHPrimeGaps.Sieve

/-! ### 1. Rescaled Fourier representation of smooth compactly supported functions -/

/-- The smooth function `t ↦ exp t * F t` viewed as a complex-valued function. -/
noncomputable def expMulC (F : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((Real.exp t * F t : ℝ) : ℂ)

/-- When `F` is smooth (`C^∞`) and compactly supported, `expMulC F` is a Schwartz function. -/
noncomputable def expSchwartz (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (expMulC F) from by
    exact (hcs.mul_left).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul hF))

@[simp]
lemma expSchwartz_apply (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) (t : ℝ) :
    expSchwartz F hF hcs t = expMulC F t := rfl

/-- Rescaled Fourier transform of `t ↦ exp t * F t` matching Polymath8b eq. (37):
`(F t : ℂ) = ∫ ξ : ℝ, exp (-t * (1 + i * ξ)) * fourierRep F ξ`. -/
noncomputable def fourierRep (F : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (𝓕 (expMulC F)) (-ξ / (2 * Real.pi))

lemma fourierRep_eq_schwartz (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) (ξ : ℝ) :
    fourierRep F ξ =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((𝓕 (expSchwartz F hF hcs) : 𝓢(ℝ, ℂ)) (-ξ / (2 * Real.pi))) := by
  unfold fourierRep
  rw [SchwartzMap.fourier_coe]
  rfl

lemma fourierRep_continuous {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) :
    Continuous (fourierRep F) := by
  have heq : fourierRep F = fun ξ =>
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((𝓕 (expSchwartz F hF hcs) : 𝓢(ℝ, ℂ)) (-ξ / (2 * Real.pi))) :=
    funext (fourierRep_eq_schwartz F hF hcs)
  rw [heq]
  exact continuous_const.mul ((𝓕 (expSchwartz F hF hcs)).continuous.comp (by fun_prop))

/-- Rapid decay of `fourierRep F`: for every `A : ℕ`, `‖fourierRep F ξ‖ ≤ C / (1 + |ξ|)^A`. -/
theorem fourierRep_decay {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, ‖fourierRep F ξ‖ ≤ C / (1 + |ξ|) ^ A := by
  set g : 𝓢(ℝ, ℂ) := 𝓕 (expSchwartz F hF hcs)
  obtain ⟨CA, hCA, hA⟩ := g.decay A 0
  obtain ⟨C00, hC00, h00⟩ := g.decay 0 0
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  set M : ℝ := (2 * Real.pi)⁻¹ * (2 * (2 * Real.pi)) ^ A * (C00 + CA)
  refine ⟨M, ?_, fun ξ => ?_⟩
  · have : 0 < C00 + CA := by linarith
    positivity
  · rw [fourierRep_eq_schwartz F hF hcs ξ, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hpi.le]
    set u : ℝ := -ξ / (2 * Real.pi)
    have hgu0 : ‖g u‖ ≤ C00 := by
      have := h00 u
      simpa using this
    have hguA : |u| ^ A * ‖g u‖ ≤ CA := by
      have := hA u
      simpa [Real.norm_eq_abs] using this
    have h1u : (1 + |u|) ^ A ≤ 2 ^ A * (1 + |u| ^ A) := by
      have hmax : 1 + |u| ≤ 2 * max 1 |u| := by
        linarith [le_max_left (1 : ℝ) |u|, le_max_right (1 : ℝ) |u|]
      calc (1 + |u|) ^ A ≤ (2 * max 1 |u|) ^ A :=
            pow_le_pow_left₀ (by positivity) hmax A
        _ = 2 ^ A * (max 1 |u|) ^ A := mul_pow _ _ _
        _ ≤ 2 ^ A * (1 + |u| ^ A) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total (1 : ℝ) |u| with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (abs_nonneg u) A]
    have h1u_bound : (1 + |u|) ^ A * ‖g u‖ ≤ 2 ^ A * (C00 + CA) := by
      calc (1 + |u|) ^ A * ‖g u‖
          ≤ 2 ^ A * (1 + |u| ^ A) * ‖g u‖ :=
            mul_le_mul_of_nonneg_right h1u (norm_nonneg _)
        _ = 2 ^ A * (‖g u‖ + |u| ^ A * ‖g u‖) := by ring
        _ ≤ 2 ^ A * (C00 + CA) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hgu0 hguA) (by positivity)
    have hxi_le : 1 + |ξ| ≤ (2 * Real.pi) * (1 + |u|) := by
      have hu_abs : |u| = |ξ| / (2 * Real.pi) := by
        simp only [u, abs_div, abs_neg, abs_of_pos hpi]
      rw [hu_abs, mul_add, mul_one, mul_div_cancel₀ _ hpi.ne']
      linarith
    have hpow_le : (1 + |ξ|) ^ A ≤ (2 * Real.pi) ^ A * (1 + |u|) ^ A := by
      calc (1 + |ξ|) ^ A ≤ ((2 * Real.pi) * (1 + |u|)) ^ A :=
            pow_le_pow_left₀ (by positivity) hxi_le A
        _ = (2 * Real.pi) ^ A * (1 + |u|) ^ A := mul_pow _ _ _
    have hdenom_pos : 0 < (1 + |ξ|) ^ A := by positivity
    rw [le_div_iff₀ hdenom_pos]
    calc (2 * Real.pi)⁻¹ * ‖g u‖ * (1 + |ξ|) ^ A
        ≤ (2 * Real.pi)⁻¹ * ‖g u‖ * ((2 * Real.pi) ^ A * (1 + |u|) ^ A) := by
          refine mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ A * ((1 + |u|) ^ A * ‖g u‖) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ A * (2 ^ A * (C00 + CA)) := by
          refine mul_le_mul_of_nonneg_left h1u_bound (by positivity)
      _ = M := by simp only [M, mul_pow]; ring

/-- For any `m : ℕ`, `ξ ↦ (1 + |ξ|)^m * ‖fourierRep F ξ‖` is integrable on `ℝ`. -/
theorem fourierRep_pow_norm_integrable {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) (m : ℕ) :
    Integrable (fun ξ : ℝ => (1 + |ξ|) ^ m * ‖fourierRep F ξ‖) := by
  obtain ⟨C, hC, hdec⟩ := fourierRep_decay hF hcs (m + 2)
  have hdom : Integrable (fun ξ : ℝ => 2 * C * (1 + ξ ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (2 * C)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact ((continuous_const.add continuous_abs).pow m).mul
      (fourierRep_continuous hF hcs).norm |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have h1 : 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := by
      have : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
      nlinarith [abs_nonneg ξ]
    calc (1 + |ξ|) ^ m * ‖fourierRep F ξ‖
        ≤ (1 + |ξ|) ^ m * (C / (1 + |ξ|) ^ (m + 2)) :=
          mul_le_mul_of_nonneg_left (hdec ξ) (by positivity)
      _ = C / (1 + |ξ|) ^ 2 := by
          rw [pow_add]
          have hm : (1 + |ξ|) ^ m ≠ 0 := by positivity
          field_simp
      _ ≤ C / (1 + ξ ^ 2) := by
          exact div_le_div_of_nonneg_left hC.le (by positivity) h1
      _ ≤ 2 * C * (1 + ξ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]
          have : 0 ≤ (1 + ξ ^ 2)⁻¹ := by positivity
          nlinarith

theorem fourierRep_integrable {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) :
    Integrable (fourierRep F) := by
  have h := fourierRep_pow_norm_integrable hF hcs 0
  refine h.mono' (fourierRep_continuous hF hcs).aestronglyMeasurable ?_
  filter_upwards with ξ
  simp

theorem fourierRep_mul_one_add_integrable {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) :
    Integrable (fun ξ : ℝ => (1 + Complex.I * ξ) * fourierRep F ξ) := by
  have h := fourierRep_pow_norm_integrable hF hcs 1
  refine h.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul
      (fourierRep_continuous hF hcs)).aestronglyMeasurable
  · rw [norm_mul]
    have hnorm : ‖(1 : ℂ) + Complex.I * (ξ : ℂ)‖ ≤ 1 + |ξ| := by
      calc ‖(1 : ℂ) + Complex.I * (ξ : ℂ)‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (ξ : ℂ)‖ := norm_add_le _ _
        _ = 1 + |ξ| := by simp [Complex.norm_real]
    simpa [pow_one] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

/-- Exact Fourier inversion formula (Polymath8b eq. (37)):
for all `t : ℝ`, `(F t : ℂ) = ∫ ξ : ℝ, exp (-t * (1 + i * ξ)) * fourierRep F ξ`. -/
theorem fourierRep_eq {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) (t : ℝ) :
    (F t : ℂ) =
      ∫ ξ : ℝ, Complex.exp (-(t : ℂ) * (1 + Complex.I * ξ)) * fourierRep F ξ := by
  set h : 𝓢(ℝ, ℂ) := expSchwartz F hF hcs
  have hinv : (𝓕⁻ (𝓕 h) : 𝓢(ℝ, ℂ)) t = h t := by
    simp [FourierPair.fourierInv_fourier_eq]
  have hinv_eq : (h t) = ∫ u : ℝ, Complex.exp (2 * Real.pi * Complex.I * t * u) * (𝓕 h) u := by
    rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [smul_eq_mul, SchwartzMap.fourier_coe]
    congr 2
    have hinner : inner ℝ u t = t * u := by simp [mul_comm]
    rw [hinner]
    push_cast
    ring
  have hcov : ∫ u : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ)) * (𝓕 h) u =
      ∫ ξ : ℝ, Complex.exp (-(t : ℂ) * Complex.I * (ξ : ℂ)) * fourierRep F ξ := by
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ)) * (𝓕 h) u)
      (-(2 * Real.pi)⁻¹)
    simp only [abs_neg, abs_inv, abs_of_pos Real.two_pi_pos, inv_inv, Complex.real_smul] at h1
    have h2' : ∫ u : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ)) * (𝓕 h) u =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((-(2 * Real.pi)⁻¹ * ξ : ℝ) : ℂ)) *
            (𝓕 h) (-(2 * Real.pi)⁻¹ * ξ) := by
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'), one_mul]
    rw [h2', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have harg : (-(2 * Real.pi)⁻¹ * ξ : ℝ) = -ξ / (2 * Real.pi) := by ring
    have hexp : (2 * Real.pi * Complex.I * (t : ℂ) * ((-(2 * Real.pi)⁻¹ * ξ : ℝ) : ℂ)) =
        -(t : ℂ) * Complex.I * (ξ : ℂ) := by
      push_cast
      field_simp [hpi_ne]
    rw [hexp, harg, fourierRep_eq_schwartz F hF hcs ξ]
    push_cast
    ring
  have hmul : Complex.exp (-(t : ℂ)) * h t = (F t : ℂ) := by
    simp only [h, expSchwartz_apply, expMulC, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [← hmul, hinv_eq, hcov, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Logarithmic-coordinate Fourier representation: for `x > 1` and `d ≥ 1`,
`(F (logBase x d) : ℂ) = ∫ ξ : ℝ, (d : ℂ) ^ (-(1 + i * ξ) / log x) * fourierRep F ξ`. -/
theorem fourierRep_logBase {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F)
    {x : ℝ} (hx : 1 < x) {d : ℕ} (hd : 1 ≤ d) :
    (F (logBase x d) : ℂ) =
      ∫ ξ : ℝ, (d : ℂ) ^ (-(1 + Complex.I * ξ) / (Real.log x : ℂ)) * fourierRep F ξ := by
  rw [fourierRep_eq hF hcs (logBase x d)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  congr 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  symm
  rw [Complex.cpow_def_of_ne_zero hd_ne]
  congr 1
  have hlog : Complex.log (d : ℂ) = (Real.log (d : ℝ) : ℂ) := by
    exact (Complex.ofReal_log hd_pos.le).symm
  rw [hlog]
  unfold logBase
  push_cast
  ring

/-- Differentiation under the integral sign for `fourierRep`:
`(deriv F t : ℂ) = - ∫ ξ : ℝ, (1 + i * ξ) * exp (-t * (1 + i * ξ)) * fourierRep F ξ`. -/
theorem fourierRep_deriv {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hcs : HasCompactSupport F) (t : ℝ) :
    ((deriv F t : ℝ) : ℂ) =
      - ∫ ξ : ℝ, (1 + Complex.I * ξ) *
          Complex.exp (-(t : ℂ) * (1 + Complex.I * ξ)) * fourierRep F ξ := by
  let g : ℝ → ℝ → ℂ := fun u ξ => Complex.exp (-(u : ℂ) * (1 + Complex.I * ξ)) * fourierRep F ξ
  let g' : ℝ → ℝ → ℂ := fun u ξ =>
    -(1 + Complex.I * ξ) * Complex.exp (-(u : ℂ) * (1 + Complex.I * ξ)) * fourierRep F ξ
  let bound : ℝ → ℝ := fun ξ => Real.exp (1 - t) * ‖(1 + Complex.I * ξ) * fourierRep F ξ‖
  have hg_int : ∀ u : ℝ, Integrable (g u) := fun u => by
    refine ((fourierRep_integrable hF hcs).norm.const_mul (Real.exp (-u))).mono' ?_
      (Filter.Eventually.of_forall fun ξ => ?_)
    · exact ((Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.add
          (continuous_const.mul Complex.continuous_ofReal)))).mul
        (fourierRep_continuous hF hcs)).aestronglyMeasurable
    · simp only [g, norm_mul, Complex.norm_exp]
      have hre : (-(u : ℂ) * (1 + Complex.I * (ξ : ℂ))).re = -u := by
        simp [mul_add]
      rw [hre]
  have hg'_meas : AEStronglyMeasurable (g' t) volume := by
    exact (((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg.mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))))).mul
      (fourierRep_continuous hF hcs)).aestronglyMeasurable
  have hbound_int : Integrable bound :=
    (fourierRep_mul_one_add_integrable hF hcs).norm.const_mul (Real.exp (1 - t))
  have hbound_le : ∀ᵐ ξ ∂volume, ∀ u ∈ Metric.ball t 1, ‖g' u ξ‖ ≤ bound ξ := by
    filter_upwards with ξ u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have htu : -u ≤ 1 - t := by linarith [abs_lt.mp hu]
    simp only [g', bound, norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-(u : ℂ) * (1 + Complex.I * (ξ : ℂ))).re = -u := by simp [mul_add]
    rw [hre]
    calc ‖(1 : ℂ) + Complex.I * (ξ : ℂ)‖ * Real.exp (-u) * ‖fourierRep F ξ‖
        = Real.exp (-u) * (‖(1 : ℂ) + Complex.I * (ξ : ℂ)‖ * ‖fourierRep F ξ‖) := by ring
      _ ≤ Real.exp (1 - t) * (‖(1 : ℂ) + Complex.I * (ξ : ℂ)‖ * ‖fourierRep F ξ‖) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htu) (by positivity)
  have hderiv_pt : ∀ᵐ ξ ∂volume, ∀ u ∈ Metric.ball t 1, HasDerivAt (fun v => g v ξ) (g' u ξ) u := by
    filter_upwards with ξ u _
    have hlin : HasDerivAt (fun v : ℝ => -(v : ℂ) * (1 + Complex.I * (ξ : ℂ)))
        (-(1 + Complex.I * (ξ : ℂ))) u := by
      have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.neg.mul_const (1 + Complex.I * (ξ : ℂ)))
    have hexp := hlin.cexp
    simpa [g, g', mul_assoc, mul_left_comm, mul_comm] using hexp.mul_const (fourierRep F ξ)
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun u => (hg_int u).aestronglyMeasurable)
    (hg_int t) hg'_meas hbound_le hbound_int hderiv_pt
  have hF_diff : DifferentiableAt ℝ F t :=
    (hF.differentiable (by simp)).differentiableAt
  have hF_deriv := (Complex.ofRealCLM.hasFDerivAt (x := F t)).comp_hasDerivAt t hF_diff.hasDerivAt
  have hfun_eq : (Complex.ofRealCLM ∘ F) = fun u => ∫ ξ : ℝ, g u ξ :=
    funext (fourierRep_eq hF hcs)
  rw [hfun_eq] at hF_deriv
  have heq : ((deriv F t : ℝ) : ℂ) = ∫ ξ : ℝ, g' t ξ := hF_deriv.unique hhd.2
  rw [heq]
  simp only [g', neg_mul, integral_neg]

private lemma integral_exp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = z⁻¹ := by
  have hz_ne : z ≠ 0 := by intro h; simp [h] at hz
  let H : ℝ → ℂ := fun t => -z⁻¹ * Complex.exp (-z * (t : ℂ))
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -z * (u : ℂ)) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    have h2 := h1.cexp.const_mul (-z⁻¹)
    have hmul : -z⁻¹ * (Complex.exp (-z * (t : ℂ)) * -z) = Complex.exp (-z * (t : ℂ)) := by
      have : -z⁻¹ * -z = 1 := by simp [hz_ne]
      calc -z⁻¹ * (Complex.exp (-z * (t : ℂ)) * -z)
          = (-z⁻¹ * -z) * Complex.exp (-z * (t : ℂ)) := by ring
        _ = Complex.exp (-z * (t : ℂ)) := by rw [this, one_mul]
    exact hmul ▸ h2
  have htend : Tendsto H atTop (𝓝 0) := by
    have hnorm : Tendsto (fun t : ℝ => ‖H t‖) atTop (𝓝 0) := by
      have heq : (fun t : ℝ => ‖H t‖) = fun t : ℝ => ‖z⁻¹‖ * Real.exp (-z.re * t) := by
        ext t
        simp [H, Complex.norm_exp]
      rw [heq]
      have hre : Tendsto (fun t : ℝ => -z.re * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz)
      simpa using (Real.tendsto_exp_atBot.comp hre).const_mul ‖z⁻¹‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hcont : ContinuousWithinAt H (Set.Ici 0) 0 := by
    have : Continuous H := by
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    exact this.continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    have hr : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0
    refine hr.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · simp [Complex.norm_exp]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simpa [H] using hftc

/-- Bilinear Fourier identity (Polymath8b Lemma 4.1):
`∫ ξ, ∫ ξ', ((1 + iξ)(1 + iξ') / (2 + iξ + iξ')) * f(ξ) * g(ξ') = ∫_0^∞ F'(t) G'(t) dt`. -/
theorem fourierRep_bilin_integral {F G : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hFcs : HasCompactSupport F)
    (hG : ContDiff ℝ ∞ G) (hGcs : HasCompactSupport G) :
    ∫ ξ : ℝ, ∫ ξ' : ℝ,
      ((1 + Complex.I * ξ) * (1 + Complex.I * ξ') / (2 + Complex.I * ξ + Complex.I * ξ')) *
        fourierRep F ξ * fourierRep G ξ' =
    ((∫ t in Set.Ioi (0 : ℝ), deriv F t * deriv G t : ℝ) : ℂ) := by
  let a : ℝ → ℂ := fun ξ => (1 + Complex.I * ξ) * fourierRep F ξ
  let b : ℝ → ℂ := fun ξ' => (1 + Complex.I * ξ') * fourierRep G ξ'
  let ea : ℝ → ℝ → ℂ := fun t ξ => Complex.exp (-(t : ℂ) * (1 + Complex.I * ξ)) * a ξ
  let eb : ℝ → ℝ → ℂ := fun t ξ' => Complex.exp (-(t : ℂ) * (1 + Complex.I * ξ')) * b ξ'
  have ha_int : Integrable a := fourierRep_mul_one_add_integrable hF hFcs
  have hb_int : Integrable b := fourierRep_mul_one_add_integrable hG hGcs
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hprod_int : Integrable
      (fun p : ℝ × (ℝ × ℝ) => ea p.1 p.2.1 * eb p.1 p.2.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.prod volume)) := by
    have hdom : Integrable
        (fun p : ℝ × (ℝ × ℝ) => Real.exp (-2 * p.1) * (‖a p.2.1‖ * ‖b p.2.2‖))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.prod volume)) :=
      hexp_int.mul_prod (ha_int.norm.mul_prod hb_int.norm)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hcont_ea : Continuous (fun p : ℝ × (ℝ × ℝ) => ea p.1 p.2.1) := by
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_fst).neg.mul
            (continuous_const.add (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)))))).mul
          ((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)))).mul
            ((fourierRep_continuous hF hFcs).comp (continuous_fst.comp continuous_snd)))
      have hcont_eb : Continuous (fun p : ℝ × (ℝ × ℝ) => eb p.1 p.2.2) := by
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_fst).neg.mul
            (continuous_const.add (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)))))).mul
          ((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)))).mul
            ((fourierRep_continuous hG hGcs).comp (continuous_snd.comp continuous_snd)))
      exact (hcont_ea.mul hcont_eb).aestronglyMeasurable
    · simp only [ea, eb, norm_mul, Complex.norm_exp]
      have hr1 : (-(p.1 : ℂ) * (1 + Complex.I * (p.2.1 : ℂ))).re = -p.1 := by simp [mul_add]
      have hr2 : (-(p.1 : ℂ) * (1 + Complex.I * (p.2.2 : ℂ))).re = -p.1 := by simp [mul_add]
      rw [hr1, hr2]
      calc Real.exp (-p.1) * ‖a p.2.1‖ * (Real.exp (-p.1) * ‖b p.2.2‖)
          = (Real.exp (-p.1) * Real.exp (-p.1)) * (‖a p.2.1‖ * ‖b p.2.2‖) := by ring
        _ = Real.exp (-2 * p.1) * (‖a p.2.1‖ * ‖b p.2.2‖) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-2 * p.1) * (‖a p.2.1‖ * ‖b p.2.2‖) := le_rfl
  have hlhs : ∫ ξ : ℝ, ∫ ξ' : ℝ,
        ((1 + Complex.I * ξ) * (1 + Complex.I * ξ') / (2 + Complex.I * ξ + Complex.I * ξ')) *
          fourierRep F ξ * fourierRep G ξ' =
      ∫ p : ℝ × ℝ, ∫ t in Set.Ioi (0 : ℝ), ea t p.1 * eb t p.2 := by
    have hstep1 : ∫ ξ : ℝ, ∫ ξ' : ℝ,
          ((1 + Complex.I * ξ) * (1 + Complex.I * ξ') / (2 + Complex.I * ξ + Complex.I * ξ')) *
            fourierRep F ξ * fourierRep G ξ' =
        ∫ p : ℝ × ℝ, (2 + Complex.I * p.1 + Complex.I * p.2)⁻¹ * (a p.1 * b p.2) := by
      have hint_ab : Integrable (fun p : ℝ × ℝ =>
          (2 + Complex.I * p.1 + Complex.I * p.2)⁻¹ * (a p.1 * b p.2)) := by
        refine (ha_int.norm.mul_prod hb_int.norm).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
        · have hne : ∀ q : ℝ × ℝ, (2 : ℂ) + Complex.I * q.1 + Complex.I * q.2 ≠ 0 := by
            intro q h
            have := congrArg Complex.re h
            simp at this
          exact (((continuous_const.add (continuous_const.mul
              (Complex.continuous_ofReal.comp continuous_fst))).add
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).inv₀ hne |>.mul
            (((continuous_const.add (continuous_const.mul
              (Complex.continuous_ofReal.comp continuous_fst))).mul
              ((fourierRep_continuous hF hFcs).comp continuous_fst)).mul
              ((continuous_const.add (continuous_const.mul
                (Complex.continuous_ofReal.comp continuous_snd))).mul
                ((fourierRep_continuous hG hGcs).comp continuous_snd)))).aestronglyMeasurable
        · rw [norm_mul, norm_inv, norm_mul]
          have hre2 : (2 : ℝ) ≤ ‖(2 : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ := by
            have := Complex.abs_re_le_norm ((2 : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ))
            simpa using this
          have hinv : ‖(2 : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith)
          simpa using mul_le_mul_of_nonneg_right hinv (by positivity)
      rw [show (∫ p : ℝ × ℝ, (2 + Complex.I * p.1 + Complex.I * p.2)⁻¹ * (a p.1 * b p.2)) =
          ∫ p : ℝ × ℝ, (2 + Complex.I * p.1 + Complex.I * p.2)⁻¹ * (a p.1 * b p.2)
            ∂(volume.prod volume) from rfl, integral_prod _ hint_ab]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' => ?_)
      dsimp only [a, b]
      rw [div_eq_mul_inv]
      ring
    rw [hstep1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hz : 0 < ((2 : ℂ) + Complex.I * p.1 + Complex.I * p.2).re := by simp
    rw [← integral_exp_neg_mul_Ioi hz, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [ea, eb]
    have : Complex.exp (-((2 : ℂ) + Complex.I * (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (t : ℂ)) =
        Complex.exp (-(t : ℂ) * (1 + Complex.I * (p.1 : ℂ))) *
        Complex.exp (-(t : ℂ) * (1 + Complex.I * (p.2 : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [this]
    ring
  rw [hlhs,
      show (∫ p : ℝ × ℝ, ∫ t in Set.Ioi (0 : ℝ), ea t p.1 * eb t p.2) =
        ∫ p : ℝ × ℝ, ∫ t : ℝ, (fun q : ℝ × (ℝ × ℝ) => ea q.1 q.2.1 * eb q.1 q.2.2) (t, p)
          ∂(volume.restrict (Set.Ioi (0 : ℝ))) ∂(volume.prod volume) from rfl,
      ← integral_prod_symm (fun q : ℝ × (ℝ × ℝ) => ea q.1 q.2.1 * eb q.1 q.2.2) hprod_int,
      integral_prod (fun q : ℝ × (ℝ × ℝ) => ea q.1 q.2.1 * eb q.1 q.2.2) hprod_int]
  have hrhs : ((∫ t in Set.Ioi (0 : ℝ), deriv F t * deriv G t : ℝ) : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), (((deriv F t : ℝ) : ℂ) * ((deriv G t : ℝ) : ℂ)) := by
    have h1 : ∫ t in Set.Ioi (0 : ℝ), (((deriv F t * deriv G t : ℝ)) : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ), deriv F t * deriv G t : ℝ) : ℂ) :=
      integral_ofReal
    rw [← h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => Complex.ofReal_mul _ _)
  rw [hrhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [fourierRep_deriv hF hFcs t, fourierRep_deriv hG hGcs t, neg_mul_neg]
  have heq_f : ∫ ξ : ℝ, (1 + Complex.I * ξ) *
        Complex.exp (-(t : ℂ) * (1 + Complex.I * ξ)) * fourierRep F ξ = ∫ ξ : ℝ, ea t ξ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only [ea, a]; ring)
  have heq_g : ∫ ξ' : ℝ, (1 + Complex.I * ξ') *
        Complex.exp (-(t : ℂ) * (1 + Complex.I * ξ')) * fourierRep G ξ' = ∫ ξ' : ℝ, eb t ξ' :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ' => by dsimp only [eb, b]; ring)
  rw [heq_f, heq_g, ← integral_prod_mul]

/-! ### 2. Modified Riemann zeta function and estimates -/

/-- The modified Riemann zeta function `ζ_M(s) = ζ(s) ∏_{p ∣ M} (1 - p^{-s})`. -/
noncomputable def modZeta (M : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-s))

/-- Elementary bound `∑_{n=1}^N n^{-(1+δ)} ≤ 1 + 1/δ` for `δ > 0`, giving
`(riemannZeta (1 + δ)).re ≤ 1 + 1/δ`. -/
theorem riemannZeta_re_le_one_add_inv {δ : ℝ} (hδ : 0 < δ) :
    (riemannZeta ((1 + δ : ℝ) : ℂ)).re ≤ 1 + 1 / δ := by
  have hs : 1 < ((1 + δ : ℝ) : ℂ).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(1 + δ)))) := by
    have := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)).comp_injective
      Nat.succ_injective
    refine this.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
    push_cast; rfl
  have hre_eq : (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ ((1 + δ : ℝ) : ℂ)).re =
      ∑' n : ℕ, (n + 1 : ℝ) ^ (-(1 + δ)) := by
    have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ ((1 + δ : ℝ) : ℂ) =
        (((n + 1 : ℝ) ^ (-(1 + δ)) : ℝ) : ℂ) := by
      intro n
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      rw [one_div, ← Complex.cpow_neg, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_neg, Complex.ofReal_cpow hpos.le]
    simp_rw [hterm]
    exact Complex.re_tsum (Complex.summable_ofReal.mpr hsum) |>.trans (by simp)
  rw [hre_eq]
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  have hstep : ∀ n : ℕ, 1 ≤ n →
      (n + 1 : ℝ) ^ (-(1 + δ)) ≤ ((n : ℝ) ^ (-δ) - (n + 1 : ℝ) ^ (-δ)) / δ := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h0_notin : (0 : ℝ) ∉ Set.uIcc (n : ℝ) (n + 1 : ℝ) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro h; linarith [h.1]
    have hint_eq : ∫ t in (n : ℝ)..(n + 1 : ℝ), t ^ (-(1 + δ)) =
        ((n : ℝ) ^ (-δ) - (n + 1 : ℝ) ^ (-δ)) / δ := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0_notin⟩)]
      have he : -(1 + δ) + 1 = -δ := by ring
      rw [he]
      field_simp [hδ.ne']
      ring
    rw [← hint_eq]
    have hconst : ∫ _t in (n : ℝ)..(n + 1 : ℝ), (n + 1 : ℝ) ^ (-(1 + δ)) =
        (n + 1 : ℝ) ^ (-(1 + δ)) := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ ?_
    · exact ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by linarith)]
        intro t ht
        exact ContinuousAt.continuousWithinAt
          (Real.continuousAt_rpow_const t (-(1 + δ)) (Or.inl (by linarith [ht.1]))))
    · intro t ht
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
  cases N with
  | zero => simp; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : ((0 : ℕ) + 1 : ℝ) ^ (-(1 + δ)) = 1 := by simp
    rw [h0]
    have htail : ∑ n ∈ Finset.range m, ((n + 1 : ℕ) + 1 : ℝ) ^ (-(1 + δ)) ≤ 1 / δ := by
      calc ∑ n ∈ Finset.range m, ((n + 1 : ℕ) + 1 : ℝ) ^ (-(1 + δ))
          ≤ ∑ n ∈ Finset.range m,
              (((n + 1 : ℝ) ^ (-δ) - ((n + 1 : ℕ) + 1 : ℝ) ^ (-δ)) / δ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have := hstep (n + 1) (Nat.succ_pos n)
            push_cast at this ⊢
            exact this
        _ = (∑ n ∈ Finset.range m, ((n + 1 : ℝ) ^ (-δ) - (n + 2 : ℝ) ^ (-δ))) / δ := by
            rw [← Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun n _ => by push_cast; ring
        _ = ((1 : ℝ) ^ (-δ) - (m + 1 : ℝ) ^ (-δ)) / δ := by
            congr 1
            induction m with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast
              ring
        _ ≤ 1 / δ := by
            rw [Real.one_rpow]
            exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ m + 1) (-δ)]) hδ.le
    linarith

lemma riemannZeta_real_pos {σ : ℝ} (hσ : 1 < σ) :
    0 < (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hsum : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-σ)) := by
    have := (Real.summable_nat_rpow_inv.mpr hσ).comp_injective Nat.succ_injective
    refine this.congr fun n => ?_
    simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (σ : ℂ) = (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro n
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [one_div, ← Complex.cpow_neg, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_neg, Complex.ofReal_cpow hpos.le]
  simp_rw [hterm]
  rw [Complex.re_tsum (Complex.summable_ofReal.mpr hsum)]
  simp only [Complex.ofReal_re]
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (by simpa using hsum.le_tsum 0 (fun n _ => by positivity))

lemma riemannZeta_real_eq_re {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta (σ : ℂ) = ((riemannZeta (σ : ℂ)).re : ℂ) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (σ : ℂ) = (((n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro n
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [one_div, ← Complex.cpow_neg, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_neg, Complex.ofReal_cpow hpos.le]
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-σ)) := by
    have := (Real.summable_nat_rpow_inv.mpr hσ).comp_injective Nat.succ_injective
    refine this.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
    push_cast; rfl
  rw [← Complex.ofReal_tsum]
  rw [Complex.ofReal_re]

private lemma norm_nat_cpow_neg (p : ℕ) (hp : 0 < p) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'), Complex.norm_exp,
      Real.rpow_def_of_pos hp_pos]
  congr 1
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log hp_pos.le).symm
  rw [hlog, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, mul_comm]

private lemma modZeta_real_hasProd {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => (1 - (p.1 : ℝ) ^ (-s))⁻¹)
      (riemannZeta (s : ℂ)).re := by
  have hz := riemannZeta_eulerProduct_hasProd (s := (s : ℂ)) (by simpa using hs)
  have hreal_eq : ∀ p : Nat.Primes, (1 - (p.1 : ℂ) ^ (-(s : ℂ)))⁻¹ =
      (((1 - (p.1 : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) := by
    intro p
    have hpow : (p.1 : ℂ) ^ (-(s : ℂ)) = (((p.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
          Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (p.1 : ℝ))]
    rw [hpow]; push_cast; rfl
  refine (Complex.continuous_re.tendsto _ |>.comp hz).congr ?_
  intro S
  change (∏ p ∈ S, (1 - (p.1 : ℂ) ^ (-(s : ℂ)))⁻¹).re = ∏ p ∈ S, (1 - (p.1 : ℝ) ^ (-s))⁻¹
  simp_rw [hreal_eq, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Euler product representation of `modZeta M s` for `M ≠ 0` and `1 < s.re`. -/
theorem modZeta_hasProd {M : ℕ} (hM : M ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes =>
      if (p : ℕ) ∣ M then (1 : ℂ) else (1 - (p : ℂ) ^ (-s))⁻¹) (modZeta M s) := by
  have hz : HasProd (fun p : Nat.Primes => (1 - (p.1 : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
    riemannZeta_eulerProduct_hasProd hs
  let f : Nat.Primes → ℂ := fun p => if (p : ℕ) ∣ M then (1 - (p.1 : ℂ) ^ (-s)) else 1
  let S : Finset Nat.Primes := M.primeFactors.subtype Nat.Prime
  have hmem_S : ∀ p : Nat.Primes, p ∈ S ↔ (p : ℕ) ∣ M := by
    intro ⟨p, hp⟩
    exact (Finset.mem_subtype (s := M.primeFactors) (p := Nat.Prime) (a := ⟨p, hp⟩)).trans
      (by simp [Nat.mem_primeFactors, hp, hM])
  have hprod_S : ∏ p ∈ S, f p = ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-s)) := by
    symm
    refine Finset.prod_bij (fun p hp => (⟨p, Nat.prime_of_mem_primeFactors hp⟩ : Nat.Primes))
      (fun p hp => (hmem_S _).mpr (Nat.dvd_of_mem_primeFactors hp))
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun q hq => ⟨q.1, Nat.mem_primeFactors.mpr ⟨q.2, (hmem_S q).mp hq, hM⟩, rfl⟩)
      (fun p hp => by simp only [f, Nat.dvd_of_mem_primeFactors hp, ↓reduceIte])
  have hfin : HasProd f (∏ p ∈ S, f p) :=
    hasProd_prod_of_ne_finset_one fun p hp => by
      simp only [f, if_neg (mt (hmem_S p).mpr hp)]
  have hmul : HasProd (fun p : Nat.Primes => f p * (1 - (p.1 : ℂ) ^ (-s))⁻¹)
      ((∏ p ∈ S, f p) * riemannZeta s) := hfin.mul hz
  have hmul' : HasProd (fun p : Nat.Primes =>
      if (p : ℕ) ∣ M then (1 : ℂ) else (1 - (p.1 : ℂ) ^ (-s))⁻¹)
      ((∏ p ∈ S, f p) * riemannZeta s) := by
    refine hmul.congr_fun fun p => ?_
    simp only [f]
    by_cases hpM : (p : ℕ) ∣ M
    · rw [if_pos hpM, if_pos hpM]
      have hne : (1 : ℂ) - (p.1 : ℂ) ^ (-s) ≠ 0 := by
        intro h
        have hnorm := congrArg norm (sub_eq_zero.mp h).symm
        rw [norm_nat_cpow_neg p.1 p.2.pos s, norm_one] at hnorm
        have hlt : (p.1 : ℝ) ^ (-s.re) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
        linarith
      exact (mul_inv_cancel₀ hne).symm
    · rw [if_neg hpM, if_neg hpM, one_mul]
  rw [modZeta, mul_comm, ← hprod_S]
  exact hmul'

/-- Crude upper bound `‖modZeta M s‖ ≤ (riemannZeta s.re).re` for `1 < s.re`. -/
theorem norm_modZeta_le {M : ℕ} {s : ℂ} (hs : 1 < s.re) :
    ‖modZeta M s‖ ≤ (riemannZeta (s.re : ℂ)).re := by
  by_cases hM : M = 0
  · subst hM
    simp only [modZeta, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    have h1 := (riemannZeta_eulerProduct_hasProd hs).norm
    have h2 := modZeta_real_hasProd hs
    refine le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun S => ?_)
    dsimp only
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hr_lt1 : (p.1 : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    rw [norm_inv]
    refine inv_anti₀ (by linarith) ?_
    have hsub := norm_sub_norm_le (1 : ℂ) ((p.1 : ℂ) ^ (-s))
    rw [norm_one, norm_nat_cpow_neg p.1 p.2.pos s] at hsub
    exact hsub
  · have h1 := (modZeta_hasProd (M := M) hM hs).norm
    have h2 := modZeta_real_hasProd hs
    refine le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun S => ?_)
    dsimp only
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hr_pos : 0 < (p.1 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos hp_pos _
    have hr_lt1 : (p.1 : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    split_ifs
    · simp only [norm_one]
      exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
    · rw [norm_inv]
      refine inv_anti₀ (by linarith) ?_
      have hsub := norm_sub_norm_le (1 : ℂ) ((p.1 : ℂ) ^ (-s))
      rw [norm_one, norm_nat_cpow_neg p.1 p.2.pos s] at hsub
      exact hsub

private lemma inv_riemannZeta_le_norm_modZeta {M : ℕ} {s : ℂ} (hs : 1 < s.re) :
    ((riemannZeta (s.re : ℂ)).re)⁻¹ ≤ ‖modZeta M s‖ := by
  by_cases hM : M = 0
  · subst hM
    simp only [modZeta, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    have h1 := (riemannZeta_eulerProduct_hasProd hs).norm
    have h2 := modZeta_real_hasProd hs
    have hpos_zeta : 0 < (riemannZeta (s.re : ℂ)).re := riemannZeta_real_pos hs
    have h2_inv : Tendsto (fun S : Finset Nat.Primes =>
        (∏ p ∈ S, (1 - (p.1 : ℝ) ^ (-s.re))⁻¹)⁻¹) atTop (𝓝 ((riemannZeta (s.re : ℂ)).re)⁻¹) :=
      Filter.Tendsto.inv₀ h2 hpos_zeta.ne'
    refine le_of_tendsto_of_tendsto h2_inv h1 (Filter.Eventually.of_forall fun S => ?_)
    dsimp only
    rw [Finset.prod_inv_distrib, inv_inv, norm_prod]
    refine Finset.prod_le_prod₀ (fun p _ => ?_) fun p _ => ?_
    · have hr_lt1 : (p.1 : ℝ) ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
      linarith
    · have hr_pos : 0 < (p.1 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
      have hr_lt1 : (p.1 : ℝ) ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
      rw [norm_inv]
      have htri : ‖(1 : ℂ) - (p.1 : ℂ) ^ (-s)‖ ≤ 1 + (p.1 : ℝ) ^ (-s.re) := by
        calc ‖(1 : ℂ) - (p.1 : ℂ) ^ (-s)‖
            ≤ ‖(1 : ℂ)‖ + ‖(p.1 : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ = 1 + (p.1 : ℝ) ^ (-s.re) := by rw [norm_one, norm_nat_cpow_neg p.1 p.2.pos s]
      calc 1 - (p.1 : ℝ) ^ (-s.re)
          ≤ (1 + (p.1 : ℝ) ^ (-s.re))⁻¹ := by
            rw [← one_div, le_div_iff₀ (by linarith)]
            nlinarith
        _ ≤ ‖(1 : ℂ) - (p.1 : ℂ) ^ (-s)‖⁻¹ :=
            inv_anti₀ (by
              have := norm_sub_norm_le (1 : ℂ) ((p.1 : ℂ) ^ (-s))
              rw [norm_one, norm_nat_cpow_neg p.1 p.2.pos s] at this
              linarith) htri
  · have h1 := (modZeta_hasProd (M := M) hM hs).norm
    have h2 := modZeta_real_hasProd hs
    have hpos_zeta : 0 < (riemannZeta (s.re : ℂ)).re := riemannZeta_real_pos hs
    have h2_inv : Tendsto (fun S : Finset Nat.Primes =>
        (∏ p ∈ S, (1 - (p.1 : ℝ) ^ (-s.re))⁻¹)⁻¹) atTop (𝓝 ((riemannZeta (s.re : ℂ)).re)⁻¹) :=
      Filter.Tendsto.inv₀ h2 hpos_zeta.ne'
    refine le_of_tendsto_of_tendsto h2_inv h1 (Filter.Eventually.of_forall fun S => ?_)
    dsimp only
    rw [Finset.prod_inv_distrib, inv_inv, norm_prod]
    refine Finset.prod_le_prod₀ (fun p _ => ?_) fun p _ => ?_
    · have hr_lt1 : (p.1 : ℝ) ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
      linarith
    · have hr_pos : 0 < (p.1 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
      have hr_lt1 : (p.1 : ℝ) ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
      split_ifs
      · simp only [norm_one]; linarith
      · rw [norm_inv]
        have htri : ‖(1 : ℂ) - (p.1 : ℂ) ^ (-s)‖ ≤ 1 + (p.1 : ℝ) ^ (-s.re) := by
          calc ‖(1 : ℂ) - (p.1 : ℂ) ^ (-s)‖
              ≤ ‖(1 : ℂ)‖ + ‖(p.1 : ℂ) ^ (-s)‖ := norm_sub_le _ _
            _ = 1 + (p.1 : ℝ) ^ (-s.re) := by rw [norm_one, norm_nat_cpow_neg p.1 p.2.pos s]
        calc 1 - (p.1 : ℝ) ^ (-s.re)
            ≤ (1 + (p.1 : ℝ) ^ (-s.re))⁻¹ := by
              rw [← one_div, le_div_iff₀ (by linarith)]
              nlinarith
          _ ≤ ‖(1 : ℂ) - (p.1 : ℂ) ^ (-s)‖⁻¹ :=
              inv_anti₀ (by
                have := norm_sub_norm_le (1 : ℂ) ((p.1 : ℂ) ^ (-s))
                rw [norm_one, norm_nat_cpow_neg p.1 p.2.pos s] at this
                linarith) htri

/-- Crude lower bound: `‖(modZeta M s)⁻¹‖ ≤ (riemannZeta s.re).re` for `1 < s.re`. -/
theorem norm_modZeta_inv_le {M : ℕ} {s : ℂ} (hs : 1 < s.re) :
    ‖(modZeta M s)⁻¹‖ ≤ (riemannZeta (s.re : ℂ)).re := by
  rw [norm_inv]
  exact inv_le_of_inv_le₀ (riemannZeta_real_pos hs) (inv_riemannZeta_le_norm_modZeta hs)

theorem modZeta_ne_zero {M : ℕ} {s : ℂ} (hs : 1 < s.re) : modZeta M s ≠ 0 := by
  intro heq
  have hge := inv_riemannZeta_le_norm_modZeta (M := M) hs
  rw [heq, norm_zero] at hge
  exact not_lt_of_ge hge (inv_pos.mpr (riemannZeta_real_pos hs))

/-- Uniform simple-pole asymptotic for `ζ(1 + (a + iξ) / log x)` when `|ξ| ≤ 2 * √(log x)`. -/
theorem riemannZeta_pole_uniform {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ ξ : ℝ, |ξ| ≤ 2 * Real.sqrt (Real.log x) →
      ‖((a + Complex.I * ξ) / (Real.log x : ℂ)) *
          riemannZeta (1 + (a + Complex.I * ξ) / (Real.log x : ℂ)) - 1‖ ≤ ε := by
  have hres := riemannZeta_residue_one
  rw [Metric.tendsto_nhdsWithin_nhds] at hres
  obtain ⟨δ, hδ, hδ_prop⟩ := hres ε hε
  have hlim : Tendsto (fun x : ℝ => (a + 2 * Real.sqrt (Real.log x)) / Real.log x) atTop (𝓝 0) := by
    have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have h1 : Tendsto (fun x : ℝ => a / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have h2 : Tendsto (fun x : ℝ => 2 / Real.sqrt (Real.log x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog)
    have hsum_lim : Tendsto (fun x : ℝ => a / Real.log x + 2 / Real.sqrt (Real.log x)) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine hsum_lim.congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [add_div]
    congr 1
    have hs_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hx
    have hsq : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt hx.le
    field_simp [hs_pos.ne', hx.ne']
    exact hsq.symm
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ),
                  hlim.eventually (gt_mem_nhds hδ)] with x hlogx hsmall
  intro ξ hξ
  set z : ℂ := ((a : ℂ) + Complex.I * (ξ : ℂ)) / (Real.log x : ℂ)
  have hz_ne : z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have hre_z : z.re = a / Real.log x := by
      simp [z, Complex.div_ofReal_re]
    exact (div_pos ha hlogx).ne' (hre_z.symm.trans hre)
  have hnorm_z : ‖z‖ ≤ (a + 2 * Real.sqrt (Real.log x)) / Real.log x := by
    simp only [z, norm_div, Complex.norm_real, Real.norm_of_nonneg hlogx.le]
    refine div_le_div_of_nonneg_right ?_ hlogx.le
    calc ‖(a : ℂ) + Complex.I * (ξ : ℂ)‖
        ≤ ‖(a : ℂ)‖ + ‖Complex.I * (ξ : ℂ)‖ := norm_add_le _ _
      _ = a + |ξ| := by
          rw [Complex.norm_real, Real.norm_of_nonneg ha.le, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
      _ ≤ a + 2 * Real.sqrt (Real.log x) := by linarith
  have hspec := hδ_prop (x := 1 + z)
    (by simp [hz_ne])
    (by simpa [Complex.dist_eq] using lt_of_le_of_lt hnorm_z hsmall)
  rw [Complex.dist_eq] at hspec
  exact (by simpa [z] using hspec.le)

/-- Elementary finite-product deviation bound:
`‖∏ i ∈ s, (1 + e i) - 1‖ ≤ exp (∑ i ∈ s, ‖e i‖) - 1`. -/
lemma norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (e : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + e i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖e i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    set P : ℂ := ∏ i ∈ s, (1 + e i)
    set S : ℝ := ∑ i ∈ s, ‖e i‖
    have hP_le : ‖P‖ ≤ 1 + ‖P - 1‖ := by
      calc ‖P‖ = ‖(P - 1) + 1‖ := by ring_nf
        _ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 1 + ‖P - 1‖ := by rw [norm_one]; ring
    have h1e : 1 + ‖e a‖ ≤ Real.exp ‖e a‖ := by linarith [Real.add_one_le_exp ‖e a‖]
    calc ‖(1 + e a) * P - 1‖ = ‖(P - 1) + e a * P‖ := by ring_nf
      _ ≤ ‖P - 1‖ + ‖e a‖ * ‖P‖ := by
          simpa [norm_mul] using norm_add_le (P - 1) (e a * P)
      _ ≤ ‖P - 1‖ + ‖e a‖ * (1 + ‖P - 1‖) := by
          gcongr
      _ = (1 + ‖e a‖) * (1 + ‖P - 1‖) - 1 := by ring
      _ ≤ Real.exp ‖e a‖ * Real.exp S - 1 := by
          have : 1 + ‖P - 1‖ ≤ Real.exp S := by linarith
          have hnn : 0 ≤ 1 + ‖P - 1‖ := by positivity
          have := mul_le_mul h1e this hnn (Real.exp_pos _).le
          linarith
      _ = Real.exp (‖e a‖ + S) - 1 := by rw [← Real.exp_add]

/-- For `Re z ≥ 0`, `‖1 - exp(-z)‖ ≤ ‖z‖`. -/
private lemma norm_one_sub_exp_neg_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - Complex.exp (-z)‖ ≤ ‖z‖ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => -Complex.exp (-(u : ℂ) * z)) (z * Complex.exp (-(t : ℂ) * z)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -(u : ℂ) * z) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const z
    have h2 : HasDerivAt (fun u : ℝ => -Complex.exp (-(u : ℂ) * z))
        (-(Complex.exp (-(t : ℂ) * z) * (-z))) t := h1.cexp.neg
    have heq : -(Complex.exp (-(t : ℂ) * z) * (-z)) = z * Complex.exp (-(t : ℂ) * z) := by ring
    exact heq ▸ h2
  have hint : IntervalIntegrable (fun t : ℝ => z * Complex.exp (-(t : ℂ) * z)) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.neg.mul continuous_const))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have heq : 1 - Complex.exp (-z) = ∫ t in (0 : ℝ)..1, z * Complex.exp (-(t : ℂ) * z) := by
    have h := hftc.symm
    simp only [Complex.ofReal_one, neg_mul, one_mul, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, sub_neg_eq_add] at h
    have h1 : 1 - Complex.exp (-z) = -Complex.exp (-z) + 1 := by ring
    rw [h1, h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [neg_mul]
  rw [heq]
  calc ‖∫ t in (0 : ℝ)..1, z * Complex.exp (-(t : ℂ) * z)‖
      ≤ ‖z‖ * |1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(t : ℂ) * z).re ≤ 0 := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) hz
        calc ‖z‖ * Real.exp (-(t : ℂ) * z).re
            ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hre) (norm_nonneg _)
          _ = ‖z‖ := mul_one _
    _ = ‖z‖ := by simp

private lemma harmonic_sum_le_one_add_log (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, (1 / (n : ℝ)) ≤ 1 + Real.log (max m 1 : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hk : 1 ≤ j + 1 := Nat.succ_pos j
      rw [show Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) by
        ext n; simp; omega, Finset.sum_insert (by simp)]
      have hmax1 : max ((j + 1 : ℕ) : ℝ) 1 = ((j + 1 : ℕ) : ℝ) :=
        max_eq_left (Nat.one_le_cast.mpr hk)
      have hmax2 : max ((j + 2 : ℕ) : ℝ) 1 = ((j + 2 : ℕ) : ℝ) :=
        max_eq_left (Nat.one_le_cast.mpr (by omega : 1 ≤ j + 2))
      have hstep : 1 / (j + 2 : ℝ) ≤ Real.log (j + 2 : ℝ) - Real.log (j + 1 : ℝ) := by
        have hpos1 : (0 : ℝ) < (j + 1 : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < (j + 2 : ℝ) := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have hlog_ge : ∀ u : ℝ, 0 < u → 1 - u⁻¹ ≤ Real.log u := by
          intro u hu
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
          rw [Real.log_inv] at this
          linarith
        have h := hlog_ge ((j + 2 : ℝ) / (j + 1 : ℝ)) (div_pos hpos2 hpos1)
        calc 1 / (j + 2 : ℝ) = 1 - ((j + 2 : ℝ) / (j + 1 : ℝ))⁻¹ := by
              rw [inv_div]; field_simp; ring
          _ ≤ Real.log ((j + 2 : ℝ) / (j + 1 : ℝ)) := h
      rw [hmax1] at ih
      rw [hmax2]
      push_cast at ih ⊢
      linarith

private lemma sum_log_prime_le_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ M.primeFactors, Real.log (p : ℝ) ≤ Real.log (M : ℝ) := by
  have hprod : ∏ p ∈ M.primeFactors, p ∣ M := Nat.prod_primeFactors_dvd M
  have hle : (∏ p ∈ M.primeFactors, p) ≤ M := Nat.le_of_dvd hM hprod
  have hpos : (0 : ℝ) < ∏ p ∈ M.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  calc ∑ p ∈ M.primeFactors, Real.log (p : ℝ)
      = Real.log (∏ p ∈ M.primeFactors, (p : ℝ)) :=
        (Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero).symm
    _ ≤ Real.log (M : ℝ) := by
        refine Real.log_le_log hpos ?_
        have hcast : (∏ p ∈ M.primeFactors, (p : ℝ)) = ((∏ p ∈ M.primeFactors, p : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hcast]
        exact_mod_cast hle

private lemma sum_log_div_prime_le {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 1 ≤ T) :
    ∑ p ∈ M.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log T * (1 + Real.log T) + Real.log (M : ℝ) / T := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := M.primeFactors)
    (p := fun p : ℕ => (p : ℝ) ≤ T) (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))).symm
  rw [hsplit]
  have hsmall : ∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ T),
        Real.log (p : ℝ) / (p : ℝ) ≤ Real.log T * (1 + Real.log T) := by
    calc ∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ T), Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ T), Real.log T * (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmem := Finset.mem_filter.mp hp
          have hp_pos : (0 : ℝ) < (p : ℝ) :=
            Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hmem.1).pos
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (Real.log_le_log hp_pos hmem.2) hp_pos.le
      _ = Real.log T * ∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ T), (1 / (p : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.log T * ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (1 / (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg hT)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          have hmem := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem.1).one_le,
            Nat.le_floor hmem.2⟩
      _ ≤ Real.log T * (1 + Real.log T) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg hT)
          refine (harmonic_sum_le_one_add_log ⌊T⌋₊).trans ?_
          have hfl_pos : (1 : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hT
          rw [max_eq_left hfl_pos]
          linarith [Real.log_le_log (by positivity) (Nat.floor_le (by linarith : 0 ≤ T))]
  have hlarge : ∑ p ∈ M.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ T),
        Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (M : ℝ) / T := by
    calc ∑ p ∈ M.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ T), Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ M.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ T), Real.log (p : ℝ) / T := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmem := Finset.mem_filter.mp hp
          have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) :=
            Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hmem.1).one_le
          have hgt : T < (p : ℝ) := lt_of_not_ge hmem.2
          exact div_le_div_of_nonneg_left (Real.log_nonneg hp_ge1) (by linarith) hgt.le
      _ ≤ ∑ p ∈ M.primeFactors, Real.log (p : ℝ) / T := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => ?_
          exact div_nonneg (Real.log_nonneg
            (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_le)) (by linarith)
      _ = (∑ p ∈ M.primeFactors, Real.log (p : ℝ)) / T := (Finset.sum_div _ _ _).symm
      _ ≤ Real.log (M : ℝ) / T := div_le_div_of_nonneg_right (sum_log_prime_le_log hM) (by linarith)
  linarith

/-- Uniform asymptotic for the finite Euler factor `∏_{p ∣ M} (1 - p^{-(1 + (a + iξ)/log x)})`
whenever `1 ≤ M`, `log M ≤ C * (log x)^K`, and `|ξ| ≤ 2 * √(log x)`. -/
theorem finite_euler_factor_uniform {a : ℝ} (ha : 0 < a) (C K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ (M : ℕ), 1 ≤ M → Real.log (M : ℝ) ≤ C * (Real.log x) ^ K →
      ∀ ξ : ℝ, |ξ| ≤ 2 * Real.sqrt (Real.log x) →
        ‖(∏ p ∈ M.primeFactors,
            (1 - (p : ℂ) ^ (-(1 + (a + Complex.I * ξ) / (Real.log x : ℂ))))) -
          ((M.totient : ℝ) / (M : ℝ) : ℂ)‖ ≤
        ε * ((M.totient : ℝ) / (M : ℝ)) := by
  set C' : ℝ := max C 1
  set K' : ℝ := max K 0
  have hC'_pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hK'_nn : 0 ≤ K' := le_max_right K 0
  have htot_lim : Tendsto (fun x : ℝ =>
      2 * ((a + 2 * Real.sqrt (Real.log x)) / Real.log x) *
        ((K' + 1) * Real.log (Real.log x) * (1 + (K' + 1) * Real.log (Real.log x)) +
          C' / Real.log x)) atTop (𝓝 0) := by
    have hlog := Real.tendsto_log_atTop
    have hll_div : Tendsto (fun x : ℝ => Real.log (Real.log x) / (Real.log x) ^ (1 / 4 : ℝ))
        atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp hlog
    have hll_sq : Tendsto (fun x : ℝ =>
        (1 + (K' + 1) * Real.log (Real.log x)) ^ 2 / Real.sqrt (Real.log x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ =>
          (1 + (K' + 1) * Real.log (Real.log x)) / (Real.log x) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun x : ℝ => (1 : ℝ) / (Real.log x) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog)
        have ht2 : Tendsto (fun x : ℝ =>
            (K' + 1) * (Real.log (Real.log x) / (Real.log x) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
          simpa using hll_div.const_mul (K' + 1)
        have hadd : Tendsto (fun x : ℝ => (1 : ℝ) / (Real.log x) ^ (1 / 4 : ℝ) +
            (K' + 1) * (Real.log (Real.log x) / (Real.log x) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
          simpa using ht1.add ht2
        refine hadd.congr' ?_
        filter_upwards with x; ring
      have hpow2 : Tendsto (fun x : ℝ =>
          ((1 + (K' + 1) * Real.log (Real.log x)) / (Real.log x) ^ (1 / 4 : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using h1.pow 2
      refine hpow2.congr' ?_
      filter_upwards [hlog.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast ((Real.log x) ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul hx.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow]
    have hupper : Tendsto (fun x : ℝ =>
        2 * (a + 2) * ((1 + (K' + 1) * Real.log (Real.log x)) ^ 2 / Real.sqrt (Real.log x) +
          C' / (Real.log x))) atTop (𝓝 0) := by
      have hCdiv : Tendsto (fun x : ℝ => C' / Real.log x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      simpa using (hll_sq.add hCdiv).const_mul (2 * (a + 2))
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hlog.eventually_ge_atTop (Real.exp 1)] with x hx
    have hlog_ge1 : 1 ≤ Real.log x := (Real.one_le_exp zero_le_one).trans hx
    have hlog_pos : 0 < Real.log x := by linarith
    have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog_ge1
    have hsq_ge1 : 1 ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge1
    have hf1 : (a + 2 * Real.sqrt (Real.log x)) / Real.log x ≤
        (a + 2) / Real.sqrt (Real.log x) := by
      rw [div_le_div_iff₀ hlog_pos (by positivity)]
      have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
        Real.mul_self_sqrt hlog_pos.le
      have h1 : a * Real.sqrt (Real.log x) ≤ a * Real.log x :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hlog_ge1)) ha.le
      nlinarith
    have hf2 : (K' + 1) * Real.log (Real.log x) * (1 + (K' + 1) * Real.log (Real.log x)) ≤
        (1 + (K' + 1) * Real.log (Real.log x)) ^ 2 := by nlinarith
    have hnn_expr : 0 ≤ 2 * ((a + 2 * Real.sqrt (Real.log x)) / Real.log x) *
        ((K' + 1) * Real.log (Real.log x) * (1 + (K' + 1) * Real.log (Real.log x)) +
          C' / Real.log x) := by positivity
    rw [Real.norm_of_nonneg hnn_expr]
    have hsq_eq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
      Real.mul_self_sqrt hlog_pos.le
    calc 2 * ((a + 2 * Real.sqrt (Real.log x)) / Real.log x) *
            ((K' + 1) * Real.log (Real.log x) * (1 + (K' + 1) * Real.log (Real.log x)) +
              C' / Real.log x)
        ≤ 2 * ((a + 2) / Real.sqrt (Real.log x)) *
            ((1 + (K' + 1) * Real.log (Real.log x)) ^ 2 + C' / Real.sqrt (Real.log x)) := by
          gcongr
          exact Real.sqrt_le_self_iff.mpr (Or.inr hlog_ge1)
      _ = 2 * (a + 2) * ((1 + (K' + 1) * Real.log (Real.log x)) ^ 2 / Real.sqrt (Real.log x) +
            C' / Real.log x) := by
          have hs_ne : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
          field_simp [hs_ne, hlog_pos.ne']
          linear_combination -C' * hsq_eq
  have hexp_lim : Tendsto (fun x : ℝ => Real.exp (2 * ((a + 2 * Real.sqrt (Real.log x)) / Real.log x) *
      ((K' + 1) * Real.log (Real.log x) * (1 + (K' + 1) * Real.log (Real.log x)) +
        C' / Real.log x)) - 1) atTop (𝓝 0) := by
    simpa using (Real.continuous_exp.tendsto 0).comp htot_lim |>.sub_const 1
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
                  hexp_lim.eventually (gt_mem_nhds hε)] with x hlogx hsmall
  intro M hM hMbound ξ hξ
  have hlog_pos : 0 < Real.log x := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have htot_eq : (M.totient : ℝ) / (M : ℝ) = ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors M
    have h' : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have := congrArg (fun r : ℚ => (r : ℝ)) h
      push_cast at this
      exact this
    rw [h', mul_div_cancel_left₀ _ hMpos.ne']
  have htot_pos : 0 < (M.totient : ℝ) / (M : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hM) hMpos
  set z : ℂ := ((a : ℂ) + Complex.I * (ξ : ℂ)) / (Real.log x : ℂ)
  have hz_re : 0 ≤ z.re := by
    have : z.re = a / Real.log x := by simp [z, Complex.div_ofReal_re]
    rw [this]
    exact div_nonneg ha.le hlog_pos.le
  have hnorm_z : ‖z‖ ≤ (a + 2 * Real.sqrt (Real.log x)) / Real.log x := by
    simp only [z, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    calc ‖(a : ℂ) + Complex.I * (ξ : ℂ)‖
        ≤ ‖(a : ℂ)‖ + ‖Complex.I * (ξ : ℂ)‖ := norm_add_le _ _
      _ = a + |ξ| := by
          rw [Complex.norm_real, Real.norm_of_nonneg ha.le, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
      _ ≤ a + 2 * Real.sqrt (Real.log x) := by linarith
  let e : ℕ → ℂ := fun p => (1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)
  have hfactor : ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-(1 + z))) =
      (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) * ∏ p ∈ M.primeFactors, (1 + e p) := by
    rw [htot_eq, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hp1_ne : (p : ℂ) - 1 ≠ 0 := by
      have : (2 : ℕ) ≤ p := hp_prime.two_le
      exact_mod_cast (by omega : (p : ℤ) - 1 ≠ 0)
    have hpow : (p : ℂ) ^ (-(1 + z)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
      rw [neg_add, Complex.cpow_add _ _ hp_ne, Complex.cpow_neg_one]
    rw [hpow]
    simp only [e]
    push_cast
    field_simp [hp_ne, hp1_ne]
    ring
  rw [show (1 : ℂ) + ((a : ℂ) + Complex.I * (ξ : ℂ)) / (Real.log x : ℂ) = 1 + z from rfl,
      hfactor]
  have hsub : (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) * (∏ p ∈ M.primeFactors, (1 + e p)) -
      (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) =
      (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) * ((∏ p ∈ M.primeFactors, (1 + e p)) - 1) := by ring
  have hgoal_rw : ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-(1 + z))) - (M.totient : ℂ) / (M : ℂ) =
      (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) * ((∏ p ∈ M.primeFactors, (1 + e p)) - 1) := by
    rw [hfactor, show (M.totient : ℂ) / (M : ℂ) = (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, hsub]
  rw [show (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) * (∏ p ∈ M.primeFactors, (1 + e p)) -
        ((M.totient : ℝ) : ℂ) / ((M : ℝ) : ℂ) =
      (((M.totient : ℝ) / (M : ℝ) : ℝ) : ℂ) * ((∏ p ∈ M.primeFactors, (1 + e p)) - 1) by
        rw [← Complex.ofReal_div, hsub],
      norm_mul, Complex.norm_real, Real.norm_of_nonneg htot_pos.le, mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ htot_pos.le
  refine (norm_prod_one_add_sub_one_le M.primeFactors e).trans ?_
  have hsum_e : ∑ p ∈ M.primeFactors, ‖e p‖ ≤
      2 * ‖z‖ * ∑ p ∈ M.primeFactors, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hnum : ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖z‖ * Real.log (p : ℝ) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne')]
      have hlog_eq : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_log hp_pos.le).symm
      rw [hlog_eq, show (Real.log (p : ℝ) : ℂ) * (-z) = -(z * (Real.log (p : ℝ) : ℂ)) by ring]
      have hre_nonneg : 0 ≤ (z * (Real.log (p : ℝ) : ℂ)).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_nonneg hz_re (Real.log_nonneg (by linarith))
      calc ‖1 - Complex.exp (-(z * (Real.log (p : ℝ) : ℂ)))‖
          ≤ ‖z * (Real.log (p : ℝ) : ℂ)‖ := norm_one_sub_exp_neg_le hre_nonneg
        _ = ‖z‖ * Real.log (p : ℝ) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    have hden : (p : ℝ) / 2 ≤ ‖(p : ℂ) - 1‖ := by
      rw [show (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    simp only [e, norm_div]
    calc ‖1 - (p : ℂ) ^ (-z)‖ / ‖(p : ℂ) - 1‖
        ≤ (‖z‖ * Real.log (p : ℝ)) / ((p : ℝ) / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * ‖z‖ * (Real.log (p : ℝ) / (p : ℝ)) := by ring
  set T : ℝ := (Real.log x) ^ (K' + 1)
  have hT_ge1 : 1 ≤ T := Real.one_le_rpow hlogx (by linarith)
  have hlogT : Real.log T = (K' + 1) * Real.log (Real.log x) := Real.log_rpow hlog_pos _
  have hMT : Real.log (M : ℝ) / T ≤ C' / Real.log x := by
    have h1 : Real.log (M : ℝ) ≤ C' * (Real.log x) ^ K' := by
      refine hMbound.trans ?_
      exact mul_le_mul (le_max_left C 1)
        (Real.rpow_le_rpow_of_exponent_le hlogx (le_max_left K 0))
        (Real.rpow_nonneg hlog_pos.le _) hC'_pos.le
    calc Real.log (M : ℝ) / T ≤ (C' * (Real.log x) ^ K') / ((Real.log x) ^ (K' + 1)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = C' / Real.log x := by
          rw [Real.rpow_add hlog_pos, Real.rpow_one]
          have : (Real.log x) ^ K' ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
          field_simp [this]
  have hsum_log : ∑ p ∈ M.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤
      (K' + 1) * Real.log (Real.log x) * (1 + (K' + 1) * Real.log (Real.log x)) +
        C' / Real.log x := by
    have h1 := sum_log_div_prime_le hM hT_ge1
    rw [hlogT] at h1
    linarith
  have hcomb : ∑ p ∈ M.primeFactors, ‖e p‖ ≤
      2 * ((a + 2 * Real.sqrt (Real.log x)) / Real.log x) *
        ((K' + 1) * Real.log (Real.log x) * (1 + (K' + 1) * Real.log (Real.log x)) +
          C' / Real.log x) := by
    have hnn1 : 0 ≤ ∑ p ∈ M.primeFactors, Real.log (p : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun p hp => div_nonneg
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.le)
    calc ∑ p ∈ M.primeFactors, ‖e p‖
        ≤ 2 * ‖z‖ * ∑ p ∈ M.primeFactors, Real.log (p : ℝ) / (p : ℝ) := hsum_e
      _ ≤ 2 * ((a + 2 * Real.sqrt (Real.log x)) / Real.log x) *
            ((K' + 1) * Real.log (Real.log x) * (1 + (K' + 1) * Real.log (Real.log x)) +
              C' / Real.log x) := by
          refine mul_le_mul (by linarith) hsum_log hnn1 (by positivity)
  linarith [Real.exp_le_exp.mpr hcomb]

end GEHPrimeGaps.Sieve
