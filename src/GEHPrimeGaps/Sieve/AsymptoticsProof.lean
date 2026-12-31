/-
Copyright (c) 2026 Siddhartha Mahajan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BombieriVinogradov.Assembly.SiegelWalfisz.Main
public import GEHPrimeGaps.Sieve.Lemma41
public import GEHPrimeGaps.Sieve.ChebyshevWindowProof
public import GEHPrimeGaps.Sieve.LevelSieve
public import GEHPrimeGaps.Sieve.NonPrimeProof
public import GEHPrimeGaps.Sieve.RoughMeanProof
public import GEHPrimeGaps.Sieve.SiegelWalfiszFromCharacters
public import GEHPrimeGaps.Sieve.GEHCutoffProof
public import GEHPrimeGaps.Sieve.ThetaLevelProof
public import GEHPrimeGaps.Sieve.RoughLevelProof
public import GEHPrimeGaps.Sieve.AlmostPrimalityProof

/-!
# The two sieve asymptotics under `GEH[ϑ]`

Polymath8b Theorem 3.5 and Theorem 3.6 (ii) for `k = 3`, from `GEHAt ϑ` alone. The chain, for a
level `0 < ϑ < 1`:

* The Siegel–Walfisz theorem for characters (the vendored `BombieriVinogradov` library) gives it
  for `θ` in residue classes (`SiegelWalfiszTheta`).
* `GEHAt ϑ` gives `GEHCutoff ϑ` (Claim 2.6 cut to a window).
* With Siegel–Walfisz, `GEHCutoff ϑ` gives `ThetaLevelU ϑ` (Proposition 2.7) and `RoughLevel ϑ`
  (eq. (63)).
* `ThetaLevelU ϑ`, Lemma 4.1 and the prime number theorem give `PrimeAsymptotic ϑ`.
* `RoughLevel ϑ`, Lemma 4.1, eq. (64) and Proposition 4.2 give `NonPrimeAsymptotic ϑ`.

## Main results

* `GEHPrimeGaps.siegelWalfiszTheta`: the Siegel–Walfisz theorem for `θ(y; q, a)`, all moduli.
* `GEHPrimeGaps.primeAsymptotic_of_GEHAt`, `GEHPrimeGaps.nonPrimeAsymptotic_of_GEHAt`.
-/

@[expose] public section

namespace GEHPrimeGaps

/-- The Siegel–Walfisz theorem in character form, from the vendored library. -/
theorem characterSiegelWalfisz : CharacterSiegelWalfisz :=
  BombieriVinogradov.SiegelWalfisz.siegel_walfisz

/-- The Siegel–Walfisz theorem for `θ(y; q, a)`, for all moduli. -/
theorem siegelWalfiszTheta : SiegelWalfiszTheta :=
  siegelWalfiszTheta_of_characters characterSiegelWalfisz

/-- `EH[ϑ]` for the prime weight `θ`, from `GEH[ϑ]` (Polymath8b Proposition 2.7). -/
theorem thetaLevelU_of_GEHAt {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hGEH : GEHAt ϑ) :
    ThetaLevelU ϑ :=
  thetaLevelU_of_cutoff hϑ0 hϑ1 (gehCutoff_of_GEHAt hϑ0 hϑ1 hGEH) siegelWalfiszTheta

/-- Polymath8b Theorem 3.5 for `k = 3`, from `GEH[ϑ]`. -/
theorem primeAsymptotic_of_GEHAt {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hGEH : GEHAt ϑ) :
    PrimeAsymptotic ϑ :=
  primeAsymptotic_of_thetaLevel hϑ0 hϑ1 sieveSumAsymptotic
    (thetaLevel_of_thetaLevelU (thetaLevelU_of_GEHAt hϑ0 hϑ1 hGEH)) chebyshevWindow

/-- Polymath8b Theorem 3.6 (ii) for `k = 3`, from `GEH[ϑ]`. -/
theorem nonPrimeAsymptotic_of_GEHAt {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hGEH : GEHAt ϑ) :
    NonPrimeAsymptotic ϑ :=
  nonPrimeAsymptotic_of_inputs hϑ0 hϑ1 sieveSumAsymptotic
    (roughLevel_of_cutoff hϑ0 hϑ1 (gehCutoff_of_GEHAt hϑ0 hϑ1 hGEH)
      (thetaLevelU_of_GEHAt hϑ0 hϑ1 hGEH) siegelWalfiszTheta)
    roughMean almostPrimality

end GEHPrimeGaps
