# Vendored code

Two directories of this repository are copied from other Lean developments. Both are
Apache-2.0. This file lists what was copied and every change made to it.

## `BombieriVinogradov/` (643 files)

From [`kimihiro64/bombieri-vinogradov`](https://github.com/kimihiro64/bombieri-vinogradov), commit
`7a1748306e026825ed6a5555516cc2f28989b2ac`, a Lean formalization of the Bombieri–Vinogradov
theorem by Jonas Whidden.

Only the part needed for the Siegel–Walfisz theorem is copied: the transitive import closure of
`BombieriVinogradov.Assembly.SiegelWalfisz.Main`, whose main theorem is
`BombieriVinogradov.SiegelWalfisz.siegel_walfisz` (the bound for `∑_{n ≤ x} Λ(n) χ(n)`, `χ`
non-principal of modulus at most a power of `log x`). The large sieve, Vaughan's mean value
theorem and the final Bombieri–Vinogradov assembly (about 180 files) are not copied.

## `Robin1984/` (6 files)

- `Robin1984/NicolasLandau/` (3 files): from
  [`kimihiro64/Robin1984`](https://github.com/kimihiro64/Robin1984), commit
  `bfa72aec0c25c8ee29cefe4449d778ff30412bee`. These are the three files of that repository that
  the Siegel–Walfisz proof imports.
- `Robin1984/Vendor/RiemannXiDivisorZeros.lean` and `Robin1984/Vendor/ShiftZeroBound.lean`: from
  [`kimihiro64/PrimeNumberTheoremAnd`](https://github.com/kimihiro64/PrimeNumberTheoremAnd),
  commit `0f15a38c619298b5cd786d39a84dd4bb8997324c`, where they are
  `PrimeNumberTheoremAnd/Mathlib/NumberTheory/LSeries/RiemannXiDivisorZeros.lean` and
  `PrimeNumberTheoremAnd/StrongPNT/ShiftZeroBound.lean`. The other 82 modules of
  `PrimeNumberTheoremAnd` that the Siegel–Walfisz proof uses are the same in the fork this project
  depends on (`AxiomMath/PrimeNumberTheoremAnd`), and are imported from there.
- `Robin1984/Vendor/MathlibCompat.lean`: new. It states `logDeriv_congr_nhds`, a lemma of Mathlib
  `v4.33.1` that the Mathlib pinned here does not have yet.

## Changes to the copied files

1. **Module system.** The source files are not Lean modules. Each copied file now starts with
   `module`, its `import` lines are `public import`, and `@[expose] public section` follows the
   imports. (The two files from `PrimeNumberTheoremAnd` were already modules.)
2. **Renamed imports.** `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannXiDivisorZeros`
   is imported as `Robin1984.Vendor.RiemannXiDivisorZeros`.
3. **Three added imports.**
   - `Robin1984.Vendor.MathlibCompat` in
     `BombieriVinogradov/Proof/SiegelWalfisz/ZeroFree/CompletedProductLogDerivative.lean`,
     `BombieriVinogradov/Proof/SiegelWalfisz/ZeroFree/PrincipalHighStripLogDerivativeBound.lean`
     and `Robin1984/NicolasLandau/XiLogDerivative.lean`.
   - `Robin1984.Vendor.ShiftZeroBound` in
     `BombieriVinogradov/Proof/SiegelWalfisz/ExplicitFormula/PerronError/Estimate/VonMangoldtLSeriesBound.lean`
     (in the source it arrives through `PrimeNumberTheoremAnd.StrongPNT`).

No statement and no proof in the copied files was changed.

The source repositories target Lean `v4.33.1` and Mathlib `v4.33.1`. Here the files are compiled
with Lean `v4.33.0-rc1` and the Mathlib commit in `lake-manifest.json`.
