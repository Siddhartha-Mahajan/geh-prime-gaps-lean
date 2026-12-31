# Vendored code

Three directories of this repository are copied from other Lean developments. All are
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
  `PrimeNumberTheoremAnd/StrongPNT/ShiftZeroBound.lean`. The fork below does not have these two.
- `Robin1984/Vendor/MathlibCompat.lean`: new, and now empty apart from an import. It used to state
  `logDeriv_congr_nhds` for a Mathlib that lacked it.

## `PrimeNumberTheoremAnd/` (82 files)

From [`AxiomMath/PrimeNumberTheoremAnd`](https://github.com/AxiomMath/PrimeNumberTheoremAnd),
commit `d71f7b41560c1487cc6b9fbbe6914b55fd8aac13` (Lean `v4.35.0-rc2`), a fork of
[`AlexKontorovich/PrimeNumberTheoremAnd`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
that uses the Lean module system. Authors: the contributors of the Prime Number Theorem And
project.

These are the modules of that library which the Siegel–Walfisz proof imports, and everything
those import. Module names are unchanged. They are copied, not required as a package, because the
upstream project has since moved this material to another library and no longer has these modules
on current Lean versions.

The copy is made by `scripts/vendor_pnt.py`, which removes every `@[blueprint ...]` attribute and
every `blueprint_comment` command (a `@[blueprint ..., simp]` keeps `@[simp]`), and with them
`import Architect`. These carry the informal blueprint text and no mathematics. The number of
declarations in each file is unchanged.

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

No statement in the copied files was changed.

## Proof repairs for newer Lean and Mathlib

The source repositories target Lean `v4.33.1` (`BombieriVinogradov`, `Robin1984`) and
`v4.35.0-rc2` (`PrimeNumberTheoremAnd`). Here they are compiled with the versions in
`lean-toolchain` and `lake-manifest.json`. The proof changes this needed:

Lean `v4.33.0-rc1` to `v4.35.0-rc2`:

- `BombieriVinogradov/Helpers/RealAnalysis/LogQuadraticAbsorption.lean`: a three-line proof of
  `3 ≤ K + 2` replaced by `omega`.
- `BombieriVinogradov/Proof/SiegelWalfisz/ZeroFree/CompletedProductLogDerivative.lean`:
  `logDeriv_mul` is now `logDeriv_fun_mul`.
- `BombieriVinogradov/Proof/SiegelWalfisz/ZeroFree/LevelCorrectionEulerProduct.lean` and
  `PrincipalLevelCorrectionLogDerivativeBound.lean`: `logDeriv_prod` is now `logDeriv_fun_prod`.
- `Robin1984/Vendor/MathlibCompat.lean`: `logDeriv_congr_nhds` deleted, since Mathlib has it.
