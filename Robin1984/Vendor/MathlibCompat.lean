/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Lemmas from a later Mathlib

The vendored files were written against Mathlib `v4.33.1`. This module used to restate
`logDeriv_congr_nhds`, which an earlier Mathlib pin did not have. The pinned Mathlib now provides
it under the same name and with the same statement, so the module only imports it.
-/
