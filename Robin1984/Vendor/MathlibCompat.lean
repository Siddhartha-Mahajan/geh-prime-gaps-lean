/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Lemmas from a later Mathlib

The vendored files were written against Mathlib `v4.33.1`. This project pins a slightly earlier
Mathlib, in which the lemma below is not yet available. It is restated here with the same name.
-/

@[expose] public section

open Filter Topology

/-- The logarithmic derivative only depends on the germ of the function. -/
theorem logDeriv_congr_nhds {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] {f g : 𝕜 → 𝕜'} {x : 𝕜}
    (h : f =ᶠ[𝓝 x] g) : logDeriv f =ᶠ[𝓝 x] logDeriv g :=
  show deriv f / f =ᶠ[𝓝 x] deriv g / g from h.deriv.div h
