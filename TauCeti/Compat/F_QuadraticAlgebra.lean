/- Adapted from TauCetiProject/TauCeti
   (https://github.com/TauCetiProject/TauCeti), commit 12f052f135ad64b77f5eb238c44a85138a7b175d, Apache-2.0 license
   (see TauCeti/LICENSE). Authors: The Tau Ceti contributors. Modifications: adapted to
   Mathlib 56a005855ea1 / Lean v4.35.0. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.RingTheory.Norm.Defs

/-! The algebra norm of a quadratic algebra `QuadraticAlgebra R a b` over `R` is its
`QuadraticAlgebra.norm`. Not in Mathlib at the pinned commit; used by the TauCeti files that import
this module. -/

@[expose] public section

theorem Algebra.norm_quadraticAlgebra_apply {R : Type*} [CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b) : Algebra.norm R z = z.norm := by
  rw [Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]
  rfl
