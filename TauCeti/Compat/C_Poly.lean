/- Adapted from TauCetiProject/TauCeti
   (https://github.com/TauCetiProject/TauCeti), commit f0db0fdb27211d37c49fc67c79c7c23115698d2f, Apache-2.0 license
   (see TauCeti/LICENSE). Authors: The Tau Ceti contributors. Modifications: adapted to
   Mathlib 56a005855ea1 / Lean v4.35.0. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff

/-! `X ^ q - X ≠ 0` for `1 < q` over a nontrivial ring, used by the TauCeti files that import this
module. Not in Mathlib at the pinned commit. -/

@[expose] public section

namespace Polynomial

theorem X_pow_sub_X_ne_zero {R : Type*} [Ring R] [Nontrivial R] {q : ℕ} (hq : 1 < q) :
    (X ^ q - X : R[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : R[X] => p.coeff q) h
  have h2 : (1 : R) = 0 := by
    simpa [coeff_sub, coeff_X_pow, coeff_X, Ne.symm (show q ≠ 1 by omega)] using h1
  exact one_ne_zero h2

end Polynomial
