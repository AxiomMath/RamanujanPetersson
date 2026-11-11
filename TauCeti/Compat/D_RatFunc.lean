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

public import Mathlib.FieldTheory.RatFunc.Valuation

/-! `RatFunc.inftyValuation_of_ne_zero`, the name the TauCeti files that import this module use for
Mathlib's `RatFunc.inftyValuation_of_nonzero`. -/

@[expose] public section

namespace RatFunc

variable (F : Type*) [Field F] [DecidableEq (RatFunc F)]

theorem inftyValuation_of_ne_zero {x : RatFunc F} (hx : x ≠ 0) :
    inftyValuationDef F x = WithZero.exp x.intDegree :=
  inftyValuation_of_nonzero F hx

end RatFunc
