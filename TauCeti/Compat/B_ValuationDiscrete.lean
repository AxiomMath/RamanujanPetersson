/- An instance used by the TauCeti files that import this module: it transfers `Nontrivial` from
   `v.valueGroup` to `(MonoidWithZeroHom.ofClass v).valueGroup`, the same group under the other
   spelling, so that instance search finds it under either. -/
module

public import Mathlib.RingTheory.Valuation.Discrete.Basic

@[expose] public section

namespace Valuation

variable {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)

instance instNontrivialValueGroupOfClass [Nontrivial v.valueGroup] :
    Nontrivial (MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass v)) :=
  ‹Nontrivial v.valueGroup›

end Valuation
