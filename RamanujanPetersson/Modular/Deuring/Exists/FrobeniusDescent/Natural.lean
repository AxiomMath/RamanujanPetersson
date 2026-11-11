module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality

/-!
# Base change of the isogeny of a change of variables

## Main results

* `map_variableChangeIsogeny`: base change along `f` of the isogeny of a change of variables `C` is
  the isogeny of `C.map f`.
-/

@[expose] public section

namespace RamanujanPetersson.PB

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
  WeierstrassCurve.Affine.CoordinateRing

variable {F K : Type*} [Field F] [Field K] {W₁ W₂ : WeierstrassCurve.Affine F}

/-- The base change along `f : F → K` of the isogeny of a change of variables `C : W₁ → W₂` is the
isogeny of the change of variables `C.map f`. -/
theorem map_variableChangeIsogeny (f : F →+* K) (C : VariableChange F) (h : C • W₁ = W₂)
    (h' : C.map f • W₁.map f = W₂.map f) :
    (variableChangeIsogeny C h).map f = variableChangeIsogeny (C.map f) h' := by
  refine Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_)
  · simp [variableChangeEquiv_symm_of_X, VariableChange.inv_def]
  · simp [variableChangeEquiv_symm_root, VariableChange.inv_def]

end RamanujanPetersson.PB
