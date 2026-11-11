module

public import RamanujanPetersson.Modular.Deuring.Exists.CM.Bridge.Generic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.DegreeOneReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add

/-!
# The generic point of a rational map reduces to its value at good points

If `(nX, dX, nY, dY)` represent the additive map `ν` off a finite set `B` of `x`-coordinates, the
point `(nX/dX, nY/dY)` of `E` over the function field `k(E)` reduces, at the place of an affine
point `P = (x, y)` with `x ∉ B`, to `ν P`.

## Main definitions

* `CM.genPoint`: the point `(nX/dX, nY/dY)` of `E` over `k(E)`.

## Main results

* `CM.reduction_genPoint`: the reduction of `genPoint` at the place of a good point `P` is `ν P`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate

variable {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
  (E : WeierstrassCurve.Affine k) [E.IsElliptic]

open scoped Classical in
/-- The point `(nX/dX, nY/dY)`, evaluated at the generic point, of `E` over `k(E)`. -/
def genPoint {ν : E.Point →+ E.Point} {B : Set k} (hB : B.Finite)
    {nX dX nY dY : k[X][Y]} (H : Rep E ν B nX dX nY dY) :
    (E⁄E.FunctionField).toAffine.Point :=
  .some (evGen E nX / evGen E dX) (evGen E nY / evGen E dY)
    (equation_iff_nonsingular.mp (equation_generic E hB H))

open scoped Classical in
/-- For `(x, y)` on `E` with `x ∉ B`, the reduction of `genPoint E hB H` at the degree-one place of
`(x, y)` is `ν (x, y)`. -/
theorem reduction_genPoint {ν : E.Point →+ E.Point} {B : Set k} (hB : B.Finite)
    {nX dX nY dY : k[X][Y]} (H : Rep E ν B nX dX nY dY) (x y : k) (hxy : E.Nonsingular x y)
    (hx : x ∉ B) :
    reductionOfDegreeEqOne E (E.pointEquivDegreeOnePlace (.some x y hxy)).2 (genPoint E hB H) =
      Point.equivBaseChangeSelf E (ν (.some x y hxy)) := by
  obtain ⟨h1, h2, h', hν⟩ := H x y hxy hx
  obtain ⟨hb, hd⟩ := evGen_denominators_ne_zero E hB H
  have hw : (E.pointEquivDegreeOnePlace (.some x y hxy)).1 =
      TauCeti.Place.ofPrime k E.FunctionField (CoordinateRing.pointPlace hxy.1) :=
    coe_pointEquivDegreeOnePlace_some E hxy
  have key : ∀ (nU dU : k[X][Y]), dU.evalEval x y ≠ 0 → evGen E dU ≠ 0 →
      (E.pointEquivDegreeOnePlace (.some x y hxy)).1.valuation
        (evGen E nU / evGen E dU - algebraMap k E.FunctionField (nU.evalEval x y / dU.evalEval x y))
        < 1 := by
    intro nU dU hU hU'
    rw [hw, TauCeti.Place.valuation_ofPrime]
    have hp0 : (nU - C (C (nU.evalEval x y / dU.evalEval x y)) * dU).evalEval x y = 0 := by
      simp only [evalEval_sub, evalEval_mul, evalEval_C, eval_C]
      field_simp
      ring
    have := CoordinateRing.valuation_pointPlace_div_lt_one E.FunctionField hxy.1 hU hp0
    convert this using 2
    change _ = evGen E (nU - C (C (nU.evalEval x y / dU.evalEval x y)) * dU) / evGen E dU
    rw [map_sub, map_mul, evGen_C_C]
    field_simp
  have hred := reductionOfDegreeEqOne_some E (E.pointEquivDegreeOnePlace (.some x y hxy)).2
    (x := evGen E nX / evGen E dX) (y := evGen E nY / evGen E dY)
    (equation_iff_nonsingular.mp (equation_generic E hB H))
    (key nX dX h1 hb) (key nY dY h2 hd)
  rw [hν, Point.equivBaseChangeSelf_some]
  exact hred

end RamanujanPetersson.CM
