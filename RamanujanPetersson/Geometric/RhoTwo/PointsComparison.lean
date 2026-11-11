module

public import RamanujanPetersson.EllipticSums
public import RamanujanPetersson.Geometric.RhoTwo.PointsComparison.Basic
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamily
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount

/-!
# Rational points of the scheme `projOf W` and Mathlib's `W.toAffine.Point`

For an elliptic Weierstrass curve `W` over a field `K`, the `K`-points of the projective plane
cubic `projOf W` over `K` are the affine solutions together with the point at infinity, that is,
Mathlib's `W.toAffine.Point` (which includes `0`).

## Main results

* `natCard_fieldValuedPoints_projectionOf`: for `K` finite, `#(projOf W)(K) = #W.toAffine.Point`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ModuliEllipticCurves.Weierstrass Stacks.EtaleCohomology

namespace RamanujanPetersson

/-- For an elliptic Weierstrass curve `W` over a finite field `K`, the number of `K`-points of
`projOf W` over `K` is the number of points of `W.toAffine.Point`. -/
theorem natCard_fieldValuedPoints_projectionOf {K : Type} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card (fieldValuedPoints (projectionOf W) K) = Nat.card W.toAffine.Point :=
  (Nat.card_congr (Equiv.ofBijective _ (PtsCmp.toPts_bijective W W.isUnit_Δ.ne_zero))).symm

end RamanujanPetersson
