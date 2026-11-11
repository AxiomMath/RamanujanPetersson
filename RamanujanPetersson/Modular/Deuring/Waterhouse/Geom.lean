module

public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import RamanujanPetersson.Modular.Deuring.Tate.LocalTate
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separable

/-!
# Points over `Ω = F̄`, the action of `Hom`, and geometric kernels

For curves `W, W'` over a finite field `F` and `Ω = AlgebraicClosure F`, `GeomPt W` is the group
`W(Ω)`, `act α` is the action of `α : Hom W W'` on `Ω`-points (the point map of the base change
`α_Ω`), and `geomKer φ = ker (φ_Ω)(Ω)`.

## Main definitions

* `GeomPt`: the group `W(Ω)`.
* `act`: the action of `α : Hom W W'` on `Ω`-points, as an additive map.
* `geomKer`: the `Ω`-points killed by an isogeny.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Waterhouse

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The group `W(Ω)` of points of `W` over `Ω = AlgebraicClosure F`. -/
abbrev GeomPt (W : WeierstrassCurve F) : Type _ :=
  (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point

variable [DecidableEq (AlgebraicClosure F)]

/-- The action of `α ∈ Hom(W, W')` on `Ω`-points, as an additive map. -/
def act {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (α : Hom W.toAffine W'.toAffine) : GeomPt W →+ GeomPt W' :=
  (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom

/-- The geometric kernel of an isogeny: the `Ω`-points it kills. -/
def geomKer {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (φ : Isogeny W.toAffine W'.toAffine) : AddSubgroup (GeomPt W) :=
  (act (Hom.ofIsogeny φ)).ker

end RamanujanPetersson.Waterhouse
