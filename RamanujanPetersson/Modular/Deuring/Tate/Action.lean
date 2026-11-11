module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.EndomorphismField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap

/-!
# The action of `End_F(E)` on `E(F̄)`

An endomorphism `α ∈ Hom W W` of an elliptic curve over `F` acts on the points of the base change
`W_{F̄}` to an algebraic closure through the point map of `α.map (algebraMap F F̄)`. This action is
a ring homomorphism `End_F(E) →+* AddMonoid.End E(F̄)`.

## Main definitions

* `EPts`: the points of the base change of `W` to `F̄`.
* `endAct`: the ring homomorphism `End_F(E) →+* AddMonoid.End E(F̄)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

variable {F : Type*} [Field F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

/-- The points of the base change of `W` to `F̄`. -/
abbrev EPts (W : WeierstrassCurve F) : Type _ :=
  (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point

/-- The action of `End_F(E)` on `E(F̄)`: the ring homomorphism sending `α` to the point map of its
base change to `F̄`. -/
def endAct (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom W.toAffine W.toAffine →+* AddMonoid.End (EPts W) where
  toFun α := (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom
  map_one' := by
    refine AddMonoidHom.ext fun P => ?_
    change (Hom.map (1 : Hom W.toAffine W.toAffine)
      (algebraMap F (AlgebraicClosure F))).pointMapHom P = P
    rw [Hom.one_def, Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]
  map_mul' α β := by
    refine AddMonoidHom.ext fun P => ?_
    change (Hom.map (α * β) (algebraMap F (AlgebraicClosure F))).pointMapHom P =
      (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom
        ((β.map (algebraMap F (AlgebraicClosure F))).pointMapHom P)
    rw [Hom.mul_def, Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.pointMapHom_apply, Hom.comp_pointMap]
  map_zero' := by
    refine AddMonoidHom.ext fun P => ?_
    change (Hom.map (0 : Hom W.toAffine W.toAffine)
      (algebraMap F (AlgebraicClosure F))).pointMapHom P = 0
    rw [Hom.zero_map, Hom.pointMapHom_apply, Hom.zero_pointMap]
  map_add' α β := by
    refine AddMonoidHom.ext fun P => ?_
    change (Hom.map (α + β) (algebraMap F (AlgebraicClosure F))).pointMapHom P =
      (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom P +
        (β.map (algebraMap F (AlgebraicClosure F))).pointMapHom P
    rw [Hom.map_add, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.add_pointMap]

omit [DecidableEq F] in
/-- `endAct W α` is the point map of the base change of `α` to `F̄`. -/
theorem endAct_apply (W : WeierstrassCurve F) [W.IsElliptic] (α : Hom W.toAffine W.toAffine)
    (P : EPts W) : endAct W α P = (α.map (algebraMap F (AlgebraicClosure F))).pointMap P :=
  Hom.pointMapHom_apply _ _

end RamanujanPetersson
