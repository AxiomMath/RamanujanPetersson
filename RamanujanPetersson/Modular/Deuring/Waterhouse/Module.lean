module

public import RamanujanPetersson.Modular.Deuring.Waterhouse.Geom

/-!
# `W(Ω)` as a module over `End_F(W)`

The action `act` of morphisms on `Ω`-points, `Ω = F̄`, is additive in the morphism and compatible
with composition, so `End_F(W)` acts on `W(Ω)` through a ring homomorphism
`End_F(W) →+* AddMonoid.End W(Ω)`.

## Main definitions

* `actEnd`: the ring homomorphism `End_F(W) →+* AddMonoid.End W(Ω)`.

## Main results

* `act_add`: `act (α + β) = act α + act β`.
* `act_zsmul`: `act (n • α) = n • act α`.
* `act_comp`: `act (g ∘ f) = act g ∘ act f`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Waterhouse

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

/-- `End_F(W)` acts on `W(Ω)` by ring endomorphisms of the additive group. -/
def actEnd (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom W.toAffine W.toAffine →+* AddMonoid.End (GeomPt W) where
  toFun α := act α
  map_one' := by
    ext P
    change (Hom.pointMapHom ((1 : Hom W.toAffine W.toAffine).map _)) P = P
    rw [Hom.map_one, Hom.pointMapHom_apply, Hom.one_def, Hom.id_pointMap]
  map_mul' α β := by
    ext P
    change (Hom.pointMapHom ((α * β).map _)) P =
      (Hom.pointMapHom (α.map _)) ((Hom.pointMapHom (β.map _)) P)
    rw [Hom.mul_def, Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.pointMapHom_apply, Hom.comp_pointMap]
  map_zero' := by
    ext P
    change (Hom.pointMapHom ((0 : Hom W.toAffine W.toAffine).map _)) P = 0
    rw [Hom.zero_map, Hom.pointMapHom_apply, Hom.zero_pointMap]
  map_add' α β := by
    ext P
    change (Hom.pointMapHom ((α + β).map _)) P =
      (Hom.pointMapHom (α.map _)) P + (Hom.pointMapHom (β.map _)) P
    rw [Hom.map_add, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.add_pointMap]

omit [Fintype F] [DecidableEq F] in
/-- `act (α + β) P = act α P + act β P`. -/
theorem act_add {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (α β : Hom W.toAffine W'.toAffine) (P : GeomPt W) :
    act (α + β) P = act α P + act β P := by
  change (Hom.pointMapHom ((α + β).map _)) P = (Hom.pointMapHom (α.map _)) P +
    (Hom.pointMapHom (β.map _)) P
  rw [Hom.map_add, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.add_pointMap]

omit [Fintype F] [DecidableEq F] in
/-- `act (n • α) P = n • act α P` for `n ∈ ℤ`. -/
theorem act_zsmul {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (n : ℤ) (α : Hom W.toAffine W'.toAffine) (P : GeomPt W) :
    act (n • α) P = n • act α P := by
  change (Hom.pointMapHom ((n • α).map _)) P = n • (Hom.pointMapHom (α.map _)) P
  rw [Hom.map_zsmul, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.zsmul_pointMap]

omit [Fintype F] [DecidableEq F] in
/-- `act (g ∘ f) P = act g (act f P)`. -/
theorem act_comp {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (g : Hom B.toAffine C.toAffine) (f : Hom A.toAffine B.toAffine) (P : GeomPt A) :
    act (g.comp f) P = act g (act f P) := by
  change (Hom.pointMapHom ((g.comp f).map _)) P = (Hom.pointMapHom (g.map _))
    ((Hom.pointMapHom (f.map _)) P)
  rw [Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.comp_pointMap]

end RamanujanPetersson.Waterhouse
