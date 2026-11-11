module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-!
# A relation on points is a relation in `End`

Over a separably closed field a TauCeti endomorphism is determined by its point map
(`TauCeti.Isogeny.Hom.ext_pointMap_of_prime_zsmul_eq_zero` / `eq_of_infinite_setOf_pointMap_eq`),
and the point map is a ring homomorphism to `AddMonoid.End` (`add_pointMap`, `zsmul_pointMap`,
`comp_pointMap`, `id_pointMap`, `Hom.mul_def`).

## Main results

* `CM.hom_relation_of_pointMap`: `f(f P) - a f(P) + b P = 0` for all `P` gives `f² - af + b = 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

/-- Over a separably closed field, if an endomorphism `f` of an elliptic curve satisfies
`f(f P) - a f(P) + b P = 0` for every point `P`, then `f * f - a • f + b • 1 = 0` in `Hom W W`. -/
theorem hom_relation_of_pointMap {F : Type*} [Field F] [IsSepClosed F] [DecidableEq F]
    {W : WeierstrassCurve.Affine F} [W.IsElliptic] (f : TauCeti.Isogeny.Hom W W) (a b : ℤ)
    (h : ∀ P, f.pointMap (f.pointMap P) - a • f.pointMap P + b • P = 0) :
    f * f - a • f + b • (1 : TauCeti.Isogeny.Hom W W) = 0 := by
  refine TauCeti.Isogeny.Hom.ext_pointMap_of_prime_zsmul_eq_zero fun _ _ _ P _ => ?_
  rw [TauCeti.Isogeny.Hom.zero_pointMap]
  simp only [TauCeti.Isogeny.Hom.add_pointMap, TauCeti.Isogeny.Hom.sub_pointMap,
    TauCeti.Isogeny.Hom.zsmul_pointMap, TauCeti.Isogeny.Hom.mul_def,
    TauCeti.Isogeny.Hom.comp_pointMap, TauCeti.Isogeny.Hom.one_def,
    TauCeti.Isogeny.Hom.id_pointMap]
  exact h P

end RamanujanPetersson.CM
