module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.RootsOfUnityCurvesFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleCoefficientLift
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.DenseSubsiteCohomology

/-!
# Cohomology of `ℤ/n` on two models of the small étale site

The cohomology of the constant sheaf `ℤ/n` on Mathlib's small étale site of `Z` (coefficients
`AddCommGrpCat.{1}`) is isomorphic to its cohomology on the small étale site of `Z` bounded by the
big étale site `B` (Stacks, Tag 021B; coefficients `AddCommGrpCat.{0}`).

## Main definitions

* `boundedToMathlibAddEquiv`: the isomorphism at coefficients `AddCommGrpCat.{0}`.
* `constantZModUliftIso`: the constant sheaf `ULift ℤ/n` at coefficients `.{1}` as the universe
  lift of the one at `.{0}`.
* `mathlibToBoundedAddEquiv`: the isomorphism at coefficients `AddCommGrpCat.{1}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace RamanujanPetersson

variable (B : BigEtaleSite.{0}) (Z : Scheme.{0}) (hZ : B.Contains Z) (n : ℕ)

/-- The cohomology of the constant sheaf `ℤ/n` on Mathlib's small étale site of `Z` is isomorphic
to its cohomology on the small étale site of `Z` bounded by `B`, at coefficients
`AddCommGrpCat.{0}`. -/
def boundedToMathlibAddEquiv
    [HasExt.{0} (Sheaf (SmallEtale.topology B Z hZ) AddCommGrpCat.{0})]
    [HasExt.{0} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{0})] (q : ℕ) :
    Sheaf.H.{0} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift.{0} (ZMod n)))) q ≃+
      Sheaf.H.{0} (smallEtaleConstantZModSheaf B Z hZ n) q := by
  haveI : HasSheafify Z.smallEtaleTopology AddCommGrpCat.{0} :=
    etaleSheaves_hasSheafify_of_univLE.{0, 0} Z
  haveI : (( SmallEtale.toEtaleSite B Z hZ).sheafPushforwardContinuous AddCommGrpCat.{0}
      (SmallEtale.topology B Z hZ) Z.smallEtaleTopology).IsEquivalence :=
    (SmallEtale.sheafEquiv B Z hZ AddCommGrpCat.{0}).symm.isEquivalence_functor
  refine (Stacks.Cohomology.DenseSubsite.hAddEquiv (SmallEtale.topology B Z hZ)
    Z.smallEtaleTopology (SmallEtale.toEtaleSite B Z hZ) _ q).trans ?_
  exact Stacks.Cohomology.CoefficientLift.sheafHIsoCongr.{0, 0}
    ((Stacks.Cohomology.DenseSubsite.constantSheafRestrictionIso (SmallEtale.topology B Z hZ)
      Z.smallEtaleTopology (SmallEtale.toEtaleSite B Z hZ)).app _) q

section Lift

open Stacks.Cohomology.CoefficientLift

/-- Étale sheaves of abelian groups in universe `0` on `Z` have sheafification. -/
local instance (Z : Scheme.{0}) : HasSheafify Z.smallEtaleTopology AddCommGrpCat.{0} :=
  etaleSheaves_hasSheafify_of_univLE.{0, 0} Z

/-- Étale sheaves of abelian groups in universe `1` on `Z` have sheafification. -/
local instance (Z : Scheme.{0}) : HasSheafify Z.smallEtaleTopology AddCommGrpCat.{1} :=
  etaleSheaves_hasSheafify_of_univLE.{0, 1} Z

/-- The universe lift `AddCommGrpCat.{0} ⥤ AddCommGrpCat.{1}` commutes with sheafification on the
small étale site of `Z`. -/
local instance (Z : Scheme.{0}) :
    Z.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{1, 0} :=
  (etaleUlift_properties.{0, 0, 1} Z).1

/-- Composition with the universe lift `AddCommGrpCat.{0} ⥤ AddCommGrpCat.{1}` preserves injective
étale sheaves on `Z`. -/
local instance (Z : Scheme.{0}) :
    (sheafCompose Z.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1, 0}).PreservesInjectiveObjects :=
  (etaleUlift_properties.{0, 0, 1} Z).2

/-- The constant sheaf `ULift ℤ/n` at coefficients `.{1}` is the lift of the one at `.{0}`. -/
def constantZModUliftIso (Z : Scheme.{0}) (n : ℕ) :
    (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n))) ≅
      (sheafCompose Z.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1, 0}).obj
        ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (ULift.{0} (ZMod n)))) := by
  let e : AddCommGrpCat.of (ULift.{1} (ZMod n)) ≅
      AddCommGrpCat.uliftFunctor.{1, 0}.obj (AddCommGrpCat.of (ULift.{0} (ZMod n))) :=
    AddEquiv.toAddCommGrpIso
      { toFun := fun x => ⟨⟨x.down⟩⟩
        invFun := fun x => ⟨x.down.down⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  exact (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).mapIso e ≪≫
    (sheafComposeNatIso Z.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1, 0}
      (sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{0})
      (sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{1})).app
      ((Functor.const Z.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} (ZMod n))))

end Lift

/-- The cohomology of the constant sheaf `ℤ/n` on Mathlib's small étale site of `Z` (at
coefficients `AddCommGrpCat.{1}`, `Ext` universe `1`) is isomorphic to its cohomology on the small
étale site of `Z` bounded by `B` (Stacks, Tag 021B). -/
def mathlibToBoundedAddEquiv [HasExt.{1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{1})] (q : ℕ) :
    haveI : HasExt.{0} (Sheaf (SmallEtale.topology B Z hZ) AddCommGrpCat.{0}) :=
      IsGrothendieckAbelian.hasExt _
    Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n)))) q ≃+
      Sheaf.H.{0} (smallEtaleConstantZModSheaf B Z hZ n) q :=
  haveI : HasExt.{0} (Sheaf (SmallEtale.topology B Z hZ) AddCommGrpCat.{0}) :=
    IsGrothendieckAbelian.hasExt _
  haveI : IsGrothendieckAbelian.{0} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{0}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Z AddCommGrpCat.{0}
  haveI : HasExt.{0} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{0}) :=
    IsGrothendieckAbelian.hasExt _
  haveI : HasSheafify Z.smallEtaleTopology AddCommGrpCat.{1} :=
    etaleSheaves_hasSheafify_of_univLE.{0, 1} Z
  haveI : Z.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{1, 0} :=
    (etaleUlift_properties.{0, 0, 1} Z).1
  (Stacks.Cohomology.CoefficientLift.sheafHIsoCongr.{1, 1} (constantZModUliftIso Z n) q).trans
    ((smallEtaleSheafHUliftAddEquiv Z _ q).symm.trans (boundedToMathlibAddEquiv B Z hZ n q))

end RamanujanPetersson
