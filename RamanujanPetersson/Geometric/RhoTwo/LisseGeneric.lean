module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothProperHigherDirectImageLocallyConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FiniteComposition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LowerShriekLocallyConstantClosure

/-!
# Higher direct images with proper support along a smooth proper morphism

For `f : X → S` smooth and proper, a Noetherian ring `Λ`, and a locally constant sheaf `F` of
finite type of `Λ`-modules on `X_ét` whose stalks are killed by an integer prime to the residue
characteristics, every `Rˢ f_! F`, computed through the trivial compactification of `f`, is locally
constant of finite type.

## Main results

* `isFiniteTypeLocallyConstant_lowerShriekHomology_ofProper`: `Rˢ f_! F` is locally constant of
  finite type.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

set_option maxHeartbeats 400000 in
/-- For `f : X → S` smooth and proper, `Λ` Noetherian, and `F` a locally constant sheaf of finite
type of `Λ`-modules on `X_ét` whose stalks are killed by some `n > 0` prime to the residue
characteristics, each `Rˢ f_! F` (for the trivial compactification of `f`) is locally constant of
finite type. -/
theorem isFiniteTypeLocallyConstant_lowerShriekHomology_ofProper {X S : Scheme.{0}} (f : X ⟶ S)
    [Smooth f] [IsProper f] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
    (F : EtaleModules.{0, 0} Λ X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{0, 1, 0}
      X.smallEtaleTopology Λ F)
    (htors : ∀ x : GeometricPoint X, ∃ n : ℕ, 0 < n ∧
      (ringChar x.residueField = 0 ∨ n.Coprime (ringChar x.residueField)) ∧
      ∀ a : (smallEtaleStalkAb x.hom).obj ((etaleModuleForget Λ X).obj F), n • a = 0)
    (s : ℤ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{0, 1, 0}
      S.smallEtaleTopology Λ ((lowerShriekHomology Λ f (CompactificationOf.ofProper f) s).obj F) := by
  let P : ObjectProperty (EtaleModules.{0, 0} Λ S) :=
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{0, 1, 0} S.smallEtaleTopology Λ
  change P _
  refine P.prop_of_iso
    ((DerivedCategory.Plus.homologyFunctor _ s).mapIso
      ((derivedLowerShriekOfProperIso Λ f).app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))).symm ?_
  rcases lt_or_ge s 0 with hs | hs
  · exact P.prop_of_isZero
      ((etaleModuleDirectImage.{0, 0} Λ f).isZero_rightDerivedPlus_of_neg _ s hs)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    refine P.prop_of_iso
      ((Stacks.DerivedIndexing.rightDerivedIso (etaleModuleDirectImage.{0, 0} Λ f) n).app F) ?_
    exact isFiniteTypeLocallyConstantModuleSheaf_rightDerived_of_smooth_of_isProper f Λ F hF htors n

end RamanujanPetersson
