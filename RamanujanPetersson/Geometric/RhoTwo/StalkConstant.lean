module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.ConstantSystem
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.InverseImage
public import RamanujanPetersson.Weil.AlgebraicGeometry.EtaleCohomology.Trace.ConnectedComponentsCharpoly

/-!
# The inverse image of the constant `ℓ`-adic sheaf

For a morphism `f : X ⟶ Y` of the big étale site, `f⁻¹ ℤ_ℓ ≅ ℤ_ℓ`.

## Main definitions

* `inverseImageConstantSystemIso`: the isomorphism `f⁻¹ ℤ_ℓ ≅ ℤ_ℓ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale
  AlgebraicGeometry.Scheme Stacks.EtaleCohomology

universe u

namespace RamanujanPetersson

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]

/-- `f⁻¹` of the constant ℓ-adic sheaf is the constant ℓ-adic sheaf. -/
def inverseImageConstantSystemIso {X Y : B.Scheme} [IsNoetherian X.1] [IsNoetherian Y.1]
    [QuasiSeparatedSpace X.1] [QuasiSeparatedSpace Y.1] (f : X ⟶ Y) :
    LAdicSheaf.inverseImage f (LAdicSheaf.constantSystem B Y ℓ) ≅
      LAdicSheaf.constantSystem B X ℓ :=
  (asIso (Weil.constantSystemToInverseImage f ℓ)).symm

end RamanujanPetersson
