module

public import RamanujanPetersson.Nebentypus.CharacterProjector
public import Mathlib.LinearAlgebra.Projection

/-!
# The `χ`-isotypic part as a direct summand

For an action `D` of `(ℤ/Nℤ)ˣ` on a complex vector space and a Dirichlet character `χ` mod `N`, the
range and the kernel of the projector `characterProjector χ D` are complementary, and every
endomorphism commuting with all `D a` preserves the range.

## Main results

* `characterProjector_isCompl`: the range and the kernel of `characterProjector χ D` are
  complementary subspaces.
* `characterProjector_range_mapsTo`: an endomorphism commuting with every `D a` maps the range of
  `characterProjector χ D` into itself.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The range and the kernel of `characterProjector χ D` are complementary subspaces of `V`. -/
theorem characterProjector_isCompl (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) :
    IsCompl (LinearMap.range (characterProjector χ D))
      (LinearMap.ker (characterProjector χ D)) := by
  apply LinearMap.IsIdempotentElem.isCompl
  change (characterProjector χ D).comp (characterProjector χ D) =
    characterProjector χ D
  exact characterProjector_idempotent χ D

/-- An endomorphism `A` of `V` commuting with every `D a` maps the range of
`characterProjector χ D` into itself. -/
theorem characterProjector_range_mapsTo (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) (A : Module.End ℂ V)
    (hcomm : ∀ a, Commute A (D a)) :
    Set.MapsTo A (LinearMap.range (characterProjector χ D))
      (LinearMap.range (characterProjector χ D)) := by
  rw [characterProjector_range χ D]
  exact characterIsotypic_mapsTo χ D A hcomm

end RamanujanPeterssonNebentypus
