module

public import RamanujanPetersson.Nebentypus.CharacterProjector
public import Mathlib.LinearAlgebra.PID

/-!
# The trace of an operator on the `χ`-isotypic part

Let `D` be an action of `(ℤ/Nℤ)ˣ` on a finite-dimensional complex vector space `V`, `χ` a Dirichlet
character mod `N`, and `A` an endomorphism of `V` commuting with every `D a`. The trace of `A` on
the `χ`-isotypic part `characterIsotypic χ D` is `|(ℤ/Nℤ)ˣ|⁻¹ ∑_a χ(a)⁻¹ tr (A ∘ D a)`.

## Main results

* `characterProjector_trace_restrict`: the trace of `A` on `characterIsotypic χ D` is the trace of
  `A ∘ characterProjector χ D` on `V`.
* `characterProjector_trace`: the trace formula above.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

noncomputable section

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The finite group `(ZMod N)ˣ` as a `Fintype`. -/
local instance unitsFintype : Fintype (ZMod N)ˣ :=
  Fintype.ofFinite (ZMod N)ˣ

/-- If `A` commutes with every `D a`, the trace of `A` on `characterIsotypic χ D` is the trace of
`A ∘ characterProjector χ D` on `V`. -/
lemma characterProjector_trace_restrict [FiniteDimensional ℂ V]
    (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) (A : Module.End ℂ V)
    (hcomm : ∀ a, Commute A (D a)) :
    LinearMap.trace ℂ (characterIsotypic χ D)
        (A.restrict (characterIsotypic_mapsTo χ D A hcomm)) =
      LinearMap.trace ℂ V (A.comp (characterProjector χ D)) := by
  let W := characterIsotypic χ D
  have hAP (x : V) : (A.comp (characterProjector χ D)) x ∈ W :=
    characterIsotypic_mapsTo χ D A hcomm
      (characterProjector_apply_mem χ D x)
  have hWW : Set.MapsTo (A.comp (characterProjector χ D)) W W :=
    fun x _ => hAP x
  have hres :
      (A.comp (characterProjector χ D)).restrict hWW =
        A.restrict (characterIsotypic_mapsTo χ D A hcomm) := by
    ext x
    change A (characterProjector χ D (x : V)) = A x
    rw [characterProjector_apply_of_mem χ D x.property]
  rw [← hres]
  exact LinearMap.trace_restrict_eq_of_forall_mem W
    (A.comp (characterProjector χ D)) hAP hWW

/-- If `A` commutes with every `D a`, the trace of `A` on `characterIsotypic χ D` is
`|(ZMod N)ˣ|⁻¹ ∑_a χ(a)⁻¹ tr (A ∘ D a)`. -/
lemma characterProjector_trace [FiniteDimensional ℂ V]
    (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) (A : Module.End ℂ V)
    (hcomm : ∀ a, Commute A (D a)) :
    LinearMap.trace ℂ (characterIsotypic χ D)
        (A.restrict (characterIsotypic_mapsTo χ D A hcomm)) =
      ((Nat.card (ZMod N)ˣ : ℂ)⁻¹) *
        ∑ a : (ZMod N)ˣ,
          (χ (a : ZMod N))⁻¹ * LinearMap.trace ℂ V (A.comp (D a)) := by
  calc
    _ = LinearMap.trace ℂ V (A.comp (characterProjector χ D)) :=
      characterProjector_trace_restrict χ D A hcomm
    _ = _ := by
      simp [characterProjector, Representation.averageMap, GroupAlgebra.average,
        twistedRepresentation, LinearMap.comp_smul]
      change
        ((LinearMap.trace ℂ V).comp ((LinearMap.llcomp ℂ V V V) A))
            (∑ a : (ZMod N)ˣ, (χ (a : ZMod N))⁻¹ • D a) =
          ∑ a : (ZMod N)ˣ,
            (χ (a : ZMod N))⁻¹ * LinearMap.trace ℂ V (A.comp (D a))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul]
      rfl

end

end RamanujanPeterssonNebentypus
