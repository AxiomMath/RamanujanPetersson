module

public import RamanujanPetersson.CuspFormCoeff
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.RepresentationTheory.Invariants

/-!
# The `χ`-isotypic part of a representation of `(ℤ/Nℤ)ˣ`

For an action `D` of `(ℤ/Nℤ)ˣ` on a complex vector space `V` and a Dirichlet character `χ` mod `N`:
the subspace of the `x` with `D a x = χ(a) x` for all `a`, and the averaging projector
`x ↦ |(ℤ/Nℤ)ˣ|⁻¹ ∑_a χ(a)⁻¹ D a x` onto it.

## Main definitions

* `twistedRepresentation`: the representation `a ↦ χ(a)⁻¹ D a`.
* `characterIsotypic`: the simultaneous `χ`-eigenspace of the operators `D a`.
* `characterProjector`: the averaging projector onto `characterIsotypic χ D`.

## Main results

* `characterProjector_range`: the range of `characterProjector χ D` is `characterIsotypic χ D`.
* `characterProjector_idempotent`: `characterProjector χ D` is idempotent.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

open scoped BigOperators

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The representation `a ↦ χ(a)⁻¹ D a` of `(ℤ/Nℤ)ˣ`: the diamond action `D` twisted by the inverse
of the Dirichlet character `χ`. -/
noncomputable def twistedRepresentation (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) :
    Representation ℂ (ZMod N)ˣ V where
  toFun a := (χ (a : ZMod N))⁻¹ • D a
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    simp [mul_smul]

/-- The simultaneous `χ`-eigenspace of an action `D` of `(ℤ/Nℤ)ˣ`: the `x` with `D a x = χ(a) x`
for every `a`. -/
noncomputable def characterIsotypic (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) : Submodule ℂ V :=
  ⨅ a : (ZMod N)ˣ, Module.End.eigenspace (D a) (χ (a : ZMod N))

/-- `x ∈ characterIsotypic χ D` iff `D a x = χ(a) x` for every `a ∈ (ℤ/Nℤ)ˣ`. -/
lemma mem_characterIsotypic_iff (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) (x : V) :
    x ∈ characterIsotypic χ D ↔
      ∀ a : (ZMod N)ˣ, D a x = χ (a : ZMod N) • x := by
  simp [characterIsotypic]

/-- The invariants of `twistedRepresentation χ D` are `characterIsotypic χ D`. -/
lemma twistedRepresentation_invariants (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) :
    (twistedRepresentation χ D).invariants = characterIsotypic χ D := by
  ext x
  rw [Representation.mem_invariants, mem_characterIsotypic_iff]
  constructor
  · intro hx a
    have hχ : χ (a : ZMod N) ≠ 0 := by
      intro ha
      have hnorm := χ.unit_norm_eq_one a
      rw [ha, norm_zero] at hnorm
      norm_num at hnorm
    have ha := hx a
    change (χ (a : ZMod N))⁻¹ • D a x = x at ha
    calc
      D a x = χ (a : ZMod N) • ((χ (a : ZMod N))⁻¹ • D a x) := by
        rw [smul_smul, mul_inv_cancel₀ hχ, one_smul]
      _ = χ (a : ZMod N) • x := by rw [ha]
  · intro hx a
    change (χ (a : ZMod N))⁻¹ • D a x = x
    rw [hx a, smul_smul]
    have hχ : χ (a : ZMod N) ≠ 0 := by
      intro ha
      have hnorm := χ.unit_norm_eq_one a
      rw [ha, norm_zero] at hnorm
      norm_num at hnorm
    rw [inv_mul_cancel₀ hχ, one_smul]

/-- An endomorphism commuting with every `D a` maps `characterIsotypic χ D` into itself. -/
lemma characterIsotypic_mapsTo (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) (A : Module.End ℂ V)
    (hcomm : ∀ a, Commute A (D a)) :
    Set.MapsTo A (characterIsotypic χ D) (characterIsotypic χ D) := by
  intro x hx
  change x ∈ characterIsotypic χ D at hx
  change A x ∈ characterIsotypic χ D
  rw [mem_characterIsotypic_iff] at hx ⊢
  intro a
  have hc := LinearMap.congr_fun (hcomm a).eq x
  simpa [hx a] using hc.symm

/-- `characterIsotypic χ D` is finite-dimensional if `V` is. -/
noncomputable instance characterIsotypic.instFiniteDimensional
    (χ : DirichletCharacter ℂ N) (D : (ZMod N)ˣ →* Module.End ℂ V)
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ (characterIsotypic χ D) :=
  FiniteDimensional.of_injective (characterIsotypic χ D).subtype
    (characterIsotypic χ D).injective_subtype

/-- The averaging endomorphism `x ↦ |(ℤ/Nℤ)ˣ|⁻¹ ∑_a χ(a)⁻¹ D a x` of `V`. -/
noncomputable def characterProjector (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) : Module.End ℂ V := by
  letI := Fintype.ofFinite (ZMod N)ˣ
  letI : Invertible (Fintype.card (ZMod N)ˣ : ℂ) :=
    invertibleOfNonzero (by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ZMod N)ˣ ≠ 0))
  exact (twistedRepresentation χ D).averageMap

/-- `characterProjector χ D` is the identity on `characterIsotypic χ D`. -/
lemma characterProjector_apply_of_mem (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) {x : V}
    (hx : x ∈ characterIsotypic χ D) : characterProjector χ D x = x := by
  classical
  letI := Fintype.ofFinite (ZMod N)ˣ
  letI : Invertible (Fintype.card (ZMod N)ˣ : ℂ) :=
    invertibleOfNonzero (by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ZMod N)ˣ ≠ 0))
  apply Representation.averageMap_id
  rwa [twistedRepresentation_invariants]

/-- `characterProjector χ D x ∈ characterIsotypic χ D` for every `x`. -/
lemma characterProjector_apply_mem (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) (x : V) :
    characterProjector χ D x ∈ characterIsotypic χ D := by
  classical
  letI := Fintype.ofFinite (ZMod N)ˣ
  letI : Invertible (Fintype.card (ZMod N)ˣ : ℂ) :=
    invertibleOfNonzero (by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ZMod N)ˣ ≠ 0))
  rw [← twistedRepresentation_invariants]
  exact Representation.averageMap_invariant (twistedRepresentation χ D) x

/-- `characterProjector χ D` is idempotent. -/
lemma characterProjector_idempotent (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) :
    (characterProjector χ D).comp (characterProjector χ D) =
      characterProjector χ D := by
  ext x
  exact characterProjector_apply_of_mem χ D
    (characterProjector_apply_mem χ D x)

/-- The range of `characterProjector χ D` is `characterIsotypic χ D`. -/
lemma characterProjector_range (χ : DirichletCharacter ℂ N)
    (D : (ZMod N)ˣ →* Module.End ℂ V) :
    LinearMap.range (characterProjector χ D) = characterIsotypic χ D := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    exact characterProjector_apply_mem χ D y
  · intro x hx
    exact ⟨x, characterProjector_apply_of_mem χ D hx⟩

end RamanujanPeterssonNebentypus
