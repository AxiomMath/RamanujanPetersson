module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Duality for a perfect symmetric pairing on a finite abelian group

Let `G` be a finite commutative group and `Φ : G →* (G →* ℂˣ)` an injective homomorphism (a perfect
pairing `G × G → ℂˣ`). For a subgroup `H`, the perpendicular `perp Φ H = {g | ∀ h ∈ H, Φ g h = 1}`
has `#(perp Φ H) = #(G ⧸ H)`, and if the pairing is symmetric, `H` is the perpendicular of
`perp Φ H`.

## Main definitions

* `perp`: the perpendicular of a subgroup with respect to `Φ`.

## Main results

* `Φ_surjective`: an injective `Φ : G →* (G →* ℂˣ)` is surjective.
* `card_perp`: `Nat.card (perp Φ H) = Nat.card (G ⧸ H)`.
* `mem_iff_forall_perp`: for symmetric `Φ`, `x ∈ H ↔ ∀ g ∈ perp Φ H, Φ x g = 1`.
-/

@[expose] public section

namespace RamanujanPetersson

variable {G : Type*} [CommGroup G] [Finite G]

/-- The perpendicular `{g | ∀ h ∈ H, Φ g h = 1}` of the subgroup `H` with respect to `Φ`. -/
def perp (Φ : G →* (G →* ℂˣ)) (H : Subgroup G) : Subgroup G where
  carrier := {g | ∀ h ∈ H, Φ g h = 1}
  one_mem' := fun h _ => by simp
  mul_mem' := fun {a b} ha hb h hh => by simp [ha h hh, hb h hh]
  inv_mem' := fun {a} ha h hh => by simp [ha h hh]

/-- An injective homomorphism `Φ : G →* (G →* ℂˣ)` from a finite commutative group `G` is
surjective. -/
theorem Φ_surjective (Φ : G →* (G →* ℂˣ)) (hinj : Function.Injective Φ) :
    Function.Surjective Φ := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hc : Nat.card (G →* ℂˣ) = Nat.card G :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  have : Finite (G →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  exact (hinj.bijective_of_nat_card_le hc.le).2

/-- For injective `Φ`, `Nat.card (perp Φ H) = Nat.card (G ⧸ H)`. -/
theorem card_perp (Φ : G →* (G →* ℂˣ)) (hinj : Function.Injective Φ) (H : Subgroup G) :
    Nat.card (perp Φ H) = Nat.card (G ⧸ H) := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  rw [← CommGroup.card_domRestrictHom_ker ℂ H]
  have hsurj := Φ_surjective Φ hinj
  refine Nat.card_congr (Equiv.ofBijective (fun g => ⟨Φ g.1, ?_⟩) ⟨?_, ?_⟩)
  · rw [MonoidHom.mem_ker]
    ext ⟨h, hh⟩
    simpa using g.2 h hh
  · intro g g' hgg
    exact Subtype.ext (hinj (congrArg Subtype.val hgg))
  · rintro ⟨φ, hφ⟩
    obtain ⟨g, rfl⟩ := hsurj φ
    refine ⟨⟨g, fun h hh => ?_⟩, rfl⟩
    have := congrArg (fun f => f ⟨h, hh⟩) (MonoidHom.mem_ker.1 hφ)
    simpa using this

/-- For injective `Φ` with `Φ g h = Φ h g` for all `g, h`, an element `x` lies in `H` iff
`Φ x g = 1` for every `g ∈ perp Φ H`. -/
theorem mem_iff_forall_perp (Φ : G →* (G →* ℂˣ)) (hinj : Function.Injective Φ)
    (hsymm : ∀ g h, Φ g h = Φ h g) (H : Subgroup G) (x : G) :
    x ∈ H ↔ ∀ g ∈ perp Φ H, Φ x g = 1 := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hsurj := Φ_surjective Φ hinj
  constructor
  · intro hx g hg
    rw [hsymm]; exact hg x hx
  · intro hx
    rw [← CommGroup.forall_monoidHom_apply_eq_one_iff ℂ H x]
    intro φ hφ
    obtain ⟨g, rfl⟩ := hsurj φ
    rw [hsymm]
    exact hx g hφ

end RamanujanPetersson
