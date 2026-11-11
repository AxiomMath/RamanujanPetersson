module

public import RamanujanPetersson.Modular.Deuring.IsoClass

/-!
# Sizes of scaling orbits

The orbit of `(a, b) ∈ F × F` under the scaling action `u • (a, b) = (u⁴ a, u⁶ b)` of `Fˣ` has
`(#F - 1) / autCard (a, b)` elements.

## Main results

* `orbit_card_mul_autCard`: the size of the scaling orbit of `x` times `autCard x` is `#F - 1`.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Orbit–stabilizer for the scaling action: the orbit `{scaleAB u x | u ∈ Fˣ}` has
`(#F - 1) / autCard x` elements, i.e. its size times `autCard x` is `#F - 1`. -/
theorem orbit_card_mul_autCard (x : F × F) :
    #(Finset.univ.image (fun u : Fˣ => scaleAB u x)) * autCard x = Fintype.card F - 1 := by
  classical
  let : SMul Fˣ (F × F) := ⟨scaleAB⟩
  let : MulAction Fˣ (F × F) := scaleAction
  have hset : (MulAction.orbit Fˣ x : Set (F × F)) =
      ↑(Finset.univ.image (fun u : Fˣ => scaleAB u x)) := by
    ext y
    simp [MulAction.mem_orbit_iff, eq_comm]
    rfl
  have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Fˣ x
  simp only [← Nat.card_eq_fintype_card] at h1
  have hc1 : Nat.card (MulAction.orbit Fˣ x) =
      #(Finset.univ.image (fun u : Fˣ => scaleAB u x)) := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hc2 : Nat.card (MulAction.stabilizer Fˣ x) = autCard x := by
    rw [Nat.card_eq_fintype_card, autCard]
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => MulAction.mem_stabilizer_iff)
  have e : #(Finset.univ.image (fun u : Fˣ => scaleAB u x)) * autCard x = Nat.card Fˣ := by
    rw [← hc1, ← hc2]; exact h1
  rw [e, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units]

end RamanujanPetersson.SS3
