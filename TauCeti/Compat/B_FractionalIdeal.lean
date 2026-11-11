/- Two facts about fractional ideals used by the TauCeti files that import this module: the span
   of a unit is a unit, and `1 ≠ 0` (as a `NeZero` instance). Newer Mathlib gets both from its
   bundled `FractionalIdeal.spanSingleton : P →*₀ FractionalIdeal S P`; at the pinned commit
   `spanSingleton` is a plain function. -/
module

public import Mathlib.RingTheory.FractionalIdeal.Operations

@[expose] public section

namespace FractionalIdeal

variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]
  [IsLocalization S P]

theorem isUnit_spanSingleton {x : P} (hx : IsUnit x) : IsUnit (spanSingleton S x) := by
  obtain ⟨u, rfl⟩ := hx
  refine isUnit_iff_exists_inv.mpr ⟨spanSingleton S ((u⁻¹ : Pˣ) : P), ?_⟩
  rw [spanSingleton_mul_spanSingleton, Units.mul_inv, spanSingleton_one]

instance [Nontrivial P] : NeZero (1 : FractionalIdeal S P) :=
  ⟨fun h ↦ by
    have h1 : (1 : P) ∈ (1 : FractionalIdeal S P) := (mem_one_iff S).mpr ⟨1, map_one _⟩
    rw [h, mem_zero_iff] at h1
    exact one_ne_zero h1⟩

end FractionalIdeal
