module

public import RamanujanPetersson.Geometric.Setup
public import RamanujanPetersson.Weil.FieldTheory.IsAlgClosed.Classification

/-!
# An embedding `ℚ_ℓ → ℂ`

The field `ℚ_ℓ` has at most the cardinality of the continuum, so the embedding `ℚ → ℂ` extends to a
ring homomorphism `ℚ_ℓ → ℂ`.

## Main results

* `nonempty_padic_ringHom_complex`: there is a ring homomorphism `ℚ_ℓ →+* ℂ`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- For a prime `ℓ`, there is a ring homomorphism `ℚ_ℓ →+* ℂ`. -/
theorem nonempty_padic_ringHom_complex (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (ℚ_[ℓ] →+* ℂ) :=
  let ⟨ι, _⟩ := RingHom.exists_comp_algebraMap_eq_of_countable (K := ℚ) (L := ℚ_[ℓ])
    (Padic.cardinalMk_le_continuum ℓ) (Rat.castHom ℂ)
  ⟨ι⟩

end RamanujanPetersson
