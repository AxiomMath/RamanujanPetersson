module

public import RamanujanPetersson.Geometric.RhoTwo.Family
public import RamanujanPetersson.Geometric.RhoTwo.LisseGeneric
public import RamanujanPetersson.Geometric.RhoTwo.LisseConstant

/-!
# `R¹π_! ℤ_ℓ` is lisse

For `ℓ ≠ p`, the sheaf `jFamSheaf p ℓ = R¹π_! ℤ_ℓ` of the `j`-family is lisse. It suffices that
every `Rˢπ_!` of the level zero `ℤ/ℓ` of the constant `ℓ`-adic sheaf is locally constant of finite
type. With the trivial compactification of the proper `π`, `Rˢπ_! = Rˢπ_*`, and the higher direct
images along a smooth proper morphism of a locally constant sheaf of finite type, with torsion
prime to the residue characteristics, are locally constant of finite type (Stacks, Tag 0GLI).

## Main results

* `isLisse_jFamSheaf`: `R¹π_! ℤ_ℓ` is lisse.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- For `ℓ ≠ p`, the sheaf `R¹π_! ℤ_ℓ` of the `j`-family on `U` is lisse. -/
theorem isLisse_jFamSheaf [Fact (ℓ ≠ p)] : (jFamSheaf p ℓ).IsLisse := by
  unfold jFamSheaf
  refine LAdicSheaf.isLisse_higherDirectImageShriek_of_levelZero _ _ _ _ _ (fun s => ?_) 1
  haveI : Smooth ((jLineSite p).inclusion.map (jFamSiteHom p)) :=
    SmoothOfRelativeDimension.smooth 1 (jFamHom p)
  refine isFiniteTypeLocallyConstant_lowerShriekHomology_ofProper _ ℤ_[ℓ] _ ?_ ?_ s
  · exact isFiniteTypeLocallyConstant_padicTower_torsionFreeModel_of_levels (B := jLineSite p)
      (X := jFamObj p) (ℓ := ℓ) _
      (fun m => isFiniteLocallyConstant_level_constantSystem (B := jLineSite p)
        (X := jFamObj p) (ℓ := ℓ) m) _ 0
  · intro x
    refine ⟨ℓ, (Fact.out : ℓ.Prime).pos, Or.inr ?_, fun a => stalk_nsmul_eq_zero _ ℓ ?_ x a⟩
    · rw [ringChar_residueField_of_hom p
        ((jFamHom p) ≫ jLineHom p) x]
      exact (Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).2
        (Fact.out : ℓ ≠ p)
    · simpa using LAdicSheaf.padicTower_annihilated (jLineSite p) (jFamObj p) ℓ _ 0

end RamanujanPetersson
