module

public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.Family
public import RamanujanPetersson.Geometric.RhoTwo.LisseGeneric
public import RamanujanPetersson.Geometric.RhoTwo.LisseConstant

/-!
# The sheaf `R¹π_! ℤ_ℓ` is lisse

For a prime `ℓ ≠ p`, the `ℓ`-adic sheaf `R¹π_! ℤ_ℓ` of the family `π : E → U_g` of an elliptic
curve over `baseRing g` is lisse: since `π` is proper and smooth and `ℓ` is invertible on `U_g`,
the higher direct images of the constant sheaf `ℤ/ℓ` along `π` are locally constant of finite type
(Stacks Project, Tag 0GLI).

## Main results

* `isLisse_rFamSheaf`: `rFamSheaf C ℓ` is lisse for `ℓ ≠ p`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]
  (C : WeierstrassCurve (baseRing g)) [C.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- For a prime `ℓ ≠ p`, the `ℓ`-adic sheaf `rFamSheaf C ℓ = R¹π_! ℤ_ℓ` is lisse. -/
theorem isLisse_rFamSheaf [Fact (ℓ ≠ p)] : (rFamSheaf C ℓ).IsLisse := by
  unfold rFamSheaf
  refine LAdicSheaf.isLisse_higherDirectImageShriek_of_levelZero _ _ _ _ _ (fun s => ?_) 1
  haveI : Smooth ((baseSite g).inclusion.map (rFamSiteHom C)) :=
    SmoothOfRelativeDimension.smooth 1 (rFamHom C)
  refine isFiniteTypeLocallyConstant_lowerShriekHomology_ofProper _ ℤ_[ℓ] _ ?_ ?_ s
  · exact isFiniteTypeLocallyConstant_padicTower_torsionFreeModel_of_levels (B := baseSite g)
      (X := rFamObj C) (ℓ := ℓ) _
      (fun m => isFiniteLocallyConstant_level_constantSystem (B := baseSite g)
        (X := rFamObj C) (ℓ := ℓ) m) _ 0
  · intro x
    refine ⟨ℓ, (Fact.out : ℓ.Prime).pos, Or.inr ?_, fun a => stalk_nsmul_eq_zero _ ℓ ?_ x a⟩
    · rw [ringChar_residueField_of_hom p
        ((rFamHom C) ≫ baseHom g) x]
      exact (Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).2
        (Fact.out : ℓ ≠ p)
    · simpa using LAdicSheaf.padicTower_annihilated (baseSite g) (rFamObj C) ℓ _ 0

end RamanujanPeterssonGeneral
