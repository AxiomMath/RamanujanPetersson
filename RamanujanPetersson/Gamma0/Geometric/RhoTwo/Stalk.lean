module

public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.Fibre
public import RamanujanPetersson.Geometric.RhoTwo.StalkConstant
public import RamanujanPetersson.Geometric.RhoTwo.StalkIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly

/-!
# The stalk Frobenius of `R¹π_! ℤ_ℓ` is the Frobenius on `H¹` of the fibre

For a prime `ℓ ≠ p` and a closed point `y` of `U_g`, the Frobenius at `y` acting on the rational
stalk of `R¹π_! ℤ_ℓ` has the same characteristic polynomial as the geometric Frobenius of `κ(y)` on
`H¹(E_ȳ, ℚ_ℓ)` (proper base change: the inverse image to `E_y` of the constant sheaf on `E` is the
constant sheaf, compatibly with Frobenius).

## Main results

* `charpoly_rationalStalkFrobenius_rFamSheaf`: the stalk Frobenius of `rFamSheaf C ℓ` at `y` and
  `rFibFrob C ℓ y` have the same characteristic polynomial.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]
  (C : WeierstrassCurve (baseRing g)) [C.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- For a prime `ℓ ≠ p` and a closed point `y` of `base g`, the rational stalk Frobenius of
`rFamSheaf C ℓ` at `y` has the same characteristic polynomial as `rFibFrob C ℓ y`. -/
theorem charpoly_rationalStalkFrobenius_rFamSheaf [Fact (ℓ ≠ p)] (y : closedPoints (base g)) :
    (LAdicSheaf.rationalStalkFrobenius (baseSite g) (baseObj g) ℓ (rFamSheaf C ℓ) y.1
        (finite_rRes y)).charpoly = (rFibFrob C ℓ y).charpoly := by
  have hstalk := LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek (baseSite g) ℓ
    (lowerShriekConstructibilityInput (baseSite g))
    (by
      intro U W _ _ gg _ _ _ jg k _ _ fW _ _ _ jW kbar _ _ p' q' _ _ hcard
      exact LAdicSheaf.lerayFrobeniusComparison (baseSite g) ℓ gg jg fW jW kbar p' q' hcard)
  haveI : IsNoetherian (((baseSite g).inclusion.map (rFamSiteHom C)).fiber y.1) :=
    isNoetherian_rFib C y
  obtain ⟨jw, hjw⟩ := hstalk (ZMod p) (rFamObj C) (baseObj g) (rFamSiteHom C)
    (rFamCompactification C) (baseHom g) y (rFib_contains C y) (AlgebraicClosure (rRes y)) p
    (residueDegree (baseHom g) y.1) (card_rRes y)
  let ι : rFibObj C y ⟶ rFamObj C := ObjectProperty.homMk ((rFamHom C).fiberι y.1)
  let e := inverseImageConstantSystemIso (baseSite g) ℓ ι
  haveI hC : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (baseSite g) (rFibObj C y) ℓ
        (rFibHom C y) (CompactificationOf.ofProper (rFibHom C y)) (AlgebraicClosure (rRes y))
        (LAdicSheaf.constantSystem (baseSite g) (rFibObj C y) ℓ) ((1 : ℕ) : ℤ)) :=
    inferInstanceAs (FiniteDimensional ℚ_[ℓ] (rFibH1 C ℓ y))
  haveI hP : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (baseSite g) (rFibObj C y) ℓ
        (rFibHom C y) (CompactificationOf.ofProper _) (AlgebraicClosure (rRes y))
        (LAdicSheaf.inverseImage ι (LAdicSheaf.constantSystem (baseSite g) (rFamObj C) ℓ)) ((1 : ℕ) : ℤ)) :=
    finiteDimensional_of_iso (baseSite g) ℓ (rFibObj C y) (rFibHom C y) _ (AlgebraicClosure (rRes y))
      e.symm ((1 : ℕ) : ℤ)
  haveI hJ : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (baseSite g) (rFibObj C y) ℓ
        (rFibHom C y) jw (AlgebraicClosure (rRes y))
        (LAdicSheaf.inverseImage ι (LAdicSheaf.constantSystem (baseSite g) (rFamObj C) ℓ)) ((1 : ℕ) : ℤ)) :=
    finiteDimensional_of_compactification (baseSite g) ℓ (rFibObj C y) (rFibHom C y)
      (AlgebraicClosure (rRes y)) (CompactificationOf.ofProper (rFibHom C y)) jw _ ((1 : ℕ) : ℤ)
  refine (@hjw (LAdicSheaf.constantSystem (baseSite g) (rFamObj C) ℓ) 1 hJ).trans ?_
  have h2 := LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_compactification
    (baseSite g) ℓ (rFibHom C y) (AlgebraicClosure (rRes y)) p (residueDegree (baseHom g) y.1)
    (card_rRes y) jw (CompactificationOf.ofProper (rFibHom C y))
    (LAdicSheaf.inverseImage ι (LAdicSheaf.constantSystem (baseSite g) (rFamObj C) ℓ))
    ((1 : ℕ) : ℤ)
  have h3 := charpoly_frobenius_of_iso (baseSite g) ℓ (rFibObj C y) (rFibHom C y)
    (CompactificationOf.ofProper (rFibHom C y)) (AlgebraicClosure (rRes y)) p
    (residueDegree (baseHom g) y.1) (card_rRes y) e ((1 : ℕ) : ℤ)
  exact (h2.trans h3 :)

end RamanujanPeterssonGeneral
