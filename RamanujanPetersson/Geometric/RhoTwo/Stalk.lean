module

public import RamanujanPetersson.Geometric.RhoTwo.Fibre
public import RamanujanPetersson.Geometric.RhoTwo.StalkConstant
public import RamanujanPetersson.Geometric.RhoTwo.StalkIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly

/-!
# The stalk Frobenius of `R¹π_! ℤ_ℓ`

For `ℓ ≠ p` and a closed point `y` of `U`, the Frobenius at `y` on the stalk of `R¹π_! ℤ_ℓ` has the
same characteristic polynomial as the Frobenius on `H¹(E_ȳ, ℚ_ℓ)`: the stalk is the compactly
supported cohomology of the fibre `E_y` with coefficients in the inverse image of the constant
sheaf, which is the constant sheaf, compatibly with Frobenius, and the characteristic polynomial
does not depend on the compactification of the fibre.

## Main results

* `charpoly_rationalStalkFrobenius_jFamSheaf`: the two characteristic polynomials agree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- For `ℓ ≠ p` and a closed point `y` of `U`, the Frobenius at `y` on the stalk of `R¹π_! ℤ_ℓ` and
the Frobenius `jFibFrob ℓ y` on `H¹(E_ȳ, ℚ_ℓ)` have the same characteristic polynomial. -/
theorem charpoly_rationalStalkFrobenius_jFamSheaf [Fact (ℓ ≠ p)] (y : closedPoints (jLine p)) :
    (LAdicSheaf.rationalStalkFrobenius (jLineSite p) (jLineObj p) ℓ (jFamSheaf p ℓ) y.1
        (finite_jRes y)).charpoly = (jFibFrob ℓ y).charpoly := by
  have hstalk := LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek (jLineSite p) ℓ
    (lowerShriekConstructibilityInput (jLineSite p))
    (by
      intro U W _ _ g _ _ _ jg k _ _ fW _ _ _ jW kbar _ _ p' q' _ _ hcard
      exact LAdicSheaf.lerayFrobeniusComparison (jLineSite p) ℓ g jg fW jW kbar p' q' hcard)
  haveI : IsNoetherian (((jLineSite p).inclusion.map (jFamSiteHom p)).fiber y.1) :=
    isNoetherian_jFib y
  obtain ⟨jw, hjw⟩ := hstalk (ZMod p) (jFamObj p) (jLineObj p) (jFamSiteHom p)
    (jFamCompactification p) (jLineHom p) y (jFib_contains y) (AlgebraicClosure (jRes y)) p
    (residueDegree (jLineHom p) y.1) (card_jRes y)
  let ι : jFibObj y ⟶ jFamObj p := ObjectProperty.homMk ((jFamHom p).fiberι y.1)
  let e := inverseImageConstantSystemIso (jLineSite p) ℓ ι
  haveI hC : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jFibObj y) ℓ
        (jFibHom y) (CompactificationOf.ofProper (jFibHom y)) (AlgebraicClosure (jRes y))
        (LAdicSheaf.constantSystem (jLineSite p) (jFibObj y) ℓ) ((1 : ℕ) : ℤ)) :=
    inferInstanceAs (FiniteDimensional ℚ_[ℓ] (jFibH1 ℓ y))
  haveI hP : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jFibObj y) ℓ
        (jFibHom y) (CompactificationOf.ofProper _) (AlgebraicClosure (jRes y))
        (LAdicSheaf.inverseImage ι (LAdicSheaf.constantSystem (jLineSite p) (jFamObj p) ℓ)) ((1 : ℕ) : ℤ)) :=
    finiteDimensional_of_iso (jLineSite p) ℓ (jFibObj y) (jFibHom y) _ (AlgebraicClosure (jRes y))
      e.symm ((1 : ℕ) : ℤ)
  haveI hJ : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jFibObj y) ℓ
        (jFibHom y) jw (AlgebraicClosure (jRes y))
        (LAdicSheaf.inverseImage ι (LAdicSheaf.constantSystem (jLineSite p) (jFamObj p) ℓ)) ((1 : ℕ) : ℤ)) :=
    finiteDimensional_of_compactification (jLineSite p) ℓ (jFibObj y) (jFibHom y)
      (AlgebraicClosure (jRes y)) (CompactificationOf.ofProper (jFibHom y)) jw _ ((1 : ℕ) : ℤ)
  refine (@hjw (LAdicSheaf.constantSystem (jLineSite p) (jFamObj p) ℓ) 1 hJ).trans ?_
  have h2 := LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_compactification
    (jLineSite p) ℓ (jFibHom y) (AlgebraicClosure (jRes y)) p (residueDegree (jLineHom p) y.1)
    (card_jRes y) jw (CompactificationOf.ofProper (jFibHom y))
    (LAdicSheaf.inverseImage ι (LAdicSheaf.constantSystem (jLineSite p) (jFamObj p) ℓ))
    ((1 : ℕ) : ℤ)
  have h3 := charpoly_frobenius_of_iso (jLineSite p) ℓ (jFibObj y) (jFibHom y)
    (CompactificationOf.ofProper (jFibHom y)) (AlgebraicClosure (jRes y)) p
    (residueDegree (jLineHom p) y.1) (card_jRes y) e ((1 : ℕ) : ℤ)
  exact (h2.trans h3 :)

end RamanujanPetersson
