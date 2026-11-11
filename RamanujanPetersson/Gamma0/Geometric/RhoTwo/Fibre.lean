module

public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.Family
public import RamanujanPetersson.Geometric.RhoTwo.FibreGeo
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SheafFrobeniusMatrices
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssembly

/-!
# The fibres `E_y` of the family and their first cohomology

For a closed point `y` of `U_g`, the residue field `κ(y)` is finite of characteristic `p`, with
`#κ(y) = p ^ deg y`, and the fibre `E_y` of the family `π : E → U_g` of an elliptic curve `C` over
`baseRing g` is a proper, smooth, geometrically irreducible curve over `κ(y)`.

## Main definitions

* `rFib C y`: the fibre `E_y = E ×_U Spec κ(y)` (`Scheme.Hom.fiber`), with
  `rFibHom C y : E_y ⟶ Spec κ(y)`; `rFibObj C y` is `E_y` in the site `baseSite g`.
* `rFibH1 C ℓ y`: `H¹(E_ȳ, ℚ_ℓ)`, the rational geometric compactly supported cohomology
  (`LAdicSheaf.rationalGeometricCompactlySupportedCohomology`) of the constant `ℓ`-adic sheaf, for
  the trivial compactification and `κ̄ = AlgebraicClosure κ(y)`; it is finite dimensional for
  `ℓ ≠ p`.
* `rFibFrob C ℓ y`: the geometric Frobenius of `κ(y)` acting on `rFibH1 C ℓ y`.

## Main results

* `card_rRes`: `#κ(y) = p ^ deg y`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]
  (C : WeierstrassCurve (baseRing g)) [C.IsElliptic]

/-- The residue field `κ(y)` of a closed point `y` of `U_g`. -/
abbrev rRes (y : closedPoints (base g)) : Type := (base g).residueField y.1

/-- The residue field `κ(y)` at a closed point of `U_g` is finite. -/
instance finite_rRes (y : closedPoints (base g)) : Finite (rRes y) :=
  finite_residueField (baseHom g) y.1 y.2

/-- `κ(y)` as a `Fintype`. -/
instance (y : closedPoints (base g)) : Fintype (rRes y) := Fintype.ofFinite _

/-- `κ(y)` has characteristic `p`. -/
instance charP_rRes (y : closedPoints (base g)) : CharP (rRes y) p :=
  charP_of_injective_ringHom (fieldToResidue (baseHom g) y.1).hom.injective p

/-- `#κ(y) = p ^ deg y`, where `deg y` is the residue degree of `y` over `F_p`. -/
theorem card_rRes (y : closedPoints (base g)) :
    Fintype.card (rRes y) = p ^ residueDegree (baseHom g) y.1 := by
  letI : Algebra (ZMod p) (rRes y) := (fieldToResidue (baseHom g) y.1).hom.toAlgebra
  have := Module.card_eq_pow_finrank (K := ZMod p) (V := rRes y)
  rw [ZMod.card] at this
  convert this using 2
  rfl

/-- The fibre `E_y = E ×_U Spec κ(y)`. -/
abbrev rFib (y : closedPoints (base g)) : Scheme := (rFamHom C).fiber y.1

/-- `E_y ⟶ Spec κ(y)`. -/
abbrev rFibHom (y : closedPoints (base g)) : rFib C y ⟶ Spec (.of (rRes y)) :=
  (rFamHom C).fiberToSpecResidueField y.1

/-- `E_y ⟶ Spec κ(y)` is proper, as a base change of `π`. -/
instance isProper_rFibHom (y : closedPoints (base g)) : IsProper (rFibHom C y) :=
  inferInstanceAs (IsProper (Limits.pullback.snd (rFamHom C) ((base g).fromSpecResidueField y.1)))

/-- `E_y ⟶ Spec κ(y)` is smooth of relative dimension `1`, as a base change of `π`. -/
instance smoothOfRelativeDimension_rFibHom (y : closedPoints (base g)) :
    SmoothOfRelativeDimension 1 (rFibHom C y) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
    (IsPullback.of_hasPullback (rFamHom C) ((base g).fromSpecResidueField y.1))
    (inferInstance : SmoothOfRelativeDimension 1 (rFamHom C))

/-- `E_y` is geometrically irreducible over `κ(y)`. -/
instance geometricallyIrreducible_rFibHom (y : closedPoints (base g)) :
    GeometricallyIrreducible (rFibHom C y) :=
  geometricallyIrreducible_fiberToSpecResidueField (C) y.1

/-- `E_y` lies in the site `baseSite g`. -/
theorem rFib_contains (y : closedPoints (base g)) : (baseSite g).Contains (rFib C y) := by
  have hy : IsClosedImmersion ((base g).fromSpecResidueField y.1) :=
    isClosed_singleton_iff_isClosedImmersion.mp y.2
  have h1 : (baseSite g).Contains (Spec (.of (rRes y))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      ((base g).fromSpecResidueField y.1) (baseObj g).property
  exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (rFibHom C y) h1

/-- `E_y` as an object of `baseSite g`. -/
abbrev rFibObj (y : closedPoints (base g)) : (baseSite g).Scheme := ⟨rFib C y, rFib_contains C y⟩

/-- The fibre `E_y` is Noetherian. -/
theorem isNoetherian_rFib (y : closedPoints (base g)) : IsNoetherian (rFib C y) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (rFibHom C y)
  have : CompactSpace (rFib C y) :=
    ⟨by simpa using (quasiCompact_iff (rFibHom C y)).mp inferInstance _ isOpen_univ isCompact_univ⟩
  exact ⟨⟩

/-- The scheme underlying `rFibObj C y` is Noetherian. -/
instance isNoetherian_rFibObj (y : closedPoints (base g)) : IsNoetherian (rFibObj C y).obj :=
  isNoetherian_rFib C y

/-- The scheme underlying `rFibObj C y` is quasi-compact. -/
instance compactSpace_rFibObj (y : closedPoints (base g)) : CompactSpace (rFibObj C y).obj :=
  (isNoetherian_rFibObj C y).toCompactSpace

/-- The scheme underlying `rFibObj C y` is quasi-separated. -/
instance quasiSeparatedSpace_rFibObj (y : closedPoints (base g)) :
    QuasiSeparatedSpace (rFibObj C y).obj :=
  @IsLocallyNoetherian.quasiSeparatedSpace _ (isNoetherian_rFibObj C y).toIsLocallyNoetherian

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- `H¹(E_ȳ, ℚ_ℓ)`: the degree-one rational geometric compactly supported cohomology of the
constant `ℓ`-adic sheaf on `E_y` over `AlgebraicClosure κ(y)`, for the trivial compactification. -/
abbrev rFibH1 (y : closedPoints (base g)) : ModuleCat ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (baseSite g) (rFibObj C y) ℓ (rFibHom C y)
    (CompactificationOf.ofProper _) (AlgebraicClosure (rRes y))
    (LAdicSheaf.constantSystem (baseSite g) (rFibObj C y) ℓ) 1

/-- `H¹(E_ȳ, ℚ_ℓ)` is finite dimensional for `ℓ ≠ p`. -/
instance finiteDimensional_rFibH1 [Fact (ℓ ≠ p)] (y : closedPoints (base g)) :
    FiniteDimensional ℚ_[ℓ] (rFibH1 C ℓ y) :=
  LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
    (baseSite g) ℓ (AlgebraicClosure (rRes y)) p (residueDegree (baseHom g) y.1) (card_rRes y)
    (Fact.out : ℓ ≠ p) (rFibObj C y) (rFibHom C y) (CompactificationOf.ofProper _) _ 1

/-- The geometric Frobenius of `κ(y)` acting on `H¹(E_ȳ, ℚ_ℓ)`. -/
def rFibFrob (y : closedPoints (base g)) : Module.End ℚ_[ℓ] (rFibH1 C ℓ y) :=
  (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (baseSite g) (rFibObj C y) ℓ (rFibHom C y)
    (CompactificationOf.ofProper _) (AlgebraicClosure (rRes y)) p (residueDegree (baseHom g) y.1)
    (card_rRes y) (LAdicSheaf.constantSystem (baseSite g) (rFibObj C y) ℓ) 1).hom

end RamanujanPeterssonGeneral
