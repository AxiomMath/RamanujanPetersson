module

public import RamanujanPetersson.Geometric.RhoTwo.Family
public import RamanujanPetersson.Geometric.RhoTwo.FibreGeo
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SheafFrobeniusMatrices
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssembly

/-!
# The fibres `E_y` of the `j`-family and their `H¹`

For a closed point `y` of `U`, the residue field `κ(y)` is finite with `#κ(y) = p ^ deg y`.

## Main definitions

* `jFib y = E ×_U Spec κ(y)` (`Scheme.Hom.fiber`) with `jFibHom y : jFib y ⟶ Spec κ(y)`, which is
  proper, smooth of relative dimension one and geometrically irreducible; `jFibObj y` is `E_y` as
  an object of the site `jLineSite p`.
* `jFibH1 ℓ y = H¹(E_ȳ, ℚ_ℓ)`: the compactly supported `ℓ`-adic cohomology of the constant sheaf,
  for the trivial compactification and `κ̄ = AlgebraicClosure κ(y)`; it is finite dimensional for
  `ℓ ≠ p`.
* `jFibFrob ℓ y`: the geometric Frobenius `π^*` of `κ(y)` on `jFibH1 ℓ y`.

## Main results

* `card_jRes`: `#κ(y) = p ^ deg y`.
* `jFib_contains`: `E_y` lies in the site `jLineSite p`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

variable {p : ℕ} [Fact p.Prime]

/-- The residue field `κ(y)` of a point of `U`. -/
abbrev jRes (y : closedPoints (jLine p)) : Type := (jLine p).residueField y.1

/-- `κ(y)` is finite. -/
instance finite_jRes (y : closedPoints (jLine p)) : Finite (jRes y) :=
  finite_residueField (jLineHom p) y.1 y.2

/-- `κ(y)` is a `Fintype`. -/
instance (y : closedPoints (jLine p)) : Fintype (jRes y) := Fintype.ofFinite _

/-- `κ(y)` has characteristic `p`. -/
instance charP_jRes (y : closedPoints (jLine p)) : CharP (jRes y) p :=
  charP_of_injective_ringHom (fieldToResidue (jLineHom p) y.1).hom.injective p

/-- `#κ(y) = p ^ deg y`. -/
theorem card_jRes (y : closedPoints (jLine p)) :
    Fintype.card (jRes y) = p ^ residueDegree (jLineHom p) y.1 := by
  letI : Algebra (ZMod p) (jRes y) := (fieldToResidue (jLineHom p) y.1).hom.toAlgebra
  have := Module.card_eq_pow_finrank (K := ZMod p) (V := jRes y)
  rw [ZMod.card] at this
  convert this using 2
  rfl

/-- The fibre `E_y = E ×_U Spec κ(y)`. -/
abbrev jFib (y : closedPoints (jLine p)) : Scheme := (jFamHom p).fiber y.1

/-- `E_y ⟶ Spec κ(y)`. -/
abbrev jFibHom (y : closedPoints (jLine p)) : jFib y ⟶ Spec (.of (jRes y)) :=
  (jFamHom p).fiberToSpecResidueField y.1

/-- `E_y → Spec κ(y)` is proper, as a base change of `π`. -/
instance isProper_jFibHom (y : closedPoints (jLine p)) : IsProper (jFibHom y) :=
  inferInstanceAs (IsProper (Limits.pullback.snd (jFamHom p) ((jLine p).fromSpecResidueField y.1)))

/-- `E_y → Spec κ(y)` is smooth of relative dimension one, as a base change of `π`. -/
instance smoothOfRelativeDimension_jFibHom (y : closedPoints (jLine p)) :
    SmoothOfRelativeDimension 1 (jFibHom y) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
    (IsPullback.of_hasPullback (jFamHom p) ((jLine p).fromSpecResidueField y.1))
    (inferInstance : SmoothOfRelativeDimension 1 (jFamHom p))

/-- `E_y` is geometrically irreducible over `κ(y)`. -/
instance geometricallyIrreducible_jFibHom (y : closedPoints (jLine p)) :
    GeometricallyIrreducible (jFibHom y) :=
  geometricallyIrreducible_fiberToSpecResidueField (jFamCurve p) y.1

/-- `E_y` lies in the site `jLineSite p`. -/
theorem jFib_contains (y : closedPoints (jLine p)) : (jLineSite p).Contains (jFib y) := by
  have hy : IsClosedImmersion ((jLine p).fromSpecResidueField y.1) :=
    isClosed_singleton_iff_isClosedImmersion.mp y.2
  have h1 : (jLineSite p).Contains (Spec (.of (jRes y))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      ((jLine p).fromSpecResidueField y.1) (jLineObj p).property
  exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (jFibHom y) h1

/-- `E_y` as an object of `jLineSite p`. -/
abbrev jFibObj (y : closedPoints (jLine p)) : (jLineSite p).Scheme := ⟨jFib y, jFib_contains y⟩

/-- `E_y` is Noetherian. -/
theorem isNoetherian_jFib (y : closedPoints (jLine p)) : IsNoetherian (jFib y) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (jFibHom y)
  have : CompactSpace (jFib y) :=
    ⟨by simpa using (quasiCompact_iff (jFibHom y)).mp inferInstance _ isOpen_univ isCompact_univ⟩
  exact ⟨⟩

/-- `E_y`, as an object of `jLineSite p`, is Noetherian. -/
instance isNoetherian_jFibObj (y : closedPoints (jLine p)) : IsNoetherian (jFibObj y).obj :=
  isNoetherian_jFib y

/-- The underlying space of `E_y` is quasi-compact. -/
instance compactSpace_jFibObj (y : closedPoints (jLine p)) : CompactSpace (jFibObj y).obj :=
  (isNoetherian_jFibObj y).toCompactSpace

/-- The underlying space of `E_y` is quasi-separated. -/
instance quasiSeparatedSpace_jFibObj (y : closedPoints (jLine p)) :
    QuasiSeparatedSpace (jFibObj y).obj :=
  @IsLocallyNoetherian.quasiSeparatedSpace _ (isNoetherian_jFibObj y).toIsLocallyNoetherian

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- `H¹(E_ȳ, ℚ_ℓ)`: the compactly supported `ℓ`-adic cohomology in degree `1` of the constant sheaf
on `E_y`, over `AlgebraicClosure κ(y)`. -/
abbrev jFibH1 (y : closedPoints (jLine p)) : ModuleCat ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jFibObj y) ℓ (jFibHom y)
    (CompactificationOf.ofProper _) (AlgebraicClosure (jRes y))
    (LAdicSheaf.constantSystem (jLineSite p) (jFibObj y) ℓ) 1

/-- `H¹(E_ȳ, ℚ_ℓ)` is finite dimensional for `ℓ ≠ p`. -/
instance finiteDimensional_jFibH1 [Fact (ℓ ≠ p)] (y : closedPoints (jLine p)) :
    FiniteDimensional ℚ_[ℓ] (jFibH1 ℓ y) :=
  LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
    (jLineSite p) ℓ (AlgebraicClosure (jRes y)) p (residueDegree (jLineHom p) y.1) (card_jRes y)
    (Fact.out : ℓ ≠ p) (jFibObj y) (jFibHom y) (CompactificationOf.ofProper _) _ 1

/-- The geometric Frobenius `π^*` of `κ(y)` on `H¹(E_{ȳ}, ℚ_ℓ)`. -/
def jFibFrob (y : closedPoints (jLine p)) : Module.End ℚ_[ℓ] (jFibH1 ℓ y) :=
  (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (jLineSite p) (jFibObj y) ℓ (jFibHom y)
    (CompactificationOf.ofProper _) (AlgebraicClosure (jRes y)) p (residueDegree (jLineHom p) y.1)
    (card_jRes y) (LAdicSheaf.constantSystem (jLineSite p) (jFibObj y) ℓ) 1).hom

end RamanujanPetersson
