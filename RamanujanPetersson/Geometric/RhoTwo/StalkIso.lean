module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTorsionFree
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportCompactificationIndependence

/-!
# Isomorphic `ℓ`-adic sheaves have the same Frobenius on `Hⁱ_c`

An isomorphism `F ≅ G` of `ℓ`-adic sheaves is an isogeny with `N = 0`; the induced isomorphism of
`Hⁱ_c(X_k̄, - ⊗ ℚ_ℓ)` commutes with the geometric Frobenius. Finite dimensionality of
`Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ)` does not depend on the compactification.

## Main definitions

* `rationalCohomologyIsoOfIso`: the isomorphism of `Hⁱ_c(X_k̄, - ⊗ ℚ_ℓ)` induced by `F ≅ G`.

## Main results

* `charpoly_frobenius_of_iso`: the Frobenius endomorphisms have the same characteristic polynomial.
* `finiteDimensional_of_iso`, `finiteDimensional_of_compactification`: transfer of finite
  dimensionality along an isomorphism and a change of compactification.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology

universe u

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  (X : B.Scheme) [IsNoetherian X.1]
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]

/-- The isomorphism of `Hⁱ_c(X_k̄, - ⊗ ℚ_ℓ)` induced by an isomorphism of ℓ-adic sheaves. -/
def rationalCohomologyIsoOfIso {F G : LAdicSheaf B X ℓ} (e : F ≅ G) (i : ℤ) :
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i ≅
      LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar G i :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso B X ℓ f j kbar e.hom e.inv 0
    (by simp) (by simp) i

/-- For isomorphic `ℓ`-adic sheaves `F ≅ G`, the geometric Frobenius endomorphisms of
`Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ)` and `Hⁱ_c(X_k̄, G ⊗ ℚ_ℓ)` have the same characteristic polynomial. -/
theorem charpoly_frobenius_of_iso (p q : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ q) {F G : LAdicSheaf B X ℓ} (e : F ≅ G) (i : ℤ)
    [hF : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i)]
    [hG : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar G i)] :
    (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F
        i).hom.charpoly =
      (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard G
        i).hom.charpoly :=
  charpoly_eq_of_comm_iso hF hG (rationalCohomologyIsoOfIso B ℓ X f j kbar e i) _ _
    (LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso_hom_pullback B X ℓ f j
      kbar e.hom e.inv 0 (by simp) (by simp) i _).symm

/-- If `F ≅ G` and `Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ)` is finite dimensional, then so is
`Hⁱ_c(X_k̄, G ⊗ ℚ_ℓ)`. -/
theorem finiteDimensional_of_iso {F G : LAdicSheaf B X ℓ} (e : F ≅ G) (i : ℤ)
    [hF : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i)] :
    FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar G i) :=
  LinearEquiv.finiteDimensional (rationalCohomologyIsoOfIso B ℓ X f j kbar e i).toLinearEquiv

omit j in
/-- Finite dimensionality of `Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ)` does not depend on the compactification. -/
theorem finiteDimensional_of_compactification (j₁ j₂ : CompactificationOf (Over.mk f))
    (F : LAdicSheaf B X ℓ) (i : ℤ)
    [FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j₁ kbar F i)] :
    FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j₂ kbar F i) := by
  haveI : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f (IsCofiltered.min j₁ j₂)
        kbar F i) :=
    LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology_of_hom' B ℓ f
      (IsCofiltered.minToLeft j₁ j₂) kbar F i
  exact LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology_of_hom B ℓ f
    (IsCofiltered.minToRight j₁ j₂) kbar F i

end RamanujanPetersson
