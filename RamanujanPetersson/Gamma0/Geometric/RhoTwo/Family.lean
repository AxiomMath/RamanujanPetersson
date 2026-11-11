module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyElliptic
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilySmooth
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyProper
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriek
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.ConstantSystem

/-!
# The family `E → U_g` of an elliptic curve over `baseRing g` and its sheaf `R¹π_! ℤ_ℓ`

## Main definitions

* `rFam C`, `rFamHom C`: the projective Weierstrass family `π : E → U_g` of `C` (`projectionOf`),
  proper and smooth of relative dimension one since the discriminant of `C` is a unit.
* `rFamObj C`, `rFamSiteHom C`: `E` and `π` in the big étale site `baseSite g`.
* `rFamSheaf C ℓ`: `R¹π_! ℤ_ℓ`, the first higher direct image with proper supports of the constant
  `ℓ`-adic sheaf along `π`, computed with the trivial compactification of the proper `π`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]
  (C : WeierstrassCurve (baseRing g)) [C.IsElliptic]

/-- The total space `E = projOf C` of the projective Weierstrass family of `C` over `base g`. -/
abbrev rFam : Scheme := projOf (C)

/-- The projection `π : E → U_g` of the family. -/
abbrev rFamHom : rFam C ⟶ base g := projectionOf (C)

/-- The family `π : E → U_g` is proper. -/
instance : IsProper (rFamHom C) := isProper_projectionOf _

/-- The family `π : E → U_g` is smooth of relative dimension `1`, since the discriminant of `C` is
a unit. -/
instance : SmoothOfRelativeDimension 1 (rFamHom C) :=
  smoothOfRelativeDimension_projectionOf _ WeierstrassCurve.IsElliptic.isUnit

/-- `E` lies in the big étale site `baseSite g`. -/
theorem rFam_contains : (baseSite g).Contains (rFam C) :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (rFamHom C) (baseObj g).property

/-- `E` as an object of `baseSite g`. -/
abbrev rFamObj : (baseSite g).Scheme := ⟨rFam C, rFam_contains C⟩

/-- `π` as a morphism of `baseSite g`. -/
abbrev rFamSiteHom : rFamObj C ⟶ baseObj g := ObjectProperty.homMk (rFamHom C)

/-- The underlying morphism of schemes of `rFamSiteHom C` is proper. -/
instance : IsProper ((baseSite g).inclusion.map (rFamSiteHom C)) :=
  inferInstanceAs (IsProper (rFamHom C))

/-- `E` is Noetherian. -/
theorem isNoetherian_rFam : AlgebraicGeometry.IsNoetherian (rFam C) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (rFamHom C)
  have : CompactSpace (rFam C) :=
    ⟨by simpa using (quasiCompact_iff (rFamHom C)).mp inferInstance _ isOpen_univ isCompact_univ⟩
  exact ⟨⟩

/-- The scheme underlying `rFamObj C` is Noetherian. -/
instance isNoetherian_rFamObj : AlgebraicGeometry.IsNoetherian (rFamObj C).obj := isNoetherian_rFam C

/-- The scheme underlying `rFamObj C` is quasi-compact. -/
instance compactSpace_rFamObj : CompactSpace (rFamObj C).obj :=
  (isNoetherian_rFamObj C).toCompactSpace

/-- The scheme underlying `rFamObj C` is quasi-separated. -/
instance quasiSeparatedSpace_rFamObj : QuasiSeparatedSpace (rFamObj C).obj :=
  @IsLocallyNoetherian.quasiSeparatedSpace _ (isNoetherian_rFamObj C).toIsLocallyNoetherian

/-- The trivial compactification of the proper `π`. -/
abbrev rFamCompactification :
    CompactificationOf (Over.mk ((baseSite g).inclusion.map (rFamSiteHom C))) :=
  CompactificationOf.ofProper _

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℓ`-adic sheaf `R¹π_! ℤ_ℓ` on `U_g`: the first higher direct image with proper supports of
the constant `ℓ`-adic sheaf on `E` along `π`, with the trivial compactification of `π`. -/
def rFamSheaf : SmallEtale.LAdicSheaf (baseSite g) (baseObj g) ℓ :=
  LAdicSheaf.higherDirectImageShriek (baseSite g) ℓ (rFamSiteHom C) (rFamCompactification C)
    (LAdicSheaf.constantSystem (baseSite g) (rFamObj C) ℓ) 1

end RamanujanPeterssonGeneral
