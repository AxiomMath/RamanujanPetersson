module

public import RamanujanPetersson.Geometric.Setup
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyElliptic
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilySmooth
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyProper
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriek
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.ConstantSystem

/-!
# The `j`-family `E → U` and its sheaf `R¹π_! ℤ_ℓ`

## Main definitions

* `jFamCurve p`: the Weierstrass curve `[T - 1728, 0, 0, -36 (T-1728)³, -(T-1728)⁵]` over
  `jLineRing p` (`WeierstrassCurve.ofJNe0Or1728` with `j = T`).
* `jFam p = projOf (jFamCurve p)` and `jFamHom p : jFam p ⟶ jLine p`, which is proper and smooth of
  relative dimension one.
* `jFamObj p`, `jFamSiteHom p`: the same in the big étale site `jLineSite p`.
* `jFamSheaf p ℓ = R¹π_! ℤ_ℓ`: the first higher direct image with proper support of the constant
  `ℓ`-adic sheaf along `jFamSiteHom p`, for the trivial compactification of the proper `π`.

## Main results

* `isUnit_jFamCurve_Δ`: the discriminant `T² (T-1728)⁹` of `jFamCurve p` is a unit.
* `map_jFamCurve_jLineEval`: the fibre of `jFamCurve p` at `t ∈ U(F_{p^N})` is
  `WeierstrassCurve.ofJ t`.
* `jFam_contains`: `E` lies in the big étale site `jLineSite p`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable (p : ℕ) [Fact p.Prime]

/-- `T - 1728 ∈ jLineRing p`. -/
abbrev jLineTm : jLineRing p := algebraMap (ZMod p)[X] (jLineRing p) (Polynomial.X - 1728)

/-- The Weierstrass curve `[T - 1728, 0, 0, -36 (T-1728)³, -(T-1728)⁵]` over `jLineRing p`:
`WeierstrassCurve.ofJNe0Or1728 T`. -/
def jFamCurve : WeierstrassCurve (jLineRing p) :=
  ⟨jLineTm p, 0, 0, -36 * jLineTm p ^ 3, -jLineTm p ^ 5⟩

/-- `T ∈ jLineRing p`. -/
abbrev jLineT : jLineRing p := algebraMap (ZMod p)[X] (jLineRing p) Polynomial.X

/-- `jLineTm p = jLineT p - 1728`. -/
theorem jLineTm_eq : jLineTm p = jLineT p - 1728 := by
  simp [jLineTm, jLineT, map_ofNat]

/-- `jFamCurve p = WeierstrassCurve.ofJNe0Or1728 T`. -/
theorem jFamCurve_eq : jFamCurve p = WeierstrassCurve.ofJNe0Or1728 (jLineT p) := by
  simp only [jFamCurve, WeierstrassCurve.ofJNe0Or1728, jLineTm_eq]

/-- `T` is a unit in `jLineRing p`. -/
theorem isUnit_jLineT : IsUnit (jLineT p) := by
  have h : IsUnit (algebraMap (ZMod p)[X] (jLineRing p) (jLineDisc p)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- `T - 1728` is a unit in `jLineRing p`. -/
theorem isUnit_jLineTm : IsUnit (jLineTm p) := by
  have h : IsUnit (algebraMap (ZMod p)[X] (jLineRing p) (jLineDisc p)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

/-- The discriminant `T² (T - 1728)⁹` of `jFamCurve p` is a unit. -/
theorem isUnit_jFamCurve_Δ : IsUnit (jFamCurve p).Δ := by
  rw [jFamCurve_eq, WeierstrassCurve.ofJNe0Or1728_Δ, ← jLineTm_eq]
  exact ((isUnit_jLineT p).pow 2).mul ((isUnit_jLineTm p).pow 9)

/-- `jFamCurve p` is an elliptic curve. -/
instance : (jFamCurve p).IsElliptic := ⟨isUnit_jFamCurve_Δ p⟩

/-- The fibre of `jFamCurve p` at `t ∈ U(F_{p^N})` is `WeierstrassCurve.ofJ t`. -/
theorem map_jFamCurve_jLineEval {N : ℕ} (t : JPoint (p := p) N) :
    (jFamCurve p).map (jLineEval t) = WeierstrassCurve.ofJ t.1 := by
  rw [WeierstrassCurve.ofJ_ne_0_ne_1728 t.1 t.2.1 t.2.2, jFamCurve_eq]
  have ht : jLineEval t (jLineT p) = t.1 := by
    have := IsLocalization.Away.lift_eq (S := jLineRing p) (jLineDisc p)
      (g := Polynomial.eval₂RingHom (algebraMap (ZMod p) (GaloisField p N)) t.1)
      (isUnit_jLineDisc_eval t) Polynomial.X
    simpa [jLineEval, jLineT] using this
  ext <;> simp [WeierstrassCurve.ofJNe0Or1728, ht, map_ofNat]

/-- The total space `E = projOf (jFamCurve p)` of the family. -/
abbrev jFam : Scheme := projOf (jFamCurve p)

/-- The family `π : E → U`. -/
abbrev jFamHom : jFam p ⟶ jLine p := projectionOf (jFamCurve p)

/-- `π : E → U` is proper. -/
instance : IsProper (jFamHom p) := isProper_projectionOf _

/-- `π : E → U` is smooth of relative dimension one. -/
instance : SmoothOfRelativeDimension 1 (jFamHom p) :=
  smoothOfRelativeDimension_projectionOf _ (isUnit_jFamCurve_Δ p)

/-- `E` lies in the big étale site `jLineSite p`. -/
theorem jFam_contains : (jLineSite p).Contains (jFam p) :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (jFamHom p) (jLineObj p).property

/-- `E` as an object of `jLineSite p`. -/
abbrev jFamObj : (jLineSite p).Scheme := ⟨jFam p, jFam_contains p⟩

/-- `π` as a morphism of `jLineSite p`. -/
abbrev jFamSiteHom : jFamObj p ⟶ jLineObj p := ObjectProperty.homMk (jFamHom p)

/-- `π`, as a morphism of `jLineSite p`, is proper. -/
instance : IsProper ((jLineSite p).inclusion.map (jFamSiteHom p)) :=
  inferInstanceAs (IsProper (jFamHom p))

/-- `E` is Noetherian. -/
theorem isNoetherian_jFam : AlgebraicGeometry.IsNoetherian (jFam p) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (jFamHom p)
  have : CompactSpace (jFam p) :=
    ⟨by simpa using (quasiCompact_iff (jFamHom p)).mp inferInstance _ isOpen_univ isCompact_univ⟩
  exact ⟨⟩

/-- `E`, as an object of `jLineSite p`, is Noetherian. -/
instance isNoetherian_jFamObj : AlgebraicGeometry.IsNoetherian (jFamObj p).obj := isNoetherian_jFam p

/-- The underlying space of `E` is quasi-compact. -/
instance compactSpace_jFamObj : CompactSpace (jFamObj p).obj :=
  (isNoetherian_jFamObj p).toCompactSpace

/-- The underlying space of `E` is quasi-separated. -/
instance quasiSeparatedSpace_jFamObj : QuasiSeparatedSpace (jFamObj p).obj :=
  @IsLocallyNoetherian.quasiSeparatedSpace _ (isNoetherian_jFamObj p).toIsLocallyNoetherian

/-- The trivial compactification of the proper `π`. -/
abbrev jFamCompactification :
    CompactificationOf (Over.mk ((jLineSite p).inclusion.map (jFamSiteHom p))) :=
  CompactificationOf.ofProper _

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- `R¹ π_! ℤ_ℓ` on `U`. -/
def jFamSheaf : SmallEtale.LAdicSheaf (jLineSite p) (jLineObj p) ℓ :=
  LAdicSheaf.higherDirectImageShriek (jLineSite p) ℓ (jFamSiteHom p) (jFamCompactification p)
    (LAdicSheaf.constantSystem (jLineSite p) (jFamObj p) ℓ) 1

end RamanujanPetersson
