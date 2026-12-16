module

public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyElliptic
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyFibres
public import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.WeierstrassCurveExists
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GeometricGenusNormalizationBound

/-!
# The geometric fibres of a Weierstrass family

For a Weierstrass curve `C` over `R`, a point `s` of `Spec R` and a field `K` over `κ(s)`, the
fibre of `projOf C → Spec R` over `Spec K` is isomorphic over `Spec K` to the plane cubic of
`C.map ψ`, `ψ : R → κ(s) → K`. If `C` is elliptic, it is a smooth projective curve of genus one.

## Main definitions

* `geomFibreHom C s K`: the structure morphism of the fibre over `Spec K`.
* `geomFibreIso C s K`: its isomorphism with `projOf (C.map ψ)`.

## Main results

* `isCurve_geomFibreHom`, `smooth_geomFibreHom`, `isProjectiveVariety_geomFibreHom`: the fibre is a
  smooth projective curve.
* `genus_geomFibreHom`: it has genus `1`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

universe u

namespace RamanujanPetersson

variable {R : Type u} [CommRing R] (C : WeierstrassCurve R) (s : Spec (CommRingCat.of R))
  (K : Type u) [Field K] [Algebra ((Spec (CommRingCat.of R)).residueField s) K]

/-- The structure morphism of the geometric fibre. -/
abbrev geomFibreHom : pullback ((projectionOf C).fiberToSpecResidueField s)
    (Spec.map (CommRingCat.ofHom (algebraMap ((Spec (CommRingCat.of R)).residueField s) K))) ⟶
      Spec (.of K) :=
  pullback.snd _ _

/-- The fibre of `projOf C → Spec R` over `Spec K → Spec κ(s) → Spec R` is a pullback square. -/
theorem geomFibre_isPullback :
    IsPullback (pullback.fst ((projectionOf C).fiberToSpecResidueField s) _ ≫
        pullback.fst (projectionOf C) ((Spec (CommRingCat.of R)).fromSpecResidueField s))
      (geomFibreHom C s K) (projectionOf C)
      (Spec.map (CommRingCat.ofHom ((algebraMap ((Spec (CommRingCat.of R)).residueField s) K).comp
        (residueMapOf s)))) := by
  have hF : IsPullback (pullback.fst (projectionOf C) ((Spec (CommRingCat.of R)).fromSpecResidueField s))
      (pullback.snd (projectionOf C) ((Spec (CommRingCat.of R)).fromSpecResidueField s))
      (projectionOf C) ((Spec (CommRingCat.of R)).fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  have hZ := IsPullback.of_hasPullback ((projectionOf C).fiberToSpecResidueField s)
    (Spec.map (CommRingCat.ofHom (algebraMap ((Spec (CommRingCat.of R)).residueField s) K)))
  have h := hZ.paste_horiz hF
  have e : Spec.map (CommRingCat.ofHom (algebraMap ((Spec (CommRingCat.of R)).residueField s) K)) ≫
      (Spec (CommRingCat.of R)).fromSpecResidueField s =
      Spec.map (CommRingCat.ofHom ((algebraMap ((Spec (CommRingCat.of R)).residueField s) K).comp
        (residueMapOf s))) := by
    rw [← SpecMap_residueMapOf, ← Spec.map_comp]; rfl
  rw [← e]
  exact h

/-- The geometric fibre is isomorphic, over `Spec K`, to the plane cubic of `C.map ψ`. -/
def geomFibreIso :
    pullback ((projectionOf C).fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap ((Spec (CommRingCat.of R)).residueField s) K))) ≅
      projOf (C.map ((algebraMap ((Spec (CommRingCat.of R)).residueField s) K).comp
        (residueMapOf s))) :=
  (geomFibre_isPullback C s K).isoIsPullback _ _
    (isPullback_mapMap C ((algebraMap ((Spec (CommRingCat.of R)).residueField s) K).comp
        (residueMapOf s)))

/-- `geomFibreIso C s K`, followed by the projection of `projOf (C.map ψ)`, is
`geomFibreHom C s K`. -/
theorem geomFibreIso_hom_comp :
    (geomFibreIso C s K).hom ≫ projectionOf (C.map ((algebraMap
      ((Spec (CommRingCat.of R)).residueField s) K).comp (residueMapOf s))) =
      geomFibreHom C s K :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

section Props

variable [C.IsElliptic]

/-- The ring map `R → K` through the residue field. -/
abbrev geomPsi : R →+* K :=
  (algebraMap ((Spec (CommRingCat.of R)).residueField s) K).comp (residueMapOf s)

/-- For `C` elliptic, the fibre over `Spec K` is a curve over `K`. -/
theorem isCurve_geomFibreHom : IsCurve K (geomFibreHom C s K) := by
  rw [← geomFibreIso_hom_comp C s K]
  have h := isCurve_projectionOf (C.map (geomPsi s K))
  have hv := h.toIsVariety
  haveI := hv.toIsIntegral
  have : Nonempty ↥(pullback ((projectionOf C).fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap ((Spec (CommRingCat.of R)).residueField s) K)))) :=
    ⟨(geomFibreIso C s K).inv.base (Classical.choice hv.toIsIntegral.1)⟩
  have hZ : IsIntegral (pullback ((projectionOf C).fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap ((Spec (CommRingCat.of R)).residueField s) K)))) :=
    isIntegral_of_isOpenImmersion (geomFibreIso C s K).hom
  have : IsVariety K ((geomFibreIso C s K).hom ≫ projectionOf (C.map (geomPsi s K))) :=
    { toIsIntegral := hZ }
  refine { toIsVariety := this, topologicalKrullDim_eq_one := ?_ }
  rw [← h.topologicalKrullDim_eq_one]
  exact IsHomeomorph.topologicalKrullDim_eq _
    (Scheme.homeoOfIso (geomFibreIso C s K)).isHomeomorph

/-- For `C` elliptic, the fibre over `Spec K` is smooth over `K`. -/
theorem smooth_geomFibreHom : Smooth (geomFibreHom C s K) := by
  rw [← geomFibreIso_hom_comp C s K]
  have := smoothOfRelativeDimension_projectionOf_of_isElliptic (C.map (geomPsi s K))
  have h2 : Smooth (projectionOf (C.map (geomPsi s K))) := SmoothOfRelativeDimension.smooth 1 _
  have h3 : Smooth (geomFibreIso C s K).hom := inferInstance
  exact MorphismProperty.comp_mem _ _ _ h3 h2

/-- For `C` elliptic, the fibre over `Spec K` is a projective variety over `K`. -/
theorem isProjectiveVariety_geomFibreHom : IsProjectiveVariety K (geomFibreHom C s K) := by
  haveI := isCurve_geomFibreHom C s K
  rw [isProjectiveVariety_iff_isProjectiveMorphism, ← geomFibreIso_hom_comp C s K]
  obtain ⟨n, i, hi, hcomm⟩ :=
    (isProjectiveVariety_projectionOf (C.map (geomPsi s K))).isProjective
  exact ⟨n, (geomFibreIso C s K).hom ≫ i, by
    have : IsClosedImmersion i := hi
    infer_instance, by rw [Category.assoc, hcomm]⟩

/-- For `C` elliptic, the fibre over `Spec K` has genus `1`. -/
theorem genus_geomFibreHom : genus (geomFibreHom C s K) = 1 := by
  rw [← geomFibreIso_hom_comp C s K]
  have := isProper_projectionOf (C.map (geomPsi s K))
  rw [genus_comp_iso_eq K _ (geomFibreIso C s K)]
  exact genus_projectionOf _

end Props

end RamanujanPetersson
