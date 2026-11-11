module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineProjectiveCompactification
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.Composition

/-!
# A compactification of `U_g`

The structure morphism `U_g → Spec F_p` has a compactification: `U_g` is an open subscheme of the
affine line over `F_p`, which is compactified by the projective line
(`affineLineProjectiveCompactification`).

## Main results

* `nonempty_baseCompactification`: `U_g → Spec F_p` admits a compactification.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- The structure morphism `U_g → Spec F_p` admits a compactification (`CompactificationOf`). -/
theorem nonempty_baseCompactification (g : (ZMod p)[X]) :
    Nonempty (CompactificationOf (Over.mk (baseHom g))) := by
  haveI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X] (baseRing g)))) :=
    inferInstance
  have e : Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X] (baseRing g))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (ZMod p)[X])) = baseHom g := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  rw [← e]
  exact ⟨(affineLineProjectiveCompactification (ZMod p)).precompOpen _⟩

end RamanujanPeterssonGeneral
