module

public import RamanujanPetersson.Geometric.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineProjectiveCompactification
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.Composition

/-!
# A compactification of the `j`-line

`U = Spec F_p[T]_{T(T-1728)}` is open in `A¹ ⊂ P¹`, so the compactification `P¹` of `A¹`
(`AlgebraicGeometry.affineLineProjectiveCompactification`) gives a compactification of the
structure morphism `U → Spec F_p`.

## Main results

* `nonempty_jLineCompactification`: `U → Spec F_p` has a compactification.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- The structure morphism `jLineHom p : U → Spec F_p` of `U = Spec F_p[T]_{T(T-1728)}` has a
compactification. -/
theorem nonempty_jLineCompactification :
    Nonempty (CompactificationOf (Over.mk (jLineHom p))) := by
  haveI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X] (jLineRing p)))) :=
    inferInstance
  have e : Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X] (jLineRing p))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (ZMod p)[X])) = jLineHom p := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  rw [← e]
  exact ⟨(affineLineProjectiveCompactification (ZMod p)).precompOpen _⟩

end RamanujanPetersson
