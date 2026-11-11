module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementDegree

/-!
# The residue field at the point below `t ∈ U_g(F_{p^n})`

The morphism `Spec F_{p^n} → U_g` given by evaluation at `t` has image the point `basePt t`, and it
factors through the residue field of `U_g` at that point.

## Main results

* `basePt_eq`: the point of `U_g` underlying `Spec.map (baseEval t)` is `basePt t`.
* `exists_residue_embedding`: `Spec.map (baseEval t)` factors through `Spec` of the residue field
  at `basePt t`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]

/-- The point of `base g` underlying the morphism `Spec F_{p^n} ⟶ base g` induced by `baseEval t`
(via `Scheme.SpecToEquivOfField`) is `basePt t`. -/
theorem basePt_eq {n : ℕ} (t : BPoint g n) :
    (Scheme.SpecToEquivOfField (GaloisField p n) (base g)
      (Spec.map (CommRingCat.ofHom (baseEval t)))).1 = basePt t := by
  rw [Scheme.SpecToEquivOfField_apply_fst]
  refine PrimeSpectrum.ext ?_
  change Ideal.comap (baseEval t) (IsLocalRing.maximalIdeal (GaloisField p n)) =
    RingHom.ker (baseEval t)
  rw [IsLocalRing.maximalIdeal_eq_bot]
  exact (RingHom.ker_eq_comap_bot _).symm

/-- There is a homomorphism `ι` from the residue field of `base g` at `basePt t` to `F_{p^n}` such
that `Spec.map ι` followed by `(base g).fromSpecResidueField (basePt t)` is the morphism
`Spec F_{p^n} ⟶ base g` induced by `baseEval t`. -/
theorem exists_residue_embedding {n : ℕ} (t : BPoint g n) :
    ∃ ι : (base g).residueField (basePt t) ⟶ CommRingCat.of (GaloisField p n),
      Spec.map ι ≫ (base g).fromSpecResidueField (basePt t) =
        Spec.map (CommRingCat.ofHom (baseEval t)) := by
  have key : ∀ (y' : base g) (ι : (base g).residueField y' ⟶ CommRingCat.of (GaloisField p n)),
      (Scheme.SpecToEquivOfField (GaloisField p n) (base g)).symm ⟨y', ι⟩ =
        Spec.map (CommRingCat.ofHom (baseEval t)) → y' = basePt t →
      ∃ ι : (base g).residueField (basePt t) ⟶ CommRingCat.of (GaloisField p n),
        Spec.map ι ≫ (base g).fromSpecResidueField (basePt t) =
          Spec.map (CommRingCat.ofHom (baseEval t)) := by
    intro y' ι h hy
    subst hy
    rw [Scheme.SpecToEquivOfField_symm_apply] at h
    exact ⟨ι, h⟩
  exact key _ _ ((Scheme.SpecToEquivOfField (GaloisField p n) (base g)).symm_apply_apply _)
    (basePt_eq t)

end RamanujanPeterssonGeneral
