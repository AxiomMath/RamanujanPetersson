module

public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.Fibre
public import RamanujanPetersson.Geometric.RhoTwo.PointsComparison

/-!
# The `F_{p^N}`-points of the fibre at `t`

For `t ∈ U_g(F_{p^N})` lying over the closed point `y` of degree `d`, evaluation at `t` factors
through an embedding `κ(y) → F_{p^N}`, so `d` divides `N` and `[F_{p^N} : κ(y)] = N / d`. The
`F_{p^N}`-points of the fibre `E_y` are then as many as the points of the elliptic curve
`C.map (baseEval t)` over `F_{p^N}`, the point at infinity included.

## Main definitions

* `pullbackPointsEquiv`: for a pullback square, the sections of the second projection over `s`
  correspond to the lifts of `s`.

## Main results

* `exists_algebra_rFib_points`: a `κ(y)`-algebra structure on `F_{p^N}` of degree `N / d`, with
  `d (N / d) = N`, for which `#E_y(F_{p^N}) = #(C.map (baseEval t))(F_{p^N})`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]
  (C : WeierstrassCurve (baseRing g)) [C.IsElliptic]


/-- For a pullback square `P = X ×_Z Y` (with projections `fst`, `snd`) and `s : T ⟶ Y`, the
morphisms `a : T ⟶ P` with `a ≫ snd = s` correspond to the morphisms `b : T ⟶ X` with
`b ≫ f = s ≫ g`. -/
def pullbackPointsEquiv {X Y Z T P : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {fst : P ⟶ X}
    {snd : P ⟶ Y} (h : IsPullback fst snd f g) (s : T ⟶ Y) :
    {a : T ⟶ P // a ≫ snd = s} ≃ {b : T ⟶ X // b ≫ f = s ≫ g} where
  toFun a := ⟨a.1 ≫ fst, by rw [Category.assoc, h.w, ← Category.assoc, a.2]⟩
  invFun b := ⟨h.lift b.1 s b.2, h.lift_snd _ _ _⟩
  left_inv a := by
    apply Subtype.ext
    apply h.hom_ext
    · simp
    · simp [a.2]
  right_inv b := by
    apply Subtype.ext
    simp

/-- The point of `base g` underlying `Spec.map (baseEval t)` (via `Scheme.SpecToEquivOfField`) is
`basePt t`. -/
theorem specToEquiv_fst {N : ℕ} (t : BPoint g N) :
    ((Scheme.SpecToEquivOfField (GaloisField p N) (base g))
      (Spec.map (CommRingCat.ofHom (baseEval t)))).1 = basePt t := by
  apply PrimeSpectrum.ext
  simp [Scheme.SpecToEquivOfField, basePt]
  show (PrimeSpectrum.comap (baseEval t) (IsLocalRing.closedPoint _)).asIdeal = _
  ext x
  simp [IsLocalRing.closedPoint, RingHom.mem_ker, IsLocalRing.maximalIdeal_eq_bot]

/-- If `W = W'` with `W'` elliptic over a finite field `K`, the `K`-points of the projective
Weierstrass family `projectionOf W` are as many as the points of `W'`, the point at infinity
included. -/
theorem natCard_projectionOf_eq {K : Type} [Field K] [Fintype K] (W W' : WeierstrassCurve K)
    [W'.IsElliptic] (h : W = W') :
    Nat.card (fieldValuedPoints (projectionOf W) K) = Nat.card W'.toAffine.Point := by
  subst h
  exact natCard_fieldValuedPoints_projectionOf W

/-- For `N ≥ 1` and `t : BPoint g N`, with `d` the residue degree of `basePt t` and
`y = baseClosed t`, there is a `κ(y)`-algebra structure on `GaloisField p N` of degree `N / d` with
`d * (N / d) = N`, for which the `F_{p^N}`-points of the fibre `rFibHom C y` are as many as the
points of `C.map (baseEval t)`. -/
theorem exists_algebra_rFib_points {N : ℕ} (hN : 1 ≤ N) (t : BPoint g N) :
    ∃ _ : Algebra (rRes (baseClosed t)) (GaloisField p N),
      Module.finrank (rRes (baseClosed t)) (GaloisField p N) =
          N / residueDegree (baseHom g) (basePt t) ∧
        residueDegree (baseHom g) (basePt t) * (N / residueDegree (baseHom g) (basePt t)) = N ∧
        Nat.card (fieldValuedPoints (rFibHom C (baseClosed t)) (GaloisField p N)) =
          Nat.card (C.map (baseEval t)).toAffine.Point := by
  have hx := specToEquiv_fst t
  have hφ := (Scheme.SpecToEquivOfField (GaloisField p N) (base g)).symm_apply_apply
    (Spec.map (CommRingCat.ofHom (baseEval t)))
  generalize (Scheme.SpecToEquivOfField (GaloisField p N) (base g))
    (Spec.map (CommRingCat.ofHom (baseEval t))) = e at hx hφ
  obtain ⟨x, φ⟩ := e
  simp only at hx
  subst hx
  change Spec.map φ ≫ (base g).fromSpecResidueField (basePt t) =
    Spec.map (CommRingCat.ofHom (baseEval t)) at hφ
  letI : Algebra (rRes (baseClosed t)) (GaloisField p N) := φ.hom.toAlgebra
  refine ⟨this, ?_⟩
  letI A1 : Algebra (ZMod p) (rRes (baseClosed t)) :=
    (fieldToResidue (baseHom g) (basePt t)).hom.toAlgebra
  haveI : IsScalarTower (ZMod p) (rRes (baseClosed t)) (GaloisField p N) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      have := RingHom.ext_zmod (algebraMap (ZMod p) (GaloisField p N))
        ((algebraMap (rRes (baseClosed t)) (GaloisField p N)).comp
          (algebraMap (ZMod p) (rRes (baseClosed t))))
      exact congrArg (fun f => f r) this
  have hres : residueDegree (baseHom g) (basePt t) =
      Module.finrank (ZMod p) (rRes (baseClosed t)) := rfl
  have hfin := Module.finrank_mul_finrank (ZMod p) (rRes (baseClosed t)) (GaloisField p N)
  rw [GaloisField.finrank p (by omega)] at hfin
  haveI : Module.Finite (ZMod p) (rRes (baseClosed t)) := Module.Finite.of_finite
  have hpos : 0 < Module.finrank (ZMod p) (rRes (baseClosed t)) := Module.finrank_pos
  have hq : N / Module.finrank (ZMod p) (rRes (baseClosed t)) =
      Module.finrank (rRes (baseClosed t)) (GaloisField p N) :=
    Nat.div_eq_of_eq_mul_left hpos (by rw [mul_comm]; exact hfin.symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [hres, hq]
  · rw [hres, hq]; exact hfin
  · have h1 : Spec.map (CommRingCat.ofHom (algebraMap (rRes (baseClosed t)) (GaloisField p N))) ≫
        (base g).fromSpecResidueField (basePt t) =
        Spec.map (CommRingCat.ofHom (baseEval t)) := hφ
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap (GaloisField p N) (GaloisField p N))) ≫
        Spec.map (CommRingCat.ofHom (baseEval t)) = Spec.map (CommRingCat.ofHom (baseEval t)) := by
      rw [Algebra.algebraMap_self]
      simp
    have e : fieldValuedPoints (rFibHom C (baseClosed t)) (GaloisField p N) ≃
        fieldValuedPoints (projectionOf ((C).map (baseEval t))) (GaloisField p N) :=
      (pullbackPointsEquiv (IsPullback.of_hasPullback (rFamHom C)
          ((base g).fromSpecResidueField (basePt t)))
        (Spec.map (CommRingCat.ofHom (algebraMap (rRes (baseClosed t)) (GaloisField p N))))).trans
      ((Equiv.subtypeEquivRight (fun b => Iff.of_eq
          ((congrArg (fun z => b ≫ rFamHom C = z) h1).trans
            (congrArg (fun z => b ≫ projectionOf (C) = z) h2.symm)))).trans
        (pullbackPointsEquiv (isPullback_mapMap (C) (baseEval t))
          (Spec.map (CommRingCat.ofHom (algebraMap (GaloisField p N) (GaloisField p N))))).symm)
    rw [Nat.card_congr e]
    exact natCard_projectionOf_eq _ _ rfl

end RamanujanPeterssonGeneral
