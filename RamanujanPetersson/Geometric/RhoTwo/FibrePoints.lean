module

public import RamanujanPetersson.Geometric.RhoTwo.Fibre
public import RamanujanPetersson.Geometric.RhoTwo.PointsComparison

/-!
# The `F_{p^N}`-points of the fibre at `t`

For `t ∈ U(F_{p^N})` with closed point `y` below it, `T ↦ t` factors through `κ(y) → F_{p^N}`, so
`d = deg y` divides `N`, `[F_{p^N} : κ(y)] = N / d`, and `E_y(F_{p^N}) = E_t(F_{p^N})` with
`E_t = projOf ((jFamCurve p).map (jLineEval t)) = projOf (ofJ t)`, whose points are those of the
Weierstrass curve `ofJ t`.

## Main definitions

* `pullbackPointsEquiv h s`: the points of a pullback over `s` as the lifts of `s`.

## Main results

* `exists_algebra_jFib_points`: the degree of `F_{p^N} / κ(y)` and the number of `F_{p^N}`-points
  of `E_y`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace RamanujanPetersson

variable {p : ℕ} [Fact p.Prime]


/-- Points of a pullback: sections over `s` of the second projection correspond to lifts of `s`. -/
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

/-- The image point of `Spec.map (jLineEval t)` is `jLinePt t`. -/
theorem specToEquiv_fst {N : ℕ} (t : JPoint (p := p) N) :
    ((Scheme.SpecToEquivOfField (GaloisField p N) (jLine p))
      (Spec.map (CommRingCat.ofHom (jLineEval t)))).1 = jLinePt t := by
  apply PrimeSpectrum.ext
  simp [Scheme.SpecToEquivOfField, jLinePt]
  show (PrimeSpectrum.comap (jLineEval t) (IsLocalRing.closedPoint _)).asIdeal = _
  ext x
  simp [IsLocalRing.closedPoint, RingHom.mem_ker, IsLocalRing.maximalIdeal_eq_bot]

/-- For a finite field `K` and `W = W'` with `W'` elliptic, the number of `K`-points of
`projectionOf W` is the number of points of `W'.toAffine.Point`. -/
theorem natCard_projectionOf_eq {K : Type} [Field K] [Fintype K] (W W' : WeierstrassCurve K)
    [W'.IsElliptic] (h : W = W') :
    Nat.card (fieldValuedPoints (projectionOf W) K) = Nat.card W'.toAffine.Point := by
  subst h
  exact natCard_fieldValuedPoints_projectionOf W

/-- For `N ≥ 1` and `t ∈ U(F_{p^N})` with closed point `y` below it, there is a `κ(y)`-algebra
structure on `F_{p^N}` with `[F_{p^N} : κ(y)] = N / deg y`, `deg y · (N / deg y) = N`, and
`#E_y(F_{p^N}) = #(ofJ t)(F_{p^N})`. -/
theorem exists_algebra_jFib_points {N : ℕ} (hN : 1 ≤ N) (t : JPoint (p := p) N) :
    ∃ _ : Algebra (jRes (jLineClosed t)) (GaloisField p N),
      Module.finrank (jRes (jLineClosed t)) (GaloisField p N) =
          N / residueDegree (jLineHom p) (jLinePt t) ∧
        residueDegree (jLineHom p) (jLinePt t) * (N / residueDegree (jLineHom p) (jLinePt t)) = N ∧
        Nat.card (fieldValuedPoints (jFibHom (jLineClosed t)) (GaloisField p N)) =
          Nat.card (WeierstrassCurve.ofJ t.1).toAffine.Point := by
  have hx := specToEquiv_fst t
  have hφ := (Scheme.SpecToEquivOfField (GaloisField p N) (jLine p)).symm_apply_apply
    (Spec.map (CommRingCat.ofHom (jLineEval t)))
  generalize (Scheme.SpecToEquivOfField (GaloisField p N) (jLine p))
    (Spec.map (CommRingCat.ofHom (jLineEval t))) = e at hx hφ
  obtain ⟨x, φ⟩ := e
  simp only at hx
  subst hx
  change Spec.map φ ≫ (jLine p).fromSpecResidueField (jLinePt t) =
    Spec.map (CommRingCat.ofHom (jLineEval t)) at hφ
  letI : Algebra (jRes (jLineClosed t)) (GaloisField p N) := φ.hom.toAlgebra
  refine ⟨this, ?_⟩
  letI A1 : Algebra (ZMod p) (jRes (jLineClosed t)) :=
    (fieldToResidue (jLineHom p) (jLinePt t)).hom.toAlgebra
  haveI : IsScalarTower (ZMod p) (jRes (jLineClosed t)) (GaloisField p N) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      have := RingHom.ext_zmod (algebraMap (ZMod p) (GaloisField p N))
        ((algebraMap (jRes (jLineClosed t)) (GaloisField p N)).comp
          (algebraMap (ZMod p) (jRes (jLineClosed t))))
      exact congrArg (fun f => f r) this
  have hres : residueDegree (jLineHom p) (jLinePt t) =
      Module.finrank (ZMod p) (jRes (jLineClosed t)) := rfl
  have hfin := Module.finrank_mul_finrank (ZMod p) (jRes (jLineClosed t)) (GaloisField p N)
  rw [GaloisField.finrank p (by omega)] at hfin
  haveI : Module.Finite (ZMod p) (jRes (jLineClosed t)) := Module.Finite.of_finite
  have hpos : 0 < Module.finrank (ZMod p) (jRes (jLineClosed t)) := Module.finrank_pos
  have hq : N / Module.finrank (ZMod p) (jRes (jLineClosed t)) =
      Module.finrank (jRes (jLineClosed t)) (GaloisField p N) :=
    Nat.div_eq_of_eq_mul_left hpos (by rw [mul_comm]; exact hfin.symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [hres, hq]
  · rw [hres, hq]; exact hfin
  · have h1 : Spec.map (CommRingCat.ofHom (algebraMap (jRes (jLineClosed t)) (GaloisField p N))) ≫
        (jLine p).fromSpecResidueField (jLinePt t) =
        Spec.map (CommRingCat.ofHom (jLineEval t)) := hφ
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap (GaloisField p N) (GaloisField p N))) ≫
        Spec.map (CommRingCat.ofHom (jLineEval t)) = Spec.map (CommRingCat.ofHom (jLineEval t)) := by
      rw [Algebra.algebraMap_self]
      simp
    have e : fieldValuedPoints (jFibHom (jLineClosed t)) (GaloisField p N) ≃
        fieldValuedPoints (projectionOf ((jFamCurve p).map (jLineEval t))) (GaloisField p N) :=
      (pullbackPointsEquiv (IsPullback.of_hasPullback (jFamHom p)
          ((jLine p).fromSpecResidueField (jLinePt t)))
        (Spec.map (CommRingCat.ofHom (algebraMap (jRes (jLineClosed t)) (GaloisField p N))))).trans
      ((Equiv.subtypeEquivRight (fun b => Iff.of_eq
          ((congrArg (fun z => b ≫ jFamHom p = z) h1).trans
            (congrArg (fun z => b ≫ projectionOf (jFamCurve p) = z) h2.symm)))).trans
        (pullbackPointsEquiv (isPullback_mapMap (jFamCurve p) (jLineEval t))
          (Spec.map (CommRingCat.ofHom (algebraMap (GaloisField p N) (GaloisField p N))))).symm)
    rw [Nat.card_congr e]
    exact natCard_projectionOf_eq _ _ (map_jFamCurve_jLineEval p t)

end RamanujanPetersson
