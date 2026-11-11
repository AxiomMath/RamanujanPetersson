module

public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Torsion

/-!
# The base-changed `p`-Frobenius `φ`

For `E₀ = shortW a b` over `F_p` with trace `0`, and `V = E₀ ⊗ F` (`V = E₀.map ι`), the base change
`φ` of the `p`-Frobenius is an endomorphism of `V` with `φ² = -p`, acting on `K`-points by
`(x, y) ↦ (x ^ p, y ^ p)`.

## Main results

* `shortW_map`: `(shortW a b).map f = shortW (f a) (f b)`.
* `exists_phi`: the endomorphism `φ` of `V` with `φ² = -p` acting by `(x, y) ↦ (xᵖ, yᵖ)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open WeierstrassCurve WeierstrassCurve.Affine

/-- The image of `y² = x³ + ax + b` under a ring map `f` is `y² = x³ + f(a) x + f(b)`. -/
lemma shortW_map {F K : Type*} [CommRing F] [CommRing K] (f : F →+* K) (a b : F) :
    (shortW a b).map f = shortW (f a) (f b) := by
  ext <;> simp [shortW]

universe u

/-- For `y² = x³ + ax + b` over `ZMod p` with trace `0` and `V` its base change along
`ι : ZMod p → F`, there is `φ ∈ End(V)` with `φ² = -p` that acts on the points of `V` over every
`F`-algebra `K` (a field) by `(x, y) ↦ (xᵖ, yᵖ)`. -/
theorem exists_phi (p : ℕ) [Fact p.Prime] {F : Type u} [Field F] (ι : ZMod p →+* F)
    (a b : ZMod p) [(shortW a b).IsElliptic] (h0 : traceFrob (shortW a b) = 0)
    (V : WeierstrassCurve F) (hV : V = (shortW a b).map ι) [V.IsElliptic] :
    ∃ φ : TauCeti.Isogeny.Hom V.toAffine V.toAffine,
      φ * φ = -((p : ℤ) : TauCeti.Isogeny.Hom V.toAffine V.toAffine) ∧
      ∀ (K : Type u) [Field K] [Algebra F K] [DecidableEq K]
        (x y : K) (h : (V.toAffine.map (algebraMap F K)).Nonsingular x y),
        ∃ h' : (V.toAffine.map (algebraMap F K)).Nonsingular (x ^ p) (y ^ p),
          (φ.map (algebraMap F K)).pointMap (Point.some x y h) = Point.some (x ^ p) (y ^ p) h' := by
  subst hV
  classical
  have hπ : TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny (shortW a b).toAffine) *
      TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny (shortW a b).toAffine) =
      -((p : ℤ) : TauCeti.Isogeny.Hom (shortW a b).toAffine (shortW a b).toAffine) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      (shortW a b).toAffine
    rw [TauCeti.Isogeny.Hom.mul_def, h, ← traceFrob_eq_frobeniusTrace, h0, zero_smul,
      zero_sub, Nat.card_zmod, nsmul_eq_mul, ← TauCeti.Isogeny.Hom.one_def, mul_one]
    simp
  refine ⟨(TauCeti.Isogeny.Hom.ofIsogeny
    (TauCeti.Isogeny.frobeniusIsogeny (shortW a b).toAffine)).map ι, ?_, ?_⟩
  · have := congrArg (TauCeti.Isogeny.Hom.mapRingHom ι) hπ
    rw [map_mul, map_neg, map_intCast] at this
    simpa only [TauCeti.Isogeny.Hom.mapRingHom_apply] using this
  · intro K _ _ _ x y hxy
    let P : (((shortW a b).map ι).toAffine.map (algebraMap F K)).Point := Point.some x y hxy
    rw [TauCeti.Isogeny.Hom.map_map]
    let : Algebra (ZMod p) K := ((algebraMap F K).comp ι).toAlgebra
    have h1 := TauCeti.Isogeny.Hom.pointMap_ofIsogeny_baseChangeFrobenius (K := K)
      (shortW a b).toAffine P
    have h2 : ((TauCeti.Isogeny.Hom.ofIsogeny
        (TauCeti.Isogeny.frobeniusIsogeny (shortW a b).toAffine)).map
          ((algebraMap F K).comp ι)).pointMap P =
        (TauCeti.Isogeny.Hom.ofIsogeny
          (TauCeti.Isogeny.baseChangeFrobenius K (shortW a b).toAffine)).pointMap P := by
      rw [TauCeti.Isogeny.Hom.ofIsogeny_map, TauCeti.Isogeny.baseChangeFrobenius_def]; rfl
    have h3 := h2.trans h1
    have hm := Point.map_some (_root_.FiniteField.frobeniusAlgHom (ZMod p) K)
      (W' := (shortW a b).toAffine) (x := x) (y := y) hxy
    simp only [_root_.FiniteField.coe_frobeniusAlgHom, ZMod.card] at hm
    exact ⟨_, h3.trans hm⟩

end RamanujanPetersson
