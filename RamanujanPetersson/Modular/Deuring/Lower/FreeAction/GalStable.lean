module

public import RamanujanPetersson.Modular.Deuring.Waterhouse.Geom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
public import Mathlib.FieldTheory.Finite.Extension

/-!
# Frobenius-stable subgroups of `E(F̄)` are `Gal(F̄/F)`-stable

For a finite field `F` with `q` elements, every `σ ∈ Gal(F̄/F)` agrees on any two given elements of
`F̄` with a power of the `q`-power Frobenius, and the Frobenius endomorphism of an elliptic curve
acts on `F̄`-points as the `q`-power map on coordinates. Hence a subgroup of `E(F̄)` stable under
the Frobenius endomorphism is stable under `Gal(F̄/F)`.

## Main results

* `Waterhouse.exists_pow_eq_of_galois`: `σ x = x ^ (q ^ i)` and `σ y = y ^ (q ^ i)` for some `i`.
* `Waterhouse.act_frobeniusIsogeny`: the Frobenius endomorphism acts as the `q`-power map.
* `Waterhouse.galois_stable_of_frob_stable`: a Frobenius-stable subgroup of `E(F̄)` is
  `Gal(F̄/F)`-stable.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Waterhouse

open TauCeti TauCeti.Isogeny WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

omit [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
/-- For `σ ∈ Gal(F̄/F)` and `x, y ∈ F̄` there is `i` with `σ x = x ^ (q ^ i)` and
`σ y = y ^ (q ^ i)`, `q = #F`. -/
theorem exists_pow_eq_of_galois {p : ℕ} [Fact p.Prime] [CharP F p]
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x y : AlgebraicClosure F) :
    ∃ i : ℕ, σ x = x ^ (Fintype.card F ^ i) ∧ σ y = y ^ (Fintype.card F ^ i) := by
  classical
  let S := IntermediateField.adjoin F ({x, y} : Set (AlgebraicClosure F))
  have : FiniteDimensional F S := IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral z)
  have : Finite S := Module.finite_of_finite F
  have : Normal F S := inferInstance
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow F p S
    (σ.restrictNormal S)
  have hx : x ∈ S := IntermediateField.subset_adjoin F _ (by simp)
  have hy : y ∈ S := IntermediateField.subset_adjoin F _ (by simp)
  refine ⟨i, ?_, ?_⟩
  · have := σ.restrictNormal_commutes S ⟨x, hx⟩
    rw [hi] at this
    simpa [Nat.card_eq_fintype_card] using this.symm
  · have := σ.restrictNormal_commutes S ⟨y, hy⟩
    rw [hi] at this
    simpa [Nat.card_eq_fintype_card] using this.symm

omit [DecidableEq F] in
/-- The Frobenius endomorphism acts on `Ω`-points as the `q`-power map on coordinates. -/
theorem act_frobeniusIsogeny (W : WeierstrassCurve F) [W.IsElliptic] (P : GeomPt W) :
    act (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) P =
      WeierstrassCurve.Affine.Point.map (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)) P := by
  have := Hom.pointMap_ofIsogeny_baseChangeFrobenius (K := AlgebraicClosure F) W.toAffine P
  rw [← this, baseChangeFrobenius_def]
  change (Hom.pointMapHom ((Hom.ofIsogeny _).map _)) P = _
  rw [Hom.ofIsogeny_map, Hom.pointMapHom_apply]
  rfl

omit [Fintype F] [DecidableEq F] in
/-- A Frobenius-stable subgroup of `E(F̄)` is stable under all of `Gal(F̄/F)`. -/
theorem galois_stable_of_frob_stable [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (W : WeierstrassCurve F) [W.IsElliptic] (G : AddSubgroup (GeomPt W))
    (hG : ∀ P ∈ G, act (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) P ∈ G)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∀ P ∈ G, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ G := by
  have := Fintype.ofFinite F
  intro P hP
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← WeierstrassCurve.Affine.Point.zero_def]
    erw [pointGaloisAction_apply, WeierstrassCurve.Affine.Point.map_zero]
    exact G.zero_mem
  obtain ⟨i, hx, hy⟩ := exists_pow_eq_of_galois (p := p) σ x y
  have key : ∀ Q ∈ G, (WeierstrassCurve.Affine.Point.map
      (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)) Q) ∈ G := fun Q hQ => by
    rw [← act_frobeniusIsogeny]; exact hG Q hQ
  have hiter : ∀ n : ℕ, ∀ Q ∈ G, ((WeierstrassCurve.Affine.Point.map
      (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)))^[n] Q) ∈ G := by
    intro n
    induction n with
    | zero => exact fun Q hQ => hQ
    | succ n ih =>
      intro Q hQ
      erw [Function.iterate_succ_apply]
      exact ih _ (key Q hQ)
  have hcoord : ∀ n : ℕ, ∃ (a b : AlgebraicClosure F)
      (h'' : (W⁄(AlgebraicClosure F)).toAffine.Nonsingular a b),
      ((WeierstrassCurve.Affine.Point.map
        (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)))^[n]
          (WeierstrassCurve.Affine.Point.some x y h)) =
        WeierstrassCurve.Affine.Point.some a b h'' ∧
      a = x ^ (Fintype.card F ^ n) ∧ b = y ^ (Fintype.card F ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨x, y, h, rfl, (by simp), (by simp)⟩
    | succ n ih =>
      obtain ⟨a, b, h'', hit, ha, hb⟩ := ih
      erw [Function.iterate_succ_apply', hit, WeierstrassCurve.Affine.Point.map_some]
      refine ⟨_, _, _, rfl, ?_, ?_⟩
      · simp [ha, pow_succ, pow_mul]
      · simp [hb, pow_succ, pow_mul]
  obtain ⟨a, b, h'', hit, ha, hb⟩ := hcoord i
  have hmem := hiter i _ hP
  erw [hit] at hmem
  have hxa : σ x = a := by rw [ha]; simpa using hx
  have hyb : σ y = b := by rw [hb]; simpa using hy
  have hEq : WeierstrassCurve.Affine.Point.map σ.toAlgHom
      (WeierstrassCurve.Affine.Point.some x y h) = WeierstrassCurve.Affine.Point.some a b h'' := by
    erw [WeierstrassCurve.Affine.Point.map_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hxa, hyb⟩
  erw [pointGaloisAction_apply, hEq]
  exact hmem

end RamanujanPetersson.Waterhouse
