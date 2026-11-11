module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import RamanujanPetersson.Gamma0.Geometric.Cover.FixedBase
public import RamanujanPetersson.Gamma0.Geometric.Cover.FixedGeneral

/-!
# Frobenius-fixed points on the fibre of a finite étale cover

For a finite étale `Y → U_g` and `t ∈ U_g(F_{p^n})`, the points of the fibre of `Y` at the
geometric base point that are fixed by the Frobenius element `baseFrob t` are as many as the
`F_{p^n}`-points of `Y` over `t`.

## Main results

* `natCard_fixed_baseFrob`: the fixed points of `baseFrob t` on the fibre of `Y` are as many as the
  morphisms `Spec F_{p^n} ⟶ Y` over `t`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]

/-- For a finite étale `Y` over `base g`, `n ≥ 1` and `t : BPoint g n`, the points `z` of the fibre
of `Y` at `basePoint g` with `baseFrob t • z = z` are as many as the morphisms
`f : Spec F_{p^n} ⟶ Y` with `f ≫ Y.hom = Spec.map (baseEval t)`. -/
theorem natCard_fixed_baseFrob (Y : FiniteEtaleOver (base g)) {n : ℕ} (hn : 1 ≤ n)
    (t : BPoint g n) :
    Nat.card {z : (finiteEtaleFiberFunctor (basePoint g)).obj Y // baseFrob t • z = z} =
      Nat.card {f : Spec (.of (GaloisField p n)) ⟶ Y.left //
        f ≫ Y.hom = Spec.map (CommRingCat.ofHom (baseEval t))} := by
  obtain ⟨ι, hι⟩ := exists_residue_embedding t
  letI : Algebra ((base g).residueField (baseClosed t).1) (GaloisField p n) := ι.hom.toAlgebra
  have hfin : Finite ((base g).residueField (baseClosed t).1) :=
    finite_residueField (baseHom g) (baseClosed t).1 (baseClosed t).2
  set d := residueDegree (baseHom g) (basePt t) with hd
  have hκ : Nat.card ((base g).residueField (baseClosed t).1) = p ^ d := by
    have := natCard_residueField_eq p 1 (baseHom g) (baseClosed t) (base_card (p := p))
    rw [one_mul] at this
    exact this
  have hK : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have hmod : Module.Finite ((base g).residueField (baseClosed t).1) (GaloisField p n) :=
    Module.Finite.of_finite
  set r := Module.finrank ((base g).residueField (baseClosed t).1) (GaloisField p n) with hr
  have hcard : Nat.card (GaloisField p n) =
      Nat.card ((base g).residueField (baseClosed t).1) ^ r :=
    Module.natCard_eq_pow_finrank (K := (base g).residueField (baseClosed t).1)
      (V := GaloisField p n)
  have hnd : n = d * r := by
    rw [hK, hκ, ← pow_mul] at hcard
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, zero_mul] at hnd; omega
    · exact h
  have hm : n / d = r := by rw [hnd]; exact Nat.mul_div_cancel_left r hd0
  have hcardK : Nat.card (GaloisField p n) =
      Nat.card ((base g).residueField (baseClosed t).1) ^ (n / d) := by
    rw [hm]; exact hcard
  have gen : ∀ c : FrobeniusData (basePoint g) (baseClosed t),
      Nat.card {z : (finiteEtaleFiberFunctor (basePoint g)).obj Y //
        (c.element⁻¹) ^ (n / d) • z = z} =
      Nat.card {f : Spec (.of (GaloisField p n)) ⟶ Y.left //
        f ≫ Y.hom = Spec.map (CommRingCat.ofHom (baseEval t))} := by
    intro c
    rw [inv_pow]
    have h1 : ∀ z : (finiteEtaleFiberFunctor (basePoint g)).obj Y,
        (c.element ^ (n / d))⁻¹ • z = z ↔ c.element ^ (n / d) • z = z := fun z => by
      rw [inv_smul_eq_iff, eq_comm]
    rw [Nat.card_congr (Equiv.subtypeEquivRight h1),
      natCard_fixed_element_pow c Y (n / d) (GaloisField p n) hcardK]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun a => ?_))
    have : Spec.map (CommRingCat.ofHom (algebraMap ((base g).residueField (baseClosed t).1)
        (GaloisField p n))) ≫ (base g).fromSpecResidueField (baseClosed t).1 =
        Spec.map (CommRingCat.ofHom (baseEval t)) := hι
    rw [this]
  exact gen _

end RamanujanPeterssonGeneral
