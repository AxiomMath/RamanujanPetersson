module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import Mathlib.RingTheory.ClassGroup.Basic
public import RamanujanPetersson.Modular.Deuring.Tate.SSEnd
public import RamanujanPetersson.Modular.Deuring.Tate.PrimePower
public import RamanujanPetersson.Modular.Deuring.Tate.CRT

/-!
# Local Tate for curves with `a_E² < 4q`

For every elliptic curve `E/F_q` with `a_E² < 4q`, ordinary or supersingular, Frobenius `π` is not
in `ℤ`, and `End_F(E)` is commutative of `ℤ`-rank `2`, an order in `ℚ(π)` (Waterhouse, Theorem 4.2
and §5). Saturation (an endomorphism killing `E[N]` lies in `N · End_F(E)`) then makes `E(F̄)[N]` a
cyclic `End_F(E)`-module for `p ∤ N`.

## Main definitions

* `commEnd`: the commutative ring `End_F(E)` when `a_E² < 4q`.

## Main results

* `hom_mul_comm_of_sq_lt`: `End_F(E)` is commutative.
* `finrank_hom_of_sq_lt`: `End_F(E)` has `ℤ`-rank `2`.
* `exists_generator_torsion_of_sq_lt`: `E(F̄)[N]` is a cyclic `End_F(E)`-module for `p ∤ N`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- If `a_E² < 4q`, then `End_F(E)` is commutative. -/
theorem hom_mul_comm_of_sq_lt {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ))
    (α β : TauCeti.Isogeny.Hom W.toAffine W.toAffine) : α * β = β * α := by
  have ht' : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := by
    rwa [Nat.card_eq_fintype_card]
  exact SS.hom_mul_comm W (SS.frobenius_notMem_range_of_sq_lt W ht') α β

/-- If `a_E² < 4q`, then `End_F(E)` has `ℤ`-rank `2`. -/
theorem finrank_hom_of_sq_lt {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) :
    Module.finrank ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 2 := by
  have ht' : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := by
    rwa [Nat.card_eq_fintype_card]
  exact SS.finrank_hom W (SS.frobenius_notMem_range_of_sq_lt W ht')

/-- If `a_E² < 4q`, `p ≥ 5` and `N > 0` is prime to `p`, then `E(F̄)[N]` is a cyclic
`End_F(E)`-module: some `P` with `N • P = 0` has every `Q` with `N • Q = 0` of the form `α(P)`,
`α ∈ End_F(E)`. -/
theorem exists_generator_torsion_of_sq_lt {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) (N : ℕ) (hN0 : 0 < N)
    (hN : N.Coprime p) [DecidableEq (AlgebraicClosure F)] :
    ∃ P : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • P = 0 ∧
      ∀ Q : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • Q = 0 →
        ∃ α : TauCeti.Isogeny.Hom W.toAffine W.toAffine,
          (α.map (algebraMap F (AlgebraicClosure F))).pointMap P = Q := by
  classical
  obtain ⟨P, hP, hgen⟩ := exists_generator_of_prime_pow (endAct W) N hN0 (fun ℓ hℓ hℓN => by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hne : ℓ ≠ p := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).1 hN.symm hℓN |>.elim
    exact exists_generator_prime_pow W ht ℓ hne (N.factorization ℓ))
  exact ⟨P, hP, fun Q hQ => by
    obtain ⟨r, hr⟩ := hgen Q hQ
    exact ⟨r, by rw [← endAct_apply]; exact hr⟩⟩

/-- `End_F(E)` as a commutative ring when `a_E² < 4q`. -/
abbrev commEnd {F : Type*} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) :
    CommRing (TauCeti.Isogeny.Hom W.toAffine W.toAffine) :=
  { (inferInstance : Ring (TauCeti.Isogeny.Hom W.toAffine W.toAffine)) with
    mul_comm := hom_mul_comm_of_sq_lt W ht }

end RamanujanPetersson
