module

public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.Compare
public import RamanujanPetersson.Modular.Deuring.Tate.LocalTate
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import Mathlib.Algebra.CharP.Defs

/-!
# A Frobenius-stable line of `E[ℓ]` that is not stable under the endomorphism ring

Let `E_x` be an ordinary elliptic curve over `GaloisField p n`, `p ≥ 5`, and `ℓ ≠ p` a prime
dividing `endIndex x`. Then the Frobenius endomorphism acts on `E_x[ℓ]` as a scalar, so every line
of `E_x[ℓ]` is Frobenius-stable, and some line is not stable under `End_F(E_x)`.

## Main results

* `exists_unstable_line`: a subgroup of order `ℓ` that is Frobenius-stable but not `EndStable`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse
open scoped WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]

/-- Let `p ≥ 5`, `n ≥ 1`, `x` nonsingular and ordinary over `GaloisField p n`, and `ℓ ≠ p` a prime
dividing `endIndex x`. Some subgroup `G` of the geometric points of `E_x` with `Nat.card G = ℓ` is
stable under the Frobenius endomorphism but not `EndStable x G`. -/
theorem exists_unstable_line (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdvd : ℓ ∣ endIndex x) :
    ∃ G : AddSubgroup (GeomPt (shortW x.1 x.2)), Nat.card G = ℓ ∧
      (∀ P ∈ G, act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine)) P ∈ G) ∧ ¬ EndStable x G := by
  classical
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨P, hP, hgen⟩ := exists_generator_torsion hp5 (shortW x.1 x.2) hW ℓ hℓ.pos hcop
  obtain ⟨a, c, s, m, ω0, hb, hω0, hπ0, hc⟩ := exists_endData p hp5 n hn x hx hW
  set εx := OrdinaryEnd.ringEquiv hW with hεx
  set α0 : EndF x := εx ω0 with hα0def
  have hα0 : εx.symm α0 = ω0 := by simp [hα0def]
  have hℓc : (ℓ : ℤ) ∣ c := by
    have : ℓ ∣ c.natAbs := hc ▸ hdvd
    exact Int.natCast_dvd.2 this
  let S : Set (GeomPt (shortW x.1 x.2)) := {Q | (ℓ : ℤ) • Q = 0}
  have hΩ : (((ℓ : ℤ)) : AlgebraicClosure (GaloisField p n)) ≠ 0 := by
    intro h
    have : CharP (GaloisField p n) p :=
      (expChar_prime_iff (R := GaloisField p n) (Fact.out : p.Prime)).1 ‹_›
    have : CharP (AlgebraicClosure (GaloisField p n)) p :=
      charP_of_injective_algebraMap (algebraMap (GaloisField p n) _).injective p
    have h' : ((ℓ : ℕ) : AlgebraicClosure (GaloisField p n)) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure (GaloisField p n)) p] at h'
    exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h').symm
  have hScard : Nat.card S = ℓ ^ 2 := by
    have h := WeierstrassCurve.Affine.natCard_setOf_zsmul_eq_zero
      ((shortW x.1 x.2)⁄(AlgebraicClosure (GaloisField p n))).toAffine (n := (ℓ : ℤ)) hΩ
    rw [Int.natAbs_natCast] at h
    exact h
  have hSle : ∀ H : AddSubgroup (GeomPt (shortW x.1 x.2)), Finite H →
      (∀ Q ∈ S, Q ∈ H) → ℓ ^ 2 ≤ Nat.card H := by
    intro H hH hSH
    rw [← hScard]
    have := hH
    exact Nat.card_le_card_of_injective (fun Q : S => (⟨Q.1, hSH Q.1 Q.2⟩ : H))
      (fun Q Q' h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext h')
  have hα : ∀ α : EndF x, ∃ u v : ℤ, α = u • Hom.id (shortW x.1 x.2).toAffine + v • α0 := by
    intro α
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 (εx.symm α)
    refine ⟨u, v, ?_⟩
    have hid : εx.symm (Hom.id (shortW x.1 x.2).toAffine) = 1 := by
      rw [← Hom.one_def]; exact map_one _
    apply εx.symm.injective
    rw [map_add, map_zsmul, map_zsmul, hid, hα0, ← hz]
    simp [coordMap]
  have hSgen : ∀ Q ∈ S, ∃ α : EndF x, act α P = Q := by
    intro Q hQ
    have hQ' : ℓ • Q = 0 := by rw [← natCast_zsmul]; exact hQ
    obtain ⟨α, hα'⟩ := hgen Q hQ'
    exact ⟨α, by rw [act, Hom.pointMapHom_apply]; exact hα'⟩
  have hP0 : P ≠ 0 := by
    intro h0
    have := hSle ⊥ inferInstance (fun Q hQ => by
      obtain ⟨α, hα'⟩ := hSgen Q hQ
      rw [← hα', h0]
      simp)
    have h1 : Nat.card (⊥ : AddSubgroup (GeomPt (shortW x.1 x.2))) = 1 := by simp
    rw [h1] at this
    have : 1 < ℓ ^ 2 := by nlinarith [hℓ.two_le]
    omega
  have hord : addOrderOf P = ℓ := addOrderOf_eq_prime hP hP0
  set G : AddSubgroup (GeomPt (shortW x.1 x.2)) := AddSubgroup.zmultiples P with hG
  have hGcard : Nat.card G = ℓ := by
    rw [hG, Nat.card_zmultiples, hord]
  have hGfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  refine ⟨G, hGcard, ?_, ?_⟩
  · have hfrob : Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine) =
        a • Hom.id (shortW x.1 x.2).toAffine + c • α0 := by
      have hid : εx.symm (Hom.id (shortW x.1 x.2).toAffine) = 1 := by
        rw [← Hom.one_def]; exact map_one _
      apply εx.symm.injective
      change εx.symm (frobEnd x) = _
      rw [hπ0, map_add, map_zsmul, map_zsmul, hid, hα0]
      simp
    have hfP : act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine)) P = a • P := by
      rw [hfrob, act_add, act_zsmul, act_zsmul, act_id]
      obtain ⟨c1, hc1⟩ := hℓc
      have : c • act α0 P = 0 := by
        rw [hc1, mul_comm, mul_smul]
        have : (ℓ : ℤ) • act α0 P = 0 := by
          have h := (map_nsmul (act α0) ℓ P).symm
          rw [hP, map_zero] at h
          simpa using h
        rw [this, smul_zero]
      rw [this, add_zero]
    intro Q hQ
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hQ
    rw [map_zsmul, hfP, smul_comm]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples P) _) _
  · intro hst
    have := hSle G hGfin (fun Q hQ => by
      obtain ⟨α, hα'⟩ := hSgen Q hQ
      obtain ⟨u, v, hαuv⟩ := hα α
      rw [← hα', hαuv, act_add, act_zsmul, act_zsmul, act_id]
      refine AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples P) _)
        (AddSubgroup.zsmul_mem _ (hst α0 P (AddSubgroup.mem_zmultiples P)) _))
    rw [hGcard] at this
    nlinarith [hℓ.two_le]

end RamanujanPetersson
