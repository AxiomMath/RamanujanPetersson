module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Compare
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.UpGeom
import Mathlib.Algebra.CharP.Defs

/-!
# A Frobenius-stable line that is not stable under the endomorphism ring

For an ordinary elliptic curve `W` over `GaloisField p n` and a prime `ℓ ≠ p` dividing
`endIndexW W = [End(W) : ℤ[π]]`, some subgroup of order `ℓ` of `W[ℓ]` is stable under the Frobenius
endomorphism `π` but not under all of `End(W)`.

## Main results

* `exists_unstable_lineW`: such a subgroup exists.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse
open scoped WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]

/-- If `W` is ordinary over `GaloisField p n` (`n ≥ 1`) and `ℓ ≠ p` is a prime dividing
`endIndexW W`, some subgroup `G` of order `ℓ` of the geometric points of `W` is stable under the
Frobenius endomorphism but not under all endomorphisms (`¬ EndStableW W G`). -/
theorem exists_unstable_lineW (hn : 1 ≤ n) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdvd : ℓ ∣ endIndexW W) :
    ∃ G : AddSubgroup (GeomPt W), Nat.card G = ℓ ∧
      (∀ P ∈ G, act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny W.toAffine)) P ∈ G) ∧ ¬ EndStableW W G := by
  classical
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨P, hP, hgen⟩ := exists_generator_torsion_volc W hW ℓ hℓ.pos hcop
  obtain ⟨a, c, s, m, ω0, hb, hω0, hπ0, hc⟩ := exists_endDataW p n hn W hW
  set εx := OrdinaryEnd.ringEquiv hW with hεx
  set α0 : EndFW W := εx ω0 with hα0def
  have hα0 : εx.symm α0 = ω0 := by simp [hα0def]
  have hℓc : (ℓ : ℤ) ∣ c := by
    have : ℓ ∣ c.natAbs := hc ▸ hdvd
    exact Int.natCast_dvd.2 this
  let S : Set (GeomPt W) := {Q | (ℓ : ℤ) • Q = 0}
  have hΩ : (((ℓ : ℤ)) : AlgebraicClosure (GaloisField p n)) ≠ 0 := by
    intro h
    haveI : CharP (GaloisField p n) p :=
      (expChar_prime_iff (R := GaloisField p n) (Fact.out : p.Prime)).1 ‹_›
    haveI : CharP (AlgebraicClosure (GaloisField p n)) p :=
      charP_of_injective_algebraMap (algebraMap (GaloisField p n) _).injective p
    have h' : ((ℓ : ℕ) : AlgebraicClosure (GaloisField p n)) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure (GaloisField p n)) p] at h'
    exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h').symm
  have hScard : Nat.card S = ℓ ^ 2 := by
    have h := WeierstrassCurve.Affine.natCard_setOf_zsmul_eq_zero
      (W⁄(AlgebraicClosure (GaloisField p n))).toAffine (n := (ℓ : ℤ)) hΩ
    rw [Int.natAbs_natCast] at h
    exact h
  have hSle : ∀ H : AddSubgroup (GeomPt W), Finite H →
      (∀ Q ∈ S, Q ∈ H) → ℓ ^ 2 ≤ Nat.card H := by
    intro H hH hSH
    rw [← hScard]
    haveI := hH
    exact Nat.card_le_card_of_injective (fun Q : S => (⟨Q.1, hSH Q.1 Q.2⟩ : H))
      (fun Q Q' h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext h')
  have hα : ∀ α : EndFW W, ∃ u v : ℤ, α = u • Hom.id W.toAffine + v • α0 := by
    intro α
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 (εx.symm α)
    refine ⟨u, v, ?_⟩
    have hid : εx.symm (Hom.id W.toAffine) = 1 := by
      rw [← Hom.one_def]; exact map_one _
    apply εx.symm.injective
    rw [map_add, map_zsmul, map_zsmul, hid, hα0, ← hz]
    simp [coordMap]
  have hSgen : ∀ Q ∈ S, ∃ α : EndFW W, act α P = Q := by
    intro Q hQ
    have hQ' : ℓ • Q = 0 := by rw [← natCast_zsmul]; exact hQ
    obtain ⟨α, hα'⟩ := hgen Q hQ'
    exact ⟨α, by rw [act, Hom.pointMapHom_apply]; exact hα'⟩
  have hP0 : P ≠ 0 := by
    intro h0
    have := hSle ⊥ inferInstance (fun Q hQ => by
      obtain ⟨α, hα'⟩ := hSgen Q hQ
      rw [← hα', h0]
      simpa using (map_zero (act α)))
    have h1 : Nat.card (⊥ : AddSubgroup (GeomPt W)) = 1 := by simp
    rw [h1] at this
    have : 1 < ℓ ^ 2 := by nlinarith [hℓ.two_le]
    omega
  have hord : addOrderOf P = ℓ := addOrderOf_eq_prime hP hP0
  set G : AddSubgroup (GeomPt W) := AddSubgroup.zmultiples P with hG
  have hGcard : Nat.card G = ℓ := by
    rw [hG, Nat.card_zmultiples, hord]
  haveI hGfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  refine ⟨G, hGcard, ?_, ?_⟩
  · have hfrob : Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny W.toAffine) =
        a • Hom.id W.toAffine + c • α0 := by
      have hid : εx.symm (Hom.id W.toAffine) = 1 := by
        rw [← Hom.one_def]; exact map_one _
      apply εx.symm.injective
      show εx.symm (frobEnd_volc W) = _
      rw [hπ0, map_add, map_zsmul, map_zsmul, hid, hα0]
      simp
    have hfP : act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny W.toAffine)) P = a • P := by
      rw [hfrob, RamanujanPetersson.act_add, RamanujanPetersson.act_zsmul, RamanujanPetersson.act_zsmul, RamanujanPetersson.act_id]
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
      rw [← hα', hαuv, RamanujanPetersson.act_add, RamanujanPetersson.act_zsmul, RamanujanPetersson.act_zsmul, RamanujanPetersson.act_id]
      refine AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples P) _)
        (AddSubgroup.zsmul_mem _ (hst α0 P (AddSubgroup.mem_zmultiples P)) _))
    rw [hGcard] at this
    nlinarith [hℓ.two_le]

end RamanujanPeterssonGeneral
