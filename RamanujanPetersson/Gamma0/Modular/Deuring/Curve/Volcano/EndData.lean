module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Basic
public import RamanujanPetersson.Modular.Deuring.Bridge.QuadOrder

/-!
# The endomorphism ring of an ordinary curve as a quadratic order

For an ordinary elliptic curve `W` over `GaloisField p n`, the endomorphism ring has a `ℤ`-basis
`1, ω` with `ω² = sω - m`, in which the Frobenius endomorphism is `a + cω` with
`|c| = endIndexW W`.

## Main results

* `exists_endDataW`: the existence of such `a, c, s, m, ω`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- For an ordinary elliptic curve `W` over `GaloisField p n` (`n ≥ 1`) there are integers
`a, c, s, m` and `ω` in the endomorphism ring `TauCeti.OrdinaryEnd hW` such that `(x, y) ↦ x + yω`
is a bijection `ℤ × ℤ → TauCeti.OrdinaryEnd hW`, `ω² = sω - m`, the Frobenius endomorphism is
`a + cω`, and `|c| = endIndexW W`. -/
theorem exists_endDataW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] (hW : W.IsOrdinary p) :
    ∃ (a c s m : ℤ) (ω : TauCeti.OrdinaryEnd hW),
      Function.Bijective (coordMap ω) ∧ ω ^ 2 = s * ω - m ∧
      (TauCeti.OrdinaryEnd.ringEquiv hW).symm (frobEnd_volc W) = (a : TauCeti.OrdinaryEnd hW) + c * ω ∧
      c.natAbs = endIndexW W := by
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have htr : traceFrob W = W.frobeniusTrace :=
    traceFrob_eq_frobeniusTrace _
  have hpt : ¬ (p : ℤ) ∣ traceFrob W := by
    rw [htr]; exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  have hend : endIndexW W =
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({frobEnd_volc W} : Set (EndFW W)))).toAddSubgroup.index := by
    exact endIndexW_eq W
  rw [hend]
  set t := traceFrob W with ht
  have hdisc : t ^ 2 < 4 * (p : ℤ) ^ n := by
    have hle : t ^ 2 ≤ 4 * (p : ℤ) ^ n := by
      have := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card (W := W)
      rw [hcard] at this; rw [htr]; exact_mod_cast this
    refine lt_of_le_of_ne hle fun h => hpt ?_
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact Int.Prime.dvd_pow' (p := p) Fact.out this
  have h' : frobEnd_volc W * frobEnd_volc W = (t : EndFW W) * frobEnd_volc W - ((p ^ n : ℕ) : EndFW W) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      W.toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    unfold frobEnd_volc
    rw [h, ← htr, zsmul_eq_mul, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  let ε := TauCeti.OrdinaryEnd.ringEquiv hW
  have hπ : (ε.symm (frobEnd_volc W)) ^ 2 =
      (t : TauCeti.OrdinaryEnd hW) * ε.symm (frobEnd_volc W) -
        (((p ^ n : ℕ) : ℤ) : TauCeti.OrdinaryEnd hW) := by
    apply ε.injective
    simp only [map_pow, map_sub, map_mul, map_intCast, RingEquiv.apply_symm_apply]
    rw [sq]; push_cast at h' ⊢; exact h'
  have hrank := TauCeti.OrdinaryEnd.finrank_eq_two hW
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := TauCeti.OrdinaryEnd hW) hrank (ε.symm (frobEnd_volc W)) t ((p ^ n : ℕ) : ℤ)
      hπ (by push_cast; exact hdisc)
  have hind : (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({frobEnd_volc W} : Set (EndFW W)))).toAddSubgroup.index
      = c.natAbs := by
    have := index_adjoin_ringEquiv ε (ε.symm (frobEnd_volc W))
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]; exact hidx
  refine ⟨a, c, s, m, ω, hb, hω, hπ', ?_⟩
  rw [← hind]

end RamanujanPeterssonGeneral
