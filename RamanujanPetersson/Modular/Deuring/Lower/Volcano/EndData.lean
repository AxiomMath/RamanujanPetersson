module

public import RamanujanPetersson.Modular.Deuring.Bridge.OrderBasis
public import RamanujanPetersson.Modular.Deuring.Bridge.QuadOrder

/-!
# The Frobenius endomorphism in a `ℤ`-basis of `End_F(E_x)`

For a prime `p ≥ 5` and an ordinary nonsingular curve `E_x : y² = x³ + ax + b` over
`GaloisField p n`, the endomorphism ring has a `ℤ`-basis `1, ω` with `ω² = s ω - m`, and the
Frobenius endomorphism is `π = a + c ω` with `|c| = endIndex x`.

## Main results

* `exists_endData`: the basis `1, ω` and the coordinates `π = a + c ω`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- For a prime `p ≥ 5`, `n ≥ 1` and ordinary nonsingular `x` over `GaloisField p n`, there are
`ω : OrdinaryEnd hW` and integers `a`, `c`, `s`, `m` such that `(u, v) ↦ u + v ω` is a bijection
`ℤ × ℤ → OrdinaryEnd hW`, `ω² = s ω - m`, the Frobenius endomorphism is `a + c ω`, and
`|c| = endIndex x`. -/
theorem exists_endData (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) (_hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p) :
    ∃ (a c s m : ℤ) (ω : TauCeti.OrdinaryEnd hW),
      Function.Bijective (coordMap ω) ∧ ω ^ 2 = s * ω - m ∧
      (TauCeti.OrdinaryEnd.ringEquiv hW).symm (frobEnd x) = (a : TauCeti.OrdinaryEnd hW) + c * ω ∧
      c.natAbs = endIndex x := by
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have htr : traceFrob (shortW x.1 x.2) = (shortW x.1 x.2).frobeniusTrace :=
    traceFrob_eq_frobeniusTrace _
  have hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by
    rw [htr]; exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  have hend : endIndex x =
      (Subalgebra.toSubmodule
        (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic)]
  rw [hend]
  set t := traceFrob (shortW x.1 x.2) with ht
  have hdisc : t ^ 2 < 4 * (p : ℤ) ^ n := by
    have hle : t ^ 2 ≤ 4 * (p : ℤ) ^ n := by
      have := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card (W := shortW x.1 x.2)
      rw [hcard] at this; rw [htr]; exact_mod_cast this
    refine lt_of_le_of_ne hle fun h => hpt ?_
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact Int.Prime.dvd_pow' (p := p) Fact.out this
  have h' : frobEnd x * frobEnd x = (t : EndF x) * frobEnd x - ((p ^ n : ℕ) : EndF x) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      (shortW x.1 x.2).toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    unfold frobEnd
    rw [h, ← htr, zsmul_eq_mul, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  let ε := TauCeti.OrdinaryEnd.ringEquiv hW
  have hπ : (ε.symm (frobEnd x)) ^ 2 =
      (t : TauCeti.OrdinaryEnd hW) * ε.symm (frobEnd x) -
        (((p ^ n : ℕ) : ℤ) : TauCeti.OrdinaryEnd hW) := by
    apply ε.injective
    simp only [map_pow, map_sub, map_mul, map_intCast, RingEquiv.apply_symm_apply]
    rw [sq]; push_cast at h' ⊢; exact h'
  have hrank := TauCeti.OrdinaryEnd.finrank_eq_two hW
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := TauCeti.OrdinaryEnd hW) hrank (ε.symm (frobEnd x)) t ((p ^ n : ℕ) : ℤ)
      hπ (by push_cast; exact hdisc)
  have hind : (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index = c.natAbs := by
    have := index_adjoin_ringEquiv ε (ε.symm (frobEnd x))
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]; exact hidx
  refine ⟨a, c, s, m, ω, hb, hω, hπ', ?_⟩
  rw [← hind]

end RamanujanPetersson
