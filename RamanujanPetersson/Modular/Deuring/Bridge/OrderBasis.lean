module

public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex

/-!
# A `ℤ`-basis `{1, ω}` of `End_F(E)`

`End_F(E)` (ordinary) is free of rank 2 over `ℤ` with `1` primitive, so `O = ℤ ⊕ ℤω`,
`ω² = sω - m`; since `π = a + fω` with `f = [O : ℤ[π]]`, `t² - 4q = f² (s² - 4m)`.

## Main results

* `exists_basis_endF`: `End_F(E) = ℤ ⊕ ℤω` with `ω² = sω - m` and `f² (4m - s²) = 4q - t²`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- For an ordinary `E = E_{a,b}` over `F_{pⁿ}` (`p ≥ 5`) with trace `t`, there are `ω ∈ End_F(E)`
and `s, m ∈ ℤ` such that every endomorphism is `u + vω` for a unique `(u, v) ∈ ℤ²`, `ω² = sω - m`,
and `f² (4m - s²) = 4pⁿ - t²` for `f = endIndex x`. -/
theorem exists_basis_endF (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) (_hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p) :
    ∃ (ω : TauCeti.OrdinaryEnd hW) (s m : ℤ),
      (∀ z : TauCeti.OrdinaryEnd hW, ∃! uv : ℤ × ℤ, z = (uv.1 : TauCeti.OrdinaryEnd hW) +
        (uv.2 : TauCeti.OrdinaryEnd hW) * ω) ∧
      ω ^ 2 = (s : TauCeti.OrdinaryEnd hW) * ω - (m : TauCeti.OrdinaryEnd hW) ∧
      (endIndex x : ℤ) ^ 2 * (4 * m - s ^ 2) =
        4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2 := by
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
  refine ⟨ω, s, m, fun z => ?_, hω, ?_⟩
  · obtain ⟨uv, h1⟩ := hb.2 z
    refine ⟨uv, h1.symm, fun uv' h2 => hb.1 ?_⟩
    rw [h1]; exact h2.symm
  · rw [hind, Int.natCast_natAbs, sq_abs]
    have := hdq; push_cast at this; linarith


end RamanujanPetersson
