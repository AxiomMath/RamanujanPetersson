module

public import RamanujanPetersson.Modular.Deuring.Exists.SS.BaseChange
public import RamanujanPetersson.Modular.Deuring.Exists.SS.AutBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import RamanujanPetersson.Modular.Deuring.Tate.LocalTateSS
public import RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndMain

/-!
# `End_{F_q}` of a base-changed trace-zero curve, `q = pⁿ`, `n` odd

Let `E₀/F_p` have `a_p = 0`, `E = E₀ ⊗ F_q`, `n = 2k + 1`, and let `φ` be the base change of the
`p`-Frobenius of `E₀` (`Hom.map`, an `F_q`-endomorphism of `E`). Then `φ² = -p` (the characteristic
polynomial `ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny` with `a_p = 0`, base
changed), and the `q`-Frobenius of `E` is `φⁿ = (-p)^k φ` (both pull back functions by `f ↦ f^q`).
So `ℤ[π] ⊆ ℤ[φ] ⊆ End_F(E)`, `[ℤ[φ] : ℤ[π]] = p^k`, and `End_F(E)` (rank 2, commutative,
`finrank_hom_of_sq_lt`) lies in `O_K`, `K = ℚ(√-p)` (each `ψ` is integral:
`ψ² - tr ψ · ψ + deg ψ = 0` and `ψ ∈ ℚ(φ)`). `O_K = ℤ[φ]` unless `p ≡ 3 mod 4`, where
`O_K = ℤ[(1+φ)/2]` and `(1+φ)/2 ∈ End_F(E)` iff `1 + φ` kills `E[2]` (an endomorphism killing
`E[2]` factors through `[2]`) iff `φ = Frob_p` fixes `E[2]` iff `x³ + a x + b` splits over `F_p`.

For `n` odd and `p ≥ 5`, a trace-zero curve has `Aut_F = ±1`: a unit `ζ ≠ ±1` would give
`ζ = u + vπ ∈ ℚ(π)` with `ζ² = -1` or `ζ² + ζ + 1 = 0`, forcing `q` or `3q` to be a rational
square.

## Main results

* `autCard_le_two_of_traceFrob_zero`: `#Aut_F ≤ 2` for a trace-zero curve over `F_q`, `n` odd.
* `exists_endBasis_sqrt`: `End_F(E) = ℤ[√-p]` unless `p ≡ 3 mod 4` and the cubic splits over `F_p`.
* `exists_endBasis_half`: `End_F(E) = ℤ[(1 + √-p)/2]` when `p ≡ 3 mod 4` and the cubic splits.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- For a prime `p ≥ 5`, `n` odd, and a nonsingular `y = (a, b)` over `GaloisField p n` with trace
`0`, `autCard y ≤ 2`. -/
theorem autCard_le_two_of_traceFrob_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : Odd n) (y : GaloisField p n × GaloisField p n) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    (h0 : traceFrob (shortW y.1 y.2) = 0) : autCard y ≤ 2 := by
  classical
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod p) (GaloisField p n)) 2]
    intro h
    have := (map_eq_zero_iff _ (algebraMap (ZMod p) (GaloisField p n)).injective).mp h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast this)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod p) (GaloisField p n)) 3]
    intro h
    have := (map_eq_zero_iff _ (algebraMap (ZMod p) (GaloisField p n)).injective).mp h
    have := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast this)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : (shortW y.1 y.2).IsElliptic := shortW_isElliptic h2 _ _ hy
  rw [autCard_eq_card_units h2 h3 y hy]
  by_contra hlt
  rw [not_le] at hlt
  set W := (shortW y.1 y.2).toAffine with hW
  set π : TauCeti.Isogeny.Hom W W :=
    TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W) with hπdef
  have hcard : Nat.card (GaloisField p n) = p ^ n :=
    GaloisField.card p n (by rintro rfl; simp at hn)
  have htr : (shortW y.1 y.2).frobeniusTrace = 0 := by
    rw [← traceFrob_eq_frobeniusTrace]; exact h0
  have hππ : π * π = -((((p : ℤ) ^ n : ℤ)) : TauCeti.Isogeny.Hom W W) := by
    have := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W
    rw [TauCeti.Isogeny.Hom.mul_def]
    rw [this, htr, hcard]
    simp
  have hπ : π.dual = -π := by
    have := TauCeti.Isogeny.ofIsogeny_dualFrobeniusIsogeny W
    rw [hπdef, TauCeti.Isogeny.Hom.dual_ofIsogeny, TauCeti.Isogeny.dual_frobeniusIsogeny, this, htr]
    simp
  have hcomm : ∀ w : TauCeti.Isogeny.Hom W W, π * w = w * π := fun w =>
    TauCeti.Isogeny.Hom.frobenius_comp w
  have hsub : (Set.univ : Set (TauCeti.Isogeny.Hom W W)ˣ) ⊆ {1, -1} := by
    intro u _
    have := eq_one_or_neg_one_of_degree_eq_one p hp5 n hn π hcomm hπ hππ
      (u : TauCeti.Isogeny.Hom W W) (TauCeti.Isogeny.Hom.degree_coe_units u)
    rcases this with h | h
    · left; exact Units.ext h
    · right; exact Units.ext (by simpa using h)
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_univ] at this
  have h2' : ({1, -1} : Set (TauCeti.Isogeny.Hom W W)ˣ).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by simp)
  omega

/-- `End_F = ℤ[√-p]`: let `x = (a, b)` over `ZMod p` (`p ≥ 5`) be nonsingular of trace `0`, `n`
odd, and suppose `p ≡ 1 mod 4` or `X³ + aX + b` does not split over `F_p`. Then the
`GaloisField p n`-endomorphism ring of `E_x` is `ℤ ⊕ ℤω` with `ω² = -p`, and
`endIndex² · 4p = 4pⁿ`. -/
theorem exists_endBasis_sqrt (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : Odd n)
    (x : ZMod p × ZMod p) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (h0 : traceFrob (shortW x.1 x.2) = 0)
    (hns : p % 4 = 1 ∨ ¬ ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
      X ^ 3 + x.1 * X + x.2 = (X - e₁) * (X - e₂) * (X - e₃))
    [(shortW (bcAB p n x).1 (bcAB p n x).2).IsElliptic] :
    ∃ ω : EndF (bcAB p n x),
      (∀ z : EndF (bcAB p n x), ∃! uv : ℤ × ℤ,
        z = ((uv.1 : ℤ) : EndF (bcAB p n x)) + ((uv.2 : ℤ) : EndF (bcAB p n x)) * ω) ∧
      ω ^ 2 = ((0 : ℤ) : EndF (bcAB p n x)) * ω - ((p : ℤ) : EndF (bcAB p n x)) ∧
      (endIndex (bcAB p n x) : ℤ) ^ 2 * (4 * p) = 4 * (p : ℤ) ^ n := by
  obtain ⟨ω, hb, h⟩ := endBasis_core p hp5 n hn x hx h0
  rcases h with ⟨h1, h2, -⟩ | ⟨h4, h5, -, -⟩
  · exact ⟨ω, hb, h1, h2⟩
  · rcases hns with h | h
    · omega
    · exact absurd h5 h

/-- `End_F = O_K` for `p ≡ 3 mod 4` with full rational `2`-torsion: let `x = (a, b)` over `ZMod p`
(`p ≥ 5`) be nonsingular of trace `0`, `n` odd, and suppose `X³ + aX + b` splits over `F_p`. Then
the `GaloisField p n`-endomorphism ring of `E_x` is `ℤ ⊕ ℤω` with `ω² = ω - (p + 1)/4`, and
`endIndex² · p = 4pⁿ`. -/
theorem exists_endBasis_half (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (_hp4 : p % 4 = 3) (n : ℕ)
    (hn : Odd n) (x : ZMod p × ZMod p) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (h0 : traceFrob (shortW x.1 x.2) = 0)
    (hs : ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
      X ^ 3 + x.1 * X + x.2 = (X - e₁) * (X - e₂) * (X - e₃))
    [(shortW (bcAB p n x).1 (bcAB p n x).2).IsElliptic] :
    ∃ ω : EndF (bcAB p n x),
      (∀ z : EndF (bcAB p n x), ∃! uv : ℤ × ℤ,
        z = ((uv.1 : ℤ) : EndF (bcAB p n x)) + ((uv.2 : ℤ) : EndF (bcAB p n x)) * ω) ∧
      ω ^ 2 = ((1 : ℤ) : EndF (bcAB p n x)) * ω - (((p + 1) / 4 : ℤ) : EndF (bcAB p n x)) ∧
      (endIndex (bcAB p n x) : ℤ) ^ 2 * p = 4 * (p : ℤ) ^ n := by
  obtain ⟨ω, hb, h⟩ := endBasis_core p hp5 n hn x hx h0
  rcases h with ⟨-, -, h3⟩ | ⟨-, -, h1, h2⟩
  · exact absurd hs h3
  · exact ⟨ω, hb, h1, h2⟩

end RamanujanPetersson
