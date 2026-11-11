module

public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.Compare
public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpGeom
public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpMain

/-!
# Lines of `E[ℓ]` stable under the endomorphism ring

Let `E_x` be an ordinary elliptic curve over `GaloisField p n`, `p ≥ 5`, and `ℓ ≠ p` a prime such
that `ℓ · endIndex x` divides the conductor of `ℤ[π]` (`UpCond x ℓ`). Then `E_x[ℓ]` has a line
stable under `End_F(E_x)`, and the quotient of `E_x` by such a line by an isogeny of degree `ℓ` has
`endIndex = ℓ · endIndex x`.

## Main definitions

* `UpCond`: `ℓ · endIndex x` divides the conductor of `ℤ[π]`.

## Main results

* `exists_endStable_line`: a subgroup of order `ℓ` stable under `End_F(E_x)`.
* `endIndex_eq_mul_of_endStable`: the quotient by it has `endIndex = ℓ · endIndex x`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]

/-- The condition that `(ℓ · endIndex x)² ∣ 4q - t²` and
`IsDiscMod ((4q - t²) / (ℓ · endIndex x)²)`, where `q = Nat.card (GaloisField p n)` and
`t = traceFrob (shortW x.1 x.2)`; that is, `ℓ · endIndex x` divides the conductor of `ℤ[π]`. -/
def UpCond (x : GaloisField p n × GaloisField p n) (ℓ : ℕ) : Prop :=
  ((ℓ * endIndex x : ℕ) : ℤ) ^ 2 ∣ 4 * (Nat.card (GaloisField p n) : ℤ) - traceFrob (shortW x.1 x.2) ^ 2 ∧
    IsDiscMod ((4 * (Nat.card (GaloisField p n) : ℤ) - traceFrob (shortW x.1 x.2) ^ 2) /
      ((ℓ * endIndex x : ℕ) : ℤ) ^ 2)

/-- If `E_x` is ordinary over `GaloisField p n` (`p ≥ 5`, `n ≥ 1`), `ℓ ≠ p` is prime and
`UpCond x ℓ` holds, then some subgroup `G` of the geometric points of `E_x` with `Nat.card G = ℓ`
is stable under `End_F(E_x)`. -/
theorem exists_endStable_line (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x : GaloisField p n × GaloisField p n) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCond x ℓ) :
    ∃ G : AddSubgroup (GeomPt (shortW x.1 x.2)), Nat.card G = ℓ ∧ EndStable x G := by
  have hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := nonsing_of_isElliptic x
  obtain ⟨ω, s, m, huniq, hω, hdisc⟩ := exists_basis_endF p hp5 n hn x hx hW
  have hb : Function.Bijective (coordMap ω) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · exact (huniq (coordMap ω a)).unique (y₁ := a) (y₂ := b) rfl hab
    · obtain ⟨uv, h, -⟩ := huniq z
      exact ⟨uv, h.symm⟩
  have hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndex_spec p hp5 n hn x hx hpt
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  obtain ⟨h1, h2⟩ := hup
  rw [hcard] at h1 h2
  push_cast at h1 h2
  obtain ⟨D, hD, hDmod⟩ := Up.disc_of_upcond ℓ (endIndex x) hℓ.pos hpos s m _ hdisc h1 h2
  obtain ⟨r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := Up.exists_root_of_disc ℓ hℓ s m D hD hDmod
  exact Up.exists_stable_line_core hp5 x hW ℓ hℓ hℓp ω hb s m r c d hω hc hd

/-- Let `E_x` be ordinary over `GaloisField p n` (`p ≥ 5`, `n ≥ 1`), `ℓ ≠ p` a prime with
`UpCond x ℓ`, and `φ : E_x → E_y` an isogeny of degree `ℓ` whose geometric kernel has order `ℓ` and
is stable under `End_F(E_x)`. Then `endIndex y = ℓ * endIndex x`. -/
theorem endIndex_eq_mul_of_endStable (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x y : GaloisField p n × GaloisField p n)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCond x ℓ)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (hφ : φ.degree = ℓ)
    (hker : Nat.card (geomKer φ) = ℓ) (hstab : EndStable x (geomKer φ)) :
    endIndex y = ℓ * endIndex x := by
  have hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := nonsing_of_isElliptic x
  have hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 := nonsing_of_isElliptic y
  have hdiv := endIndex_dvd_of_stable p hp5 n hn x y hx hy hW φ ℓ hℓ hℓp hφ hstab
  obtain ⟨ω, s, m, huniq, hω, hdisc⟩ := exists_basis_endF p hp5 n hn x hx hW
  have hb : Function.Bijective (coordMap ω) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · exact (huniq (coordMap ω a)).unique (y₁ := a) (y₂ := b) rfl hab
    · obtain ⟨uv, h, -⟩ := huniq z
      exact ⟨uv, h.symm⟩
  have hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndex_spec p hp5 n hn x hx hpt
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  obtain ⟨h1, h2⟩ := hup
  rw [hcard] at h1 h2
  push_cast at h1 h2
  obtain ⟨D, hD, hDmod⟩ := Up.disc_of_upcond ℓ (endIndex x) hℓ.pos hpos s m _ hdisc h1 h2
  obtain ⟨r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := Up.exists_root_of_disc ℓ hℓ s m D hD hDmod
  exact endIndex_eq_mul_core hp5 hn x y hW ℓ hℓ hℓp φ hφ hker hstab hdiv ω hb s m r c d hω hdisc hc hd

end RamanujanPetersson
