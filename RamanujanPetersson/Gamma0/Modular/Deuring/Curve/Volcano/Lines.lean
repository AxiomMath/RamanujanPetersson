module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Compare
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.UpGeom
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.UpMain

/-!
# Ascending isogenies of ordinary elliptic curves

Let `W` be an ordinary elliptic curve over `GaloisField p n` and `ℓ ≠ p` a prime dividing the
conductor of `End(W)` (`UpCondW W ℓ`). Then `W[ℓ]` has a line stable under `End(W)`, and the
quotient `W'` by such a line has `endIndexW W' = ℓ · endIndexW W`.

## Main definitions

* `UpCondW W ℓ`: `ℓ · endIndexW W` divides the conductor of `ℤ[π]`.

## Main results

* `exists_endStable_lineW`: an `End(W)`-stable subgroup of order `ℓ` exists.
* `endIndex_eq_mul_of_endStableW`: the quotient by such a subgroup has
  `endIndexW W' = ℓ · endIndexW W`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]

/-- `ℓ · endIndexW W` divides the conductor of `ℤ[π]` (`π` the Frobenius endomorphism), i.e. `ℓ`
divides the conductor of `End(W)`: with `q = Nat.card (GaloisField p n)` and `t = traceFrob W`,
`(ℓ · endIndexW W)²` divides `4q - t²` and the quotient is `≡ 0, 3 (mod 4)` (`IsDiscMod`). -/
def UpCondW (W : WeierstrassCurve (GaloisField p n)) (ℓ : ℕ) : Prop :=
  ((ℓ * endIndexW W : ℕ) : ℤ) ^ 2 ∣ 4 * (Nat.card (GaloisField p n) : ℤ) - traceFrob W ^ 2 ∧
    IsDiscMod ((4 * (Nat.card (GaloisField p n) : ℤ) - traceFrob W ^ 2) /
      ((ℓ * endIndexW W : ℕ) : ℤ) ^ 2)

/-- If `W` is ordinary over `GaloisField p n` (`n ≥ 1`), `ℓ ≠ p` is prime and `UpCondW W ℓ` holds,
then some subgroup `G` of order `ℓ` of the geometric points of `W` is stable under all
endomorphisms of `W` (`EndStableW W G`). -/
theorem exists_endStable_lineW (hn : 1 ≤ n) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCondW W ℓ) :
    ∃ G : AddSubgroup (GeomPt W), Nat.card G = ℓ ∧ EndStableW W G := by
  obtain ⟨ω, s, m, huniq, hω, hdisc⟩ := exists_basis_endW p n hn W hW
  have hb : Function.Bijective (coordMap ω) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · exact (huniq (coordMap ω a)).unique (y₁ := a) (y₂ := b) rfl hab
    · obtain ⟨uv, h, -⟩ := huniq z
      exact ⟨uv, h.symm⟩
  have hpt : ¬ (p : ℤ) ∣ traceFrob W := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndexW_spec p n hn W hpt
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  obtain ⟨h1, h2⟩ := hup
  rw [hcard] at h1 h2
  push_cast at h1 h2
  obtain ⟨D, hD, hDmod⟩ := Up.disc_of_upcond ℓ (endIndexW W) hℓ.pos hpos s m _ hdisc h1 h2
  obtain ⟨r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := Up.exists_root_of_disc ℓ hℓ s m D hD hDmod
  exact Up.exists_stable_line_coreW W hW ℓ hℓ hℓp ω hb s m r c d hω hc hd

/-- If `W` is ordinary over `GaloisField p n` (`n ≥ 1`), `ℓ ≠ p` is prime, `UpCondW W ℓ` holds and
`φ : W → W'` is an isogeny of degree `ℓ` whose geometric kernel has order `ℓ` and is stable under
all endomorphisms of `W`, then `endIndexW W' = ℓ · endIndexW W`. -/
theorem endIndex_eq_mul_of_endStableW (hn : 1 ≤ n) (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCondW W ℓ)
    (φ : Isogeny W.toAffine W'.toAffine) (hφ : φ.degree = ℓ)
    (hker : Nat.card (geomKer φ) = ℓ) (hstab : EndStableW W (geomKer φ)) :
    endIndexW W' = ℓ * endIndexW W := by
  have hdiv := endIndex_dvd_of_stableW p n hn W W' hW φ ℓ hℓ hℓp hφ hstab
  obtain ⟨ω, s, m, huniq, hω, hdisc⟩ := exists_basis_endW p n hn W hW
  have hb : Function.Bijective (coordMap ω) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · exact (huniq (coordMap ω a)).unique (y₁ := a) (y₂ := b) rfl hab
    · obtain ⟨uv, h, -⟩ := huniq z
      exact ⟨uv, h.symm⟩
  have hpt : ¬ (p : ℤ) ∣ traceFrob W := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndexW_spec p n hn W hpt
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  obtain ⟨h1, h2⟩ := hup
  rw [hcard] at h1 h2
  push_cast at h1 h2
  obtain ⟨D, hD, hDmod⟩ := Up.disc_of_upcond ℓ (endIndexW W) hℓ.pos hpos s m _ hdisc h1 h2
  obtain ⟨r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := Up.exists_root_of_disc ℓ hℓ s m D hD hDmod
  exact endIndex_eq_mul_coreW hn W W' hW ℓ hℓ hℓp φ hφ hker hstab hdiv ω hb s m r c d hω hdisc hc hd

end RamanujanPeterssonGeneral
