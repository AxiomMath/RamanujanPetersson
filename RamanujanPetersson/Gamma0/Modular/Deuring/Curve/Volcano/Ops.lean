module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Lines
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Unstable

/-!
# One step down and one step up an ordinary isogeny volcano

For an ordinary elliptic curve `W` over `GaloisField p n` and a prime `ℓ ≠ p`, there is a curve
`W'` over the same field with the same trace of Frobenius whose index
`endIndexW W' = [End(W') : ℤ[π]]` is `endIndexW W / ℓ` if `ℓ ∣ endIndexW W`, and `ℓ · endIndexW W`
if `UpCondW W ℓ` holds.

## Main results

* `exists_step_downW`: if `ℓ ∣ endIndexW W`, some `W'` has `ℓ · endIndexW W' = endIndexW W`.
* `exists_step_upW`: if `UpCondW W ℓ`, some `W'` has `endIndexW W' = ℓ · endIndexW W`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson TauCeti TauCeti.Isogeny Waterhouse

variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]

/-- If `W` is ordinary over `GaloisField p n` (`n ≥ 1`) and `ℓ ≠ p` is a prime dividing
`endIndexW W`, there is an elliptic curve `W'` over the same field with
`traceFrob W' = traceFrob W` and `ℓ · endIndexW W' = endIndexW W`. -/
theorem exists_step_downW (hn : 1 ≤ n) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdvd : ℓ ∣ endIndexW W) :
    ∃ (W' : WeierstrassCurve (GaloisField p n)) (_ : W'.IsElliptic),
      traceFrob W' = traceFrob W ∧ ℓ * endIndexW W' = endIndexW W := by
  obtain ⟨G, hGcard, hGfrob, hns⟩ := exists_unstable_lineW hn W hW ℓ hℓ hℓp hdvd
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  have hcop : (Nat.card G).Coprime p := by
    rw [hGcard]; exact (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨W', hW', φ, hker, hdeg⟩ := exists_quotientW W G inferInstance hcop hGfrob
  refine ⟨W', hW', traceFrob_eq_of_isogeny_volc W W' φ, ?_⟩
  exact endIndex_eq_of_unstableW p n hn W W' hW φ ℓ hℓ hℓp (by rw [hdeg, hGcard])
    (by rw [hker]; exact hns)

/-- If `W` is ordinary over `GaloisField p n` (`n ≥ 1`), `ℓ ≠ p` is prime and `UpCondW W ℓ` holds,
there is an elliptic curve `W'` over the same field with `traceFrob W' = traceFrob W` and
`endIndexW W' = ℓ · endIndexW W`. -/
theorem exists_step_upW (hn : 1 ≤ n) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCondW W ℓ) :
    ∃ (W' : WeierstrassCurve (GaloisField p n)) (_ : W'.IsElliptic),
      traceFrob W' = traceFrob W ∧ endIndexW W' = ℓ * endIndexW W := by
  obtain ⟨G, hGcard, hst⟩ := exists_endStable_lineW hn W hW ℓ hℓ hℓp hup
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  have hcop : (Nat.card G).Coprime p := by
    rw [hGcard]; exact (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨W', hW', φ, hker, hdeg⟩ :=
    exists_quotientW W G inferInstance hcop (frob_mem_of_endStableW W G hst)
  refine ⟨W', hW', traceFrob_eq_of_isogeny_volc W W' φ, ?_⟩
  exact endIndex_eq_mul_of_endStableW hn W W' hW ℓ hℓ hℓp hup φ (by rw [hdeg, hGcard])
    (by rw [hker]; exact hGcard) (by rw [hker]; exact hst)

end RamanujanPeterssonGeneral
