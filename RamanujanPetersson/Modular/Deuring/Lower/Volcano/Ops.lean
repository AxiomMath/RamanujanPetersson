module

public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.Lines
public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.Unstable

/-!
# One step down and one step up the isogeny volcano

Let `E_x` be an ordinary elliptic curve over `GaloisField p n`, `p ≥ 5`, and `ℓ ≠ p` a prime. If
`ℓ ∣ endIndex x`, some curve `E_y` with the same trace of Frobenius has
`ℓ · endIndex y = endIndex x`; if `ℓ · endIndex x` divides the conductor of `ℤ[π]` (`UpCond x ℓ`),
some curve `E_y` with the same trace has `endIndex y = ℓ · endIndex x`.

## Main results

* `exists_step_down`: the curve `E_y` with `ℓ · endIndex y = endIndex x`.
* `exists_step_up`: the curve `E_y` with `endIndex y = ℓ · endIndex x`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]

/-- For a prime `p ≥ 5`, `2 ≠ 0` in `GaloisField p n`. -/
theorem two_ne_zero_gf (hp5 : 5 ≤ p) : (2 : GaloisField p n) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
  have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- Let `p ≥ 5`, `n ≥ 1`, `x` nonsingular and ordinary over `GaloisField p n`, and `ℓ ≠ p` a prime
dividing `endIndex x`. Some nonsingular `y` has
`traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2)` and `ℓ * endIndex y = endIndex x`. -/
theorem exists_step_down (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdvd : ℓ ∣ endIndex x) :
    ∃ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) ∧ ℓ * endIndex y = endIndex x := by
  have h2 := two_ne_zero_gf (n := n) hp5
  obtain ⟨G, hGcard, hGfrob, hns⟩ := exists_unstable_line hp5 hn x hx hW ℓ hℓ hℓp hdvd
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  have hcop : (Nat.card G).Coprime p := by
    rw [hGcard]; exact (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨y, hy, φ, hker, hdeg⟩ := exists_quotient hp5 h2 x hx G inferInstance hcop hGfrob
  letI := shortW_isElliptic (F := GaloisField p n) h2 y.1 y.2 hy
  refine ⟨y, hy, traceFrob_eq_of_isogeny x y φ, ?_⟩
  exact endIndex_eq_of_unstable p hp5 n hn x y hx hy hW φ ℓ hℓ hℓp (by rw [hdeg, hGcard])
    (by rw [hker]; exact hns)

/-- Let `p ≥ 5`, `n ≥ 1`, `x` nonsingular and ordinary over `GaloisField p n`, and `ℓ ≠ p` a prime
with `UpCond x ℓ`. Some nonsingular `y` has
`traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2)` and `endIndex y = ℓ * endIndex x`. -/
theorem exists_step_up (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCond x ℓ) :
    ∃ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) ∧ endIndex y = ℓ * endIndex x := by
  have h2 := two_ne_zero_gf (n := n) hp5
  obtain ⟨G, hGcard, hst⟩ := exists_endStable_line hp5 hn x hW ℓ hℓ hℓp hup
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  have hcop : (Nat.card G).Coprime p := by
    rw [hGcard]; exact (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨y, hy, φ, hker, hdeg⟩ :=
    exists_quotient hp5 h2 x hx G inferInstance hcop (frob_mem_of_endStable x G hst)
  letI := shortW_isElliptic (F := GaloisField p n) h2 y.1 y.2 hy
  refine ⟨y, hy, traceFrob_eq_of_isogeny x y φ, ?_⟩
  exact endIndex_eq_mul_of_endStable hp5 hn x y hW ℓ hℓ hℓp hup φ (by rw [hdeg, hGcard])
    (by rw [hker]; exact hGcard) (by rw [hker]; exact hst)

end RamanujanPetersson
