module

public import RamanujanPetersson.Modular.Deuring.Exists.CharP
public import RamanujanPetersson.Modular.Deuring.Exists.CharZero

/-!
# Existence of an ordinary curve with given trace (Deuring)

For `q = pⁿ`, `p ≥ 5`, `p ∤ t`, `t² < 4q`, some short Weierstrass curve over `F_q` has trace `t`.
It is obtained by reducing the CM curve of `ℤ[π]` at a prime above `p` and applying Deuring's
argument in characteristic `p`, with `c` chosen so that `p ∤ c² + tc + q` (`c = 1` unless
`t ≡ -1 (mod p)`, then `c = 2`).

## Main results

* `exists_c_not_dvd`: `p ∤ c² + tc + pⁿ` for `c = 1` or `c = 2`.
* `exists_traceFrob_eq_of_ordinary`: a short curve over `F_q` with trace `t`, for `p ∤ t`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- For a prime `p ≥ 5`, `n ≥ 1` and any `t ∈ ℤ`, some `c` (`c = 1` or `c = 2`) has
`p ∤ c² + tc + pⁿ`. -/
theorem exists_c_not_dvd (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) (t : ℤ) :
    ∃ c : ℤ, ¬ (p : ℤ) ∣ c ^ 2 + t * c + (p : ℤ) ^ n := by
  have hpn : (p : ℤ) ∣ (p : ℤ) ^ n := dvd_pow_self _ (by omega)
  by_cases h1 : (p : ℤ) ∣ 1 ^ 2 + t * 1 + (p : ℤ) ^ n
  · refine ⟨2, fun h2 => ?_⟩
    have a1 : (p : ℤ) ∣ 1 + t := by
      have := (dvd_add_left hpn).1 (by simpa using h1 : (p : ℤ) ∣ (1 + t) + (p : ℤ) ^ n)
      exact this
    have a2 : (p : ℤ) ∣ 4 + 2 * t := by
      have := (dvd_add_left hpn).1 (by simpa [add_assoc, mul_comm] using h2 :
        (p : ℤ) ∣ (4 + 2 * t) + (p : ℤ) ^ n)
      exact this
    have a3 : (p : ℤ) ∣ 2 := by
      have e : (2 : ℤ) = (4 + 2 * t) - 2 * (1 + t) := by ring
      rw [e]; exact dvd_sub a2 (dvd_mul_of_dvd_right a1 2)
    have := Int.le_of_dvd (by norm_num) a3
    omega
  · exact ⟨1, h1⟩

/-- **Deuring.** For a prime `p ≥ 5`, `n ≥ 1`, `p ∤ t` and `t² < 4pⁿ`, some nonsingular curve
`y² = x³ + ax + b` over `GaloisField p n` has trace `t`. -/
theorem exists_traceFrob_eq_of_ordinary (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  obtain ⟨c, hc⟩ := exists_c_not_dvd p hp5 n hn t
  obtain ⟨κ, _, _, _, _, W, _, γ, hγ⟩ := exists_reduction_cm p hp5 t c (p ^ n)
    (by exact_mod_cast ht) (by exact_mod_cast hc)
  exact exists_traceFrob_eq_of_endomorphism p hp5 n hn t hpt ht W c γ (by exact_mod_cast hγ)

end RamanujanPetersson
