module

public import RamanujanPetersson.Modular.Deuring.Lower.Ordinary
public import RamanujanPetersson.Modular.Deuring.Lower.Mass
public import RamanujanPetersson.Modular.Deuring.Exists.Supersingular
public import RamanujanPetersson.Modular.Deuring.HurwitzPrimeSq
public import RamanujanPetersson.Modular.Deuring.OutsideHasse

/-!
# The lower bound in the Deuring–Schoof formula

For a prime `p ≥ 5`, `n ≥ 1` and every `t ∈ ℤ`, the number `traceCount (GaloisField p n) t` of
nonsingular curves `y² = x³ + ax + b` over `GaloisField p n` with trace of Frobenius `t` is at
least `(pⁿ - 1)/2 · hurwitzP p (4pⁿ - t²)`.

## Main results

* `hurwitzP_le_traceCount`: this lower bound.
-/

@[expose] public section

namespace RamanujanPetersson

/-- For a prime `p ≥ 5`, `n ≥ 1` and every `t ∈ ℤ`,
`(pⁿ - 1)/2 · hurwitzP p (4pⁿ - t²) ≤ traceCount (GaloisField p n) t`. -/
theorem hurwitzP_le_traceCount (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) ≤
      (traceCount (GaloisField p n) t : ℚ) := by
  by_cases hlt : 4 * (p : ℤ) ^ n < t ^ 2
  · rw [hurwitzP_of_neg p Fact.out _ (by omega)]
    simp
  push Not at hlt
  by_cases hpt : (p : ℤ) ∣ t
  · by_cases h0 : t = 0
    · subst h0
      have := traceCount_zero_ge p hp5 n hn
      simpa using this
    by_cases h1 : t ^ 2 = (p : ℤ) ^ n
    · exact traceCount_ge_of_sq_eq p hp5 n hn t h1
    by_cases h2 : t ^ 2 = 4 * (p : ℤ) ^ n
    · have := traceCount_ge_of_sq_eq_four_mul p hp5 n hn t h2
      rwa [show 4 * (p : ℤ) ^ n - t ^ 2 = 0 by omega]
    rw [hurwitzP_eq_zero_of_dvd p Fact.out hp5 n hn t hpt hlt h0 h1 h2]
    simp
  · have hne : t ^ 2 ≠ 4 * (p : ℤ) ^ n := by
      intro h
      apply hpt
      have : (p : ℤ) ∣ t ^ 2 := by
        rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      exact Int.Prime.dvd_pow' (p := p) Fact.out this
    have hlt' : t ^ 2 < 4 * (p : ℤ) ^ n := lt_of_le_of_ne hlt hne
    have hnd : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 := by
      intro hd
      apply hpt
      have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ n - t ^ 2 := (dvd_pow_self (p : ℤ) (by norm_num)).trans hd
      have h2 : (p : ℤ) ∣ 4 * (p : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have : (p : ℤ) ∣ t ^ 2 := by
        have := dvd_sub h2 h1
        simpa using this
      exact Int.Prime.dvd_pow' (p := p) Fact.out this
    have := traceCount_ge_ordinary p hp5 n hn t hpt hlt'
    unfold hurwitzP
    rwa [ite_eq_right hnd, sub_zero]


end RamanujanPetersson
