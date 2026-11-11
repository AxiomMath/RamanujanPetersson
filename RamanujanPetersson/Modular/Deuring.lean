module

public import RamanujanPetersson.Modular.Deuring.Total
public import RamanujanPetersson.Modular.Deuring.ClassNumberSum
public import RamanujanPetersson.Modular.Deuring.Lower.Assembly

/-!
# The Deuring–Schoof count of elliptic curves with given trace

For `q = pⁿ`, `p ≥ 5`: `∑_{E/F_q, a_E = t} 1/#Aut(E) = ½ (H(4q - t²) - p H((4q - t²)/p²))`
(Deuring; Waterhouse; Schoof, *Nonsingular plane cubic curves over finite fields*, JCTA 1987, Thm
4.6, rewritten with Hurwitz class numbers as in Kaplan–Petrow arXiv:1510.03980). Each
`F_q`-isomorphism class `E` is represented by `(q - 1)/#Aut(E)` pairs `(a, b)`, so the formula says
`traceCount F_q t = (q - 1)/2 · hurwitzP p (4q - t²)`. It follows from the lower bound
`(q - 1)/2 · hurwitzP p (4q - t²) ≤ traceCount F_q t`, valid for every `t`, since both sides have
the same total `q² - q` over `|t| ≤ 2q` (the Kronecker–Hurwitz class number relation).

## Main results

* `traceCount_eq_hurwitzP`: for a prime `p ≥ 5`, `n ≥ 1` and `t ∈ ℤ`, the number of nonsingular
  curves `y² = x³ + ax + b` over `GaloisField p n` with trace `t` is
  `(pⁿ - 1)/2 · hurwitzP p (4pⁿ - t²)`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- **Deuring–Schoof.** For a prime `p ≥ 5` and `n ≥ 1`, the number of pairs `(a, b)` over
`GaloisField p n` with `y² = x³ + ax + b` nonsingular and of trace `t` is
`(pⁿ - 1)/2 · hurwitzP p (4pⁿ - t²)`. -/
theorem traceCount_eq_hurwitzP (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) :
    (traceCount (GaloisField p n) t : ℚ) =
      ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) := by
  classical
  have hp : p.Prime := Fact.out
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p n hn0
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  by_cases ht : t ∈ Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n)
  · have hle : ∀ s ∈ Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n),
        ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - s ^ 2) ≤
          (traceCount (GaloisField p n) s : ℚ) :=
      fun s _ => hurwitzP_le_traceCount p hp5 n hn s
    have hsum : ∑ s ∈ Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n),
        ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - s ^ 2) =
        ∑ s ∈ Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n),
          (traceCount (GaloisField p n) s : ℚ) := by
      rw [← Finset.mul_sum, sum_hurwitzP p hp hp5 n hn]
      have h := sum_traceCount (F := GaloisField p n) h2 h3
      simp only [hcard, Nat.cast_pow] at h
      have h' := congrArg (Int.cast : ℤ → ℚ) h
      push_cast at h'
      rw [h']; ring
    exact ((Finset.sum_eq_sum_iff_of_le hle).1 hsum t ht).symm
  · have hq : (1 : ℤ) ≤ (p : ℤ) ^ n := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    have hlt : 2 * (p : ℤ) ^ n < |t| := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h0 : traceCount (GaloisField p n) t = 0 := by
      unfold traceCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x - ⟨-, hx⟩
      have := abs_traceFrob_le (shortW x.1 x.2)
      rw [hx, hcard] at this
      push_cast at this
      linarith
    rw [h0, hurwitzP_of_neg p hp _ (by nlinarith [abs_mul_abs_self t, abs_nonneg t])]
    simp

end RamanujanPetersson
