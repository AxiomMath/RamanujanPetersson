module

public import RamanujanPetersson.Modular.Deuring.SS.Trace
public import RamanujanPetersson.Modular.Deuring.OutsideHasse
public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Traces divisible by `p` outside Waterhouse's list do not occur

For a prime `p ≥ 5` and `q = pⁿ` with `n ≥ 1`, an integer `t` with `p ∣ t`, `t ≠ 0`, `t² ≠ q` and
`t² ≠ 4q` is not the trace of Frobenius of any nonsingular short Weierstrass curve over `F_q`, in
accordance with Waterhouse's classification of the traces of Frobenius of elliptic curves over
finite fields.

## Main results

* `traceCount_eq_zero_of_dvd'`: `traceCount (GaloisField p n) t = 0` for such `t`.
-/

@[expose] public section

namespace RamanujanPetersson.SS

/-- Part of Waterhouse's classification of traces of Frobenius: for a prime `p ≥ 5`, `n ≥ 1` and an
integer `t` with `p ∣ t`, `t ≠ 0`, `t² ≠ pⁿ` and `t² ≠ 4pⁿ`, no nonsingular curve
`y² = x³ + a x + b` over `GaloisField p n` has trace of Frobenius `t`. -/
theorem traceCount_eq_zero_of_dvd' (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : (p : ℤ) ∣ t) (h0 : t ≠ 0) (h1 : t ^ 2 ≠ (p : ℤ) ^ n)
    (h2 : t ^ 2 ≠ 4 * (p : ℤ) ^ n) : traceCount (GaloisField p n) t = 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have h2F : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  unfold traceCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  obtain ⟨hx1, hx2⟩ := hx
  haveI : Fact (ExpChar (GaloisField p n) p) := ⟨ExpChar.prime hp⟩
  haveI hell : (shortW x.1 x.2).IsElliptic := isElliptic_shortW h2F _ _ hx1
  have htr : (shortW x.1 x.2).frobeniusTrace = t := by
    rw [← traceFrob_eq_frobeniusTrace]; exact hx2
  have hss : (shortW x.1 x.2).IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace, htr]
    exact hpt
  obtain ⟨d, hd4, hd⟩ := frobeniusTrace_sq_eq_of_supersingular p (shortW x.1 x.2) hss
  rw [htr, hcard] at hd
  push_cast at hd
  have hpodd : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    intro h
    have := Int.natCast_dvd_natCast.1 (by exact_mod_cast h : ((2 : ℕ) : ℤ) ∣ (p : ℤ))
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this
    omega
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := by
    intro h
    have := Int.natCast_dvd_natCast.1 (by exact_mod_cast h : ((3 : ℕ) : ℤ) ∣ (p : ℤ))
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 this
    omega
  interval_cases d
  · exact h0 (by simpa using hd)
  · exact h1 (by simpa using hd)
  · have hd' : t ^ 2 = 2 * (p : ℤ) ^ n := by rw [hd]; push_cast; ring
    have h2t : (2 : ℤ) ∣ t := Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨(p : ℤ) ^ n, hd'⟩
    obtain ⟨k, hk⟩ := h2t
    have : (2 : ℤ) ∣ (p : ℤ) ^ n := ⟨k ^ 2, by
      have : (2 : ℤ) * (p : ℤ) ^ n = 2 * (2 * k ^ 2) := by rw [← hd']; subst hk; ring
      omega⟩
    exact hpodd (Int.prime_two.dvd_of_dvd_pow this)
  · have hd' : t ^ 2 = 3 * (p : ℤ) ^ n := by rw [hd]; push_cast; ring
    have h3t : (3 : ℤ) ∣ t := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨(p : ℤ) ^ n, hd'⟩
    obtain ⟨k, hk⟩ := h3t
    have : (3 : ℤ) ∣ (p : ℤ) ^ n := ⟨k ^ 2, by
      have : (3 : ℤ) * (p : ℤ) ^ n = 3 * (3 * k ^ 2) := by rw [← hd']; subst hk; ring
      omega⟩
    exact hp3 (Int.prime_three.dvd_of_dvd_pow this)
  · exact h2 (by rw [hd]; push_cast; ring)

end RamanujanPetersson.SS
