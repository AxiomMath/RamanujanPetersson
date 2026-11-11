module

public import RamanujanPetersson.EllipticSums

/-!
# Definitions for the modular side

Hurwitz class numbers, short Weierstrass curves with their traces of Frobenius, and divisor sums.

## Main definitions

* `hurwitz N`: the Hurwitz class number `H(N)`: `H(0) = -1/12`; for `N > 0` the number of
  `SL₂(ℤ)`-classes of positive definite binary quadratic forms `[a, b, c]` with `4ac - b² = N`,
  counted via reduced forms (`|b| ≤ a ≤ c`, `b ≥ 0` if `|b| = a` or `a = c`), the classes of
  `a(x² + y²)` and `a(x² + xy + y²)` weighted `1/2`, `1/3`; `H(N) = 0` for `N < 0`. (`H(3) = 1/3`,
  `H(4) = 1/2`, `H(7) = 1`, `H(8) = 1`, `H(12) = 4/3`, `H(15) = 2`.)
* `hurwitzP p N = H(N) - p H(N/p²)` (the second term only when `p² ∣ N`): the weighted number of
  elliptic curves over `F_{pⁿ}` with trace `t` is `hurwitzP p (4pⁿ - t²) / 2` (Deuring–Schoof).
* `shortW a b`: the short Weierstrass curve `y² = x³ + a x + b`.
* `traceCount F t`: the number of `(a, b) ∈ F²` with `4a³ + 27b² ≠ 0` and `a_{shortW a b} = t`.
* `minDivSum k m = ∑_{d ∣ m} min(d, m/d)^k`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Finset

/-- The weight of a reduced form `[a, b, c]` in the Hurwitz class number. -/
def hurwitzWeight (a b c : ℤ) : ℚ :=
  if a = b ∧ b = c then 1 / 3 else if b = 0 ∧ a = c then 1 / 2 else 1

/-- `[a, b, c]` is a reduced positive definite form. -/
def IsReducedForm (a b c : ℤ) : Prop :=
  0 < a ∧ |b| ≤ a ∧ a ≤ c ∧ ((|b| = a ∨ a = c) → 0 ≤ b)

/-- `IsReducedForm a b c` is decidable. -/
instance (a b c : ℤ) : Decidable (IsReducedForm a b c) := by
  unfold IsReducedForm; infer_instance

/-- The Hurwitz class number `H(N)` (`H(0) = -1/12`, `H(N) = 0` for `N < 0`). -/
def hurwitz (N : ℤ) : ℚ :=
  if N = 0 then -1 / 12 else
    ∑ x ∈ Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = N,
      hurwitzWeight x.1 x.2.1 x.2.2

/-- `hurwitzP p N = H(N) - p H(N / p²)`, the correction only when `p² ∣ N`. -/
def hurwitzP (p : ℕ) (N : ℤ) : ℚ :=
  hurwitz N - if (p : ℤ) ^ 2 ∣ N then p * hurwitz (N / (p : ℤ) ^ 2) else 0

/-- The short Weierstrass curve `y² = x³ + a x + b`. -/
def shortW {F : Type*} [CommRing F] (a b : F) : WeierstrassCurve F := ⟨0, 0, 0, a, b⟩

/-- The number of nonsingular short Weierstrass curves over `F` with trace of Frobenius `t`. -/
def traceCount (F : Type*) [Field F] [Fintype F] [DecidableEq F] (t : ℤ) : ℕ :=
  #{x : F × F | 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t}

/-- `minDivSum k m = ∑_{d ∣ m} min(d, m/d)^k`. -/
def minDivSum (k m : ℕ) : ℕ := ∑ d ∈ m.divisors, min d (m / d) ^ k

end RamanujanPetersson
