module

public import RamanujanPetersson.EllipticSums

/-!
# Homogeneity of `symTrace`

`h_k(c a, c² q) = c^k h_k(a, q)` for `h_k = symTrace k`.

## Main results

* `symTrace_mul_sq`: `symTrace k (c a) (c² q) = c^k symTrace k a q`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- `symTrace k (c a) (c² q) = c^k symTrace k a q`. -/
theorem symTrace_mul_sq (k : ℕ) (c a q : ℤ) :
    symTrace k (c * a) (c ^ 2 * q) = c ^ k * symTrace k a q := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [symTrace]
    | 1, _ => simp [symTrace]
    | (k + 2), ih =>
      simp only [symTrace]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

end RamanujanPetersson
