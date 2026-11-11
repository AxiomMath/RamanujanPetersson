module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Forms

/-!
# Kronecker–Hurwitz relation: the set `Ξ` of reduced forms with trace

`Xi N` is the set of pairs `(t, (a, b, c))` with `|t| ≤ 2N` and `[a, b, c]` a reduced form of
discriminant `b² - 4ac = t² - 4N`. The double sum of `hurwitzWeight a b c` over `t` and over the
reduced forms of discriminant `t² - 4N` is the sum over `Xi N`, and every element of `Xi N` has
`t ≡ b (mod 2)`.

## Main definitions

* `KH.Xi`: the pairs `(t, (a, b, c))` above.

## Main results

* `KH.sum_Xi`: the double sum over `t` and the forms of `BIG N` satisfying `Pred N t`, as a sum
  over `Xi N`.
* `KH.parity`: `4ac - b² = 4N - t²` implies that `t + b` is even.
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset

/-- The pairs `(t, (a, b, c))` with `|t| ≤ 2N` and `[a, b, c]` a reduced form of discriminant
`b² - 4ac = t² - 4N`. -/
def Xi (N : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ((Icc (-(2 * N : ℤ)) (2 * N)) ×ˢ BIG N).filter (fun z => Pred N z.1 z.2)

/-- `∑_{|t| ≤ 2N} ∑_{(a, b, c) ∈ BIG N, Pred N t (a, b, c)} hurwitzWeight a b c` equals
`∑_{(t, (a, b, c)) ∈ Xi N} hurwitzWeight a b c`. -/
theorem sum_Xi (N : ℕ) :
    ∑ t ∈ Icc (-(2 * N : ℤ)) (2 * N), ∑ y ∈ (BIG N).filter (Pred N t),
        hurwitzWeight y.1 y.2.1 y.2.2 =
      ∑ z ∈ Xi N, hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 := by
  rw [Xi, sum_filter, sum_product]
  refine sum_congr rfl (fun t _ => ?_)
  rw [sum_filter]

/-- If `4ac - b² = 4N - t²`, then `t + b` is even. -/
theorem parity {a b c t : ℤ} {N : ℕ} (h : 4 * a * c - b ^ 2 = 4 * (N : ℤ) - t ^ 2) :
    (t + b) % 2 = 0 := by
  by_contra hne
  have h1 : Odd (t + b) := Int.odd_iff.2 (by omega)
  have h2 : Odd (t - b) := by
    have : t - b = (t + b) - 2 * b := by ring
    rw [this]; exact h1.sub_even (even_two_mul b)
  have h3 : Odd ((t + b) * (t - b)) := h1.mul h2
  have h4 : (t + b) * (t - b) = 4 * ((N : ℤ) - a * c) := by linear_combination h
  rw [h4] at h3
  obtain ⟨k, hk⟩ := h3
  omega

end RamanujanPetersson.KH
