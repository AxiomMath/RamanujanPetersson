module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Weights

/-!
# Kronecker–Hurwitz relation: the one-dimensional weight sums

For integers `g, m ≥ 1`, the cone weights `kap p (p - g + m) g` over `2g - m ≤ p ≤ g` and the form
weights `wt p g m` over `0 ≤ p ≤ g` add up to `Fg g m`, which is `m`, `g / 2 + 1 / 12` or `0`
according as `g < m`, `g = m` or `g > m`.

## Main definitions

* `KH.Fg`: the function `F(g, m)`.

## Main results

* `KH.arith_sum`: `∑_{p = 2g - m}^{g} kap p (p - g + m) g + ∑_{p = 0}^{g} wt p g m = Fg g m`.
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset

/-- The function `F(g, m)`: `m` if `g < m`, `g / 2 + 1 / 12` if `g = m`, and `0` if `g > m`. -/
def Fg (g m : ℤ) : ℚ := if g < m then m else if g = m then g / 2 + 1 / 12 else 0

/-- For `a < b` and `f : ℤ → ℚ` with `f a = u`, `f b = v` and `f p = c` for `a < p < b`,
`∑_{p ∈ [a, b]} f p = (b - a - 1) c + u + v`. -/
theorem sum_ends (a b : ℤ) (hab : a < b) (f : ℤ → ℚ) (u v c : ℚ) (hfa : f a = u) (hfb : f b = v)
    (hmid : ∀ p, a < p → p < b → f p = c) :
    ∑ p ∈ Icc a b, f p = (b - a - 1 : ℤ) * c + u + v := by
  have : Icc a b = insert a (insert b (Ioo a b)) := by
    ext x; simp only [mem_Icc, mem_insert, mem_Ioo]; omega
  rw [this, sum_insert (by simp; try omega), sum_insert (by simp; try omega),
    sum_congr rfl (fun p hp => hmid p (mem_Ioo.1 hp).1 (mem_Ioo.1 hp).2)]
  simp only [sum_const, Int.card_Ioo, nsmul_eq_mul]
  rw [hfa, hfb]
  have : ((b - a - 1).toNat : ℚ) = ((b - a - 1 : ℤ) : ℚ) := by
    have : (0 : ℤ) ≤ b - a - 1 := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  rw [this]; ring

/-- For `g, m ≥ 1`, `∑_{p = 2g - m}^{g} kap p (p - g + m) g + ∑_{p = 0}^{g} wt p g m = Fg g m`. -/
theorem arith_sum (g m : ℤ) (hg : 1 ≤ g) (hm : 1 ≤ m) :
    ∑ p ∈ Icc (2 * g - m) g, kap p (p - g + m) g + ∑ p ∈ Icc 0 g, wt p g m = Fg g m := by
  rcases lt_trichotomy g m with h | h | h
  · have h1 := sum_ends (2 * g - m) g (by omega) (fun p => kap p (p - g + m) g) (1 / 2) (1 / 2) 1
      (by simp (disch := omega) [kap, ite_eq_left, ite_eq_right])
      (by simp (disch := omega) [kap, ite_eq_left, ite_eq_right])
      (fun p hp1 hp2 => by simp (disch := omega) [kap, ite_eq_left, ite_eq_right])
    have h2 := sum_ends 0 g (by omega) (fun p => wt p g m) (1 / 2) (1 / 2) 1
      (by simp (disch := omega) [wt, ite_eq_left, ite_eq_right]; try norm_num)
      (by simp (disch := omega) [wt, ite_eq_left, ite_eq_right]; try norm_num)
      (fun p hp1 hp2 => by simp (disch := omega) [wt, ite_eq_left, ite_eq_right]; try norm_num)
    rw [h1, h2, Fg, ite_eq_left h]
    push_cast; ring
  · subst h
    have h1 : ∑ p ∈ Icc (2 * g - g) g, kap p (p - g + g) g = 1 / 6 := by
      have : Icc (2 * g - g) g = {g} := by ext x; simp; omega
      rw [this, sum_singleton]
      simp (disch := omega) [kap]
    have h2 := sum_ends 0 g (by omega) (fun p => wt p g g) (1 / 4) (1 / 6) (1 / 2)
      (by simp (disch := omega) [wt, ite_eq_left, ite_eq_right]; try norm_num)
      (by simp (disch := omega) [wt, ite_eq_left]; try norm_num)
      (fun p hp1 hp2 => by simp (disch := omega) [wt, ite_eq_left, ite_eq_right]; try norm_num)
    rw [h1, h2, Fg, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    push_cast; ring
  · have e1 : Icc (2 * g - m) g = ∅ := by ext x; simp; omega
    rw [e1, sum_empty, zero_add, Fg, ite_eq_right (by omega), ite_eq_right (by omega)]
    refine sum_eq_zero (fun p hp => ?_)
    simp only [wt]; rw [ite_eq_right (by simp at hp; omega)]

end RamanujanPetersson.KH
