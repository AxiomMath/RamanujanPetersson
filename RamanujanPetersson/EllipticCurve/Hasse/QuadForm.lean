module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Integer arithmetic of Manin's argument

A function `d : ℤ → ℤ → ℤ` with second differences `2` in `n` and `2q` in `m`, and the four values
`d 0 0 = 0`, `d 1 0 = q`, `d 0 1 = 1`, `d 1 1 = N`, is `q m² - (q+1-N) m n + n²`. If this is `≥ 0`
everywhere then `(q+1-N)² ≤ 4q`.

## Main results

* `closed_form`: the closed form `d m n = q m² - (q+1-N) m n + n²`.
* `sq_le_of_forall_nonneg`: a binary quadratic form `q m² - a m n + n²` with `0 < q` that is
  nonnegative on `ℤ²` has `a² ≤ 4q`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

/-- A function on `ℤ` with vanishing second difference and two adjacent zeros vanishes. -/
theorem eq_zero_of_second_diff (f : ℤ → ℤ) (h : ∀ n, f (n + 1) + f (n - 1) = 2 * f n)
    (h0 : f 0 = 0) (h1 : f 1 = 0) : ∀ n, f n = 0 := by
  have key : ∀ n : ℤ, f n = 0 ∧ f (n + 1) = 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have := h (i + 1)
      simp only [add_sub_cancel_right] at this
      linarith [ih.1, ih.2]
    | pred i ih =>
      have := h (-(i:ℤ))
      refine ⟨?_, by simpa using ih.1⟩
      have e : -(i:ℤ) - 1 + 1 = -i := by ring
      rw [e] at *
      linarith [ih.1, ih.2]
  exact fun n => (key n).1

/-- If `d : ℤ → ℤ → ℤ` satisfies `d m (n + 1) + d m (n - 1) = 2 d m n + 2`,
`d (m + 1) n + d (m - 1) n = 2 d m n + 2q`, `d 0 0 = 0`, `d 1 0 = q`, `d 0 1 = 1` and `d 1 1 = N`,
then `d m n = q m² - (q + 1 - N) m n + n²` for all `m`, `n`. -/
theorem closed_form (q N : ℤ) (d : ℤ → ℤ → ℤ)
    (hn : ∀ m n, d m (n + 1) + d m (n - 1) = 2 * d m n + 2)
    (hm : ∀ m n, d (m + 1) n + d (m - 1) n = 2 * d m n + 2 * q)
    (h00 : d 0 0 = 0) (h10 : d 1 0 = q) (h01 : d 0 1 = 1) (h11 : d 1 1 = N) :
    ∀ m n, d m n = q * m ^ 2 - (q + 1 - N) * m * n + n ^ 2 := by
  set g : ℤ → ℤ → ℤ := fun m n => d m n - (q * m ^ 2 - (q + 1 - N) * m * n + n ^ 2) with hg
  have gn : ∀ m n, g m (n + 1) + g m (n - 1) = 2 * g m n := by
    intro m n; have := hn m n; simp only [hg]; linarith
  have gm : ∀ m n, g (m + 1) n + g (m - 1) n = 2 * g m n := by
    intro m n; have := hm m n; simp only [hg]; linarith
  have g00 : g 0 0 = 0 := by simp [hg, h00]
  have g01 : g 0 1 = 0 := by simp [hg, h01]
  have g10 : g 1 0 = 0 := by simp [hg, h10]
  have g11 : g 1 1 = 0 := by simp [hg, h11]; ring
  intro m n
  have a0 := eq_zero_of_second_diff (g 0) (gn 0) g00 g01
  have a1 := eq_zero_of_second_diff (g 1) (gn 1) g10 g11
  have := eq_zero_of_second_diff (fun m => g m n) (fun m => gm m n) (a0 n) (a1 n)
  have := this m
  simp only [hg] at this
  linarith

/-- If `0 < q` and `q m² - a m n + n² ≥ 0` for all integers `m`, `n`, then `a² ≤ 4q`. -/
theorem sq_le_of_forall_nonneg (q a : ℤ) (hq : 0 < q)
    (h : ∀ m n : ℤ, 0 ≤ q * m ^ 2 - a * m * n + n ^ 2) : a ^ 2 ≤ 4 * q := by
  have := h a (2 * q)
  have h2 : 0 ≤ q * (4 * q - a ^ 2) := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hq (sub_pos.2 hc)]

end RamanujanPetersson.Hasse
