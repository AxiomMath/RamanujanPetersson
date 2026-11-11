module

public import RamanujanPetersson.Modular.Basic

/-!
# Values of the Hurwitz class number `hurwitz`

`H(N) = 0` for `N < 0`, and `H(3) = 1/3`, `H(4) = 1/2`, `H(7) = H(8) = 1`, `H(12) = 4/3`,
`H(15) = 2`, `H(23) = 3`.

## Main results

* `hurwitz_of_neg`: `hurwitz N = 0` for `N < 0`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- `hurwitz N = 0` for `N < 0`. -/
theorem hurwitz_of_neg {N : ℤ} (hN : N < 0) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right hN.ne]
  apply Finset.sum_eq_zero
  intro x hx
  exfalso
  have := (Finset.mem_filter.1 hx).1
  simp only [Finset.mem_product, Finset.mem_Icc] at this
  omega

/-- `H(3) = 1/3`. -/
theorem hurwitz_three : hurwitz 3 = 1 / 3 := by
  unfold hurwitz; decide +kernel

/-- `H(4) = 1/2`. -/
theorem hurwitz_four : hurwitz 4 = 1 / 2 := by
  unfold hurwitz; decide +kernel

/-- `H(7) = 1`. -/
theorem hurwitz_seven : hurwitz 7 = 1 := by
  unfold hurwitz; decide +kernel

/-- `H(8) = 1`. -/
theorem hurwitz_eight : hurwitz 8 = 1 := by
  unfold hurwitz; decide +kernel

/-- `H(12) = 4/3`. -/
theorem hurwitz_twelve : hurwitz 12 = 4 / 3 := by
  unfold hurwitz; decide +kernel

/-- `H(15) = 2`. -/
theorem hurwitz_fifteen : hurwitz 15 = 2 := by
  unfold hurwitz; decide +kernel

/-- `H(23) = 3`. -/
theorem hurwitz_twentythree : hurwitz 23 = 3 := by
  unfold hurwitz; decide +kernel

end RamanujanPetersson
