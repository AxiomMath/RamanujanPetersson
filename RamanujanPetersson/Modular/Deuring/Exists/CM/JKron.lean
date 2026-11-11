module

public import Mathlib

/-!
# A non-square value of `c² + tc + q`

For `t² < 4q` there is an integer `c` with `N = c² + tc + q ≥ 2` not a square. The matrix
`[[t + c, -q], [1, c]]` of multiplication by `π + c` on the basis `(π, 1)` (`π² - tπ + q = 0`) is
then primitive of non-square determinant `N`.

## Main results

* `CM.exists_nonsquare_norm`: `c² + tc + q` takes a non-square value `≥ 2`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

/-- For `t² < 4q`, `c² + tc + q` takes a non-square value `N ≥ 2` at some integer `c`. -/
theorem exists_nonsquare_norm {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    ∃ (c : ℤ) (N : ℕ), (N : ℤ) = c ^ 2 + t * c + q ∧ 2 ≤ N ∧ ¬ IsSquare N := by
  set D : ℤ := 4 * q - t ^ 2 with hD
  have hDpos : 0 < D := by omega
  have habs : -|t| ≤ t := neg_abs_le t
  have habs0 : 0 ≤ |t| := abs_nonneg t
  have hq : (0:ℤ) ≤ q := by positivity
  have hN : 2 ≤ (D + |t| + 1) ^ 2 + t * (D + |t| + 1) + q := by
    have h1 : 0 ≤ (t + |t|) * (D + |t| + 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨D + |t| + 1, ((D + |t| + 1) ^ 2 + t * (D + |t| + 1) + q).toNat, ?_, ?_, ?_⟩
  · exact Int.toNat_of_nonneg (by linarith)
  · omega
  · rintro ⟨s, hs⟩
    have hs' : (((D + |t| + 1) ^ 2 + t * (D + |t| + 1) + q).toNat : ℤ) = (s : ℤ) * s := by
      exact_mod_cast hs
    rw [Int.toNat_of_nonneg (by linarith)] at hs'
    set m : ℤ := 2 * (D + |t| + 1) + t with hm
    have h4 : (2 * (s:ℤ)) ^ 2 = m ^ 2 + D := by rw [hm, hD]; nlinarith
    have hmD : D < m := by rw [hm]; nlinarith
    have hs0 : (0:ℤ) ≤ s := by positivity
    have : m < 2 * s := by nlinarith
    nlinarith

end RamanujanPetersson.CM
