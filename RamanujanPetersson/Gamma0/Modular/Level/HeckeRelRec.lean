module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module

/-!
# A three-term recursion in an algebra

In a `ℂ`-algebra `A`, let `q : ℕ → A` satisfy `q 0 = 1` and `q 1 q (j + 1) = q (j + 2) + p c q j`
with `c` commuting with `q 1`. Then the sequence `H` with `H 0 = 2`, `H 1 = q 1` and
`H (j + 2) = q 1 H (j + 1) - p c H j` is `H (n + 2) = q (n + 2) - p c q n`.

## Main results

* `heckeRec_abstract`: the formula for `H (n + 2)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

/-- If `q 0 = 1`, `q 1 c = c q 1`, `q 1 q (j + 1) = q (j + 2) + p c q j` for all `j`, and
`H 0 = 2`, `H 1 = q 1`, `H (j + 2) = q 1 H (j + 1) - p c H j` for all `j`, then
`H (n + 2) = q (n + 2) - p c q n` for all `n`. -/
theorem heckeRec_abstract {A : Type*} [Ring A] [Algebra ℂ A] (p : ℂ) (q : ℕ → A) (c : A)
    (H : ℕ → A) (hq0 : q 0 = 1) (hcomm : q 1 * c = c * q 1)
    (hK : ∀ j, q 1 * q (j + 1) = q (j + 2) + p • (c * q j))
    (H0 : H 0 = (2 : ℂ) • 1) (H1 : H 1 = q 1)
    (Hrec : ∀ j, H (j + 2) = q 1 * H (j + 1) - p • (c * H j)) :
    ∀ n, H (n + 2) = q (n + 2) - p • (c * q n) := by
  have key : ∀ n, H (n + 2) = q (n + 2) - p • (c * q n) ∧
      H (n + 3) = q (n + 3) - p • (c * q (n + 1)) := by
    intro n
    induction n with
    | zero =>
      have k0 : q 1 * q 1 = q 2 + p • (c * q 0) := hK 0
      have k1 : q 1 * q 2 = q 3 + p • (c * q 1) := hK 1
      have h2 : H 2 = q 2 - p • (c * q 0) := by
        rw [Hrec 0, H1, H0, hq0]
        rw [hq0] at k0
        simp only [mul_smul_comm, mul_one] at k0 ⊢
        rw [k0]
        module
      refine ⟨h2, ?_⟩
      show H 3 = q 3 - p • (c * q 1)
      rw [Hrec 1, H1, h2, hq0]
      simp only [mul_sub, mul_smul_comm, mul_one, hcomm]
      rw [k1]
      module
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show H (n + 4) = q (n + 4) - p • (c * q (n + 2))
      have e1 := ih.1
      have e2 := ih.2
      have k1 : q 1 * q (n + 3) = q (n + 4) + p • (c * q (n + 2)) := hK (n + 2)
      have k0 : q 1 * q (n + 1) = q (n + 2) + p • (c * q n) := hK n
      have h4 : H (n + 4) = q 1 * H (n + 3) - p • (c * H (n + 2)) := Hrec (n + 2)
      have : q 1 * (c * q (n + 1)) = c * q (n + 2) + p • (c * (c * q n)) := by
        rw [← mul_assoc, hcomm, mul_assoc, k0, mul_add, mul_smul_comm]
      rw [h4, e1, e2]
      simp only [mul_sub, mul_smul_comm]
      rw [k1, this]
      module
  exact fun n => (key n).1

end RamanujanPeterssonGeneral
