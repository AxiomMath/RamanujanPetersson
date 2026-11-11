module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Weights

/-!
# Kronecker–Hurwitz relation: comparing `hurwitzWeight` with the half-weights

For a reduced form `[a, b, c]` with `b ≥ 0`, the weight `hurwitzWeight a b c` equals
`2 * wt b a c`, minus `1` when `0 < b < a < c`.

## Main results

* `KH.pw_weight`: `hurwitzWeight a b c + (if 0 < b ∧ b < a ∧ a < c then 1 else 0) = 2 * wt b a c`.
-/

@[expose] public section

namespace RamanujanPetersson.KH

/-- For a reduced form `[a, b, c]` with `b ≥ 0`,
`hurwitzWeight a b c + (if 0 < b ∧ b < a ∧ a < c then 1 else 0) = 2 * wt b a c`. -/
theorem pw_weight {a b c : ℤ} (h : IsReducedForm a b c) (hb : 0 ≤ b) :
    hurwitzWeight a b c + (if 0 < b ∧ b < a ∧ a < c then 1 else 0) = 2 * wt b a c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : b ≤ a := (abs_le.1 h2).2
  have h6 : (|b| = a ∨ a = c) → 0 ≤ b := h4
  unfold hurwitzWeight wt
  rcases lt_trichotomy b 0 with e1 | e1 | e1 <;> rcases lt_trichotomy b a with e2 | e2 | e2 <;>
  rcases lt_trichotomy a c with e3 | e3 | e3 <;>
  first | omega | (simp (disch := omega) [ite_eq_left, ite_eq_right]; try norm_num)

end RamanujanPetersson.KH
