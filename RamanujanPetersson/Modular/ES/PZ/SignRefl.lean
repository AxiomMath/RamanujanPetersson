module

public import RamanujanPetersson.Modular.ES.PZ.Sign

/-!
# The Popa–Zagier coefficient functions depend only on signs

Each coefficient function `pzT1`, `pzT2`, `pzT3`, `pzT4`, `pzE`, `pzH`, `pzX`, `pzY`, `pzZ` at
`[[a, b], [c, d]]` equals the corresponding function `pzT1S`, …, `pzZS` of the sign vector
`sgOf a b c d`.

## Main results

* `pzT1_eq`: `pzT1 !![a, b; c, d] = pzT1S (sgOf a b c d)`; likewise `pzT2_eq`, `pzT3_eq`,
  `pzT4_eq`, `pzE_eq`, `pzH_eq`, `pzX_eq`, `pzY_eq`, `pzZ_eq`.
-/

@[expose] public section

namespace RamanujanPetersson


/-- `pzT1` at `[[a, b], [c, d]]` equals `pzT1S` of the sign vector `sgOf a b c d`. -/
theorem pzT1_eq (a b c d : ℤ) : pzT1 !![a, b; c, d] = pzT1S (sgOf a b c d) := by
  simp only [pzT1, pzT1S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((c : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((a - c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2] <;>
    norm_num)


/-- `pzT2` at `[[a, b], [c, d]]` equals `pzT2S` of the sign vector `sgOf a b c d`. -/
theorem pzT2_eq (a b c d : ℤ) : pzT2 !![a, b; c, d] = pzT2S (sgOf a b c d) := by
  simp only [pzT2, pzT2S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((d - b : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((d : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h3 | h3 | h3
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2] <;>
    norm_num)


/-- `pzT3` at `[[a, b], [c, d]]` equals `pzT3S` of the sign vector `sgOf a b c d`. -/
theorem pzT3_eq (a b c d : ℤ) : pzT3 !![a, b; c, d] = pzT3S (sgOf a b c d) := by
  simp only [pzT3, pzT3S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((a : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h4 | h4 | h4
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt3] <;>
    norm_num)


/-- `pzT4` at `[[a, b], [c, d]]` equals `pzT4S` of the sign vector `sgOf a b c d`. -/
theorem pzT4_eq (a b c d : ℤ) : pzT4 !![a, b; c, d] = pzT4S (sgOf a b c d) := by
  simp only [pzT4, pzT4S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((d : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((b : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h4 | h4 | h4
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt3] <;>
    norm_num)


/-- `pzE` at `[[a, b], [c, d]]` equals `pzES` of the sign vector `sgOf a b c d`. -/
theorem pzE_eq (a b c d : ℤ) : pzE !![a, b; c, d] = pzES (sgOf a b c d) := by
  simp only [pzE, pzES, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((b : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right] <;>
    norm_num)


/-- `pzH` at `[[a, b], [c, d]]` equals `pzHS` of the sign vector `sgOf a b c d`. -/
theorem pzH_eq (a b c d : ℤ) : pzH !![a, b; c, d] = pzHS (sgOf a b c d) := by
  simp only [pzH, pzHS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((c : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((a : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2] <;>
    norm_num)


/-- `pzX` at `[[a, b], [c, d]]` equals `pzXS` of the sign vector `sgOf a b c d`. -/
theorem pzX_eq (a b c d : ℤ) : pzX !![a, b; c, d] = pzXS (sgOf a b c d) := by
  simp only [pzX, pzXS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((b : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((d : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2] <;>
    norm_num)


/-- `pzY` at `[[a, b], [c, d]]` equals `pzYS` of the sign vector `sgOf a b c d`. -/
theorem pzY_eq (a b c d : ℤ) : pzY !![a, b; c, d] = pzYS (sgOf a b c d) := by
  simp only [pzY, pzYS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((c : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((a - c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2] <;>
    norm_num)


/-- `pzZ` at `[[a, b], [c, d]]` equals `pzZS` of the sign vector `sgOf a b c d`. -/
theorem pzZ_eq (a b c d : ℤ) : pzZ !![a, b; c, d] = pzZS (sgOf a b c d) := by
  simp only [pzZ, pzZS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((a : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2] <;>
    norm_num)

end RamanujanPetersson
