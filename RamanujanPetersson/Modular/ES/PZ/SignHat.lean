module

public import RamanujanPetersson.Modular.ES.PZ.SignRefl

/-!
# Symmetrised Popa–Zagier coefficient functions on sign vectors

The symmetrisation `pzHat f M = f M + f (-M)` of each Popa–Zagier coefficient function `f`, at
`M = [[a, b], [c, d]]`, written as a function of the sign vector `sgOf a b c d`.

## Main definitions

* `pzFunH`: `pzFunS s + pzFunS s.neg`; likewise `pzEH`, `pzHH`, `pzXH`, `pzYH`, `pzZH`.

## Main results

* `sgOf_neg`: the sign vector of `(-a, -b, -c, -d)` is `(sgOf a b c d).neg`.
* `pzFun_eq`: `pzFun !![a, b; c, d] = pzFunS (sgOf a b c d)`.
* `pzHat_pzFun_mk`: `pzHat pzFun !![a, b; c, d] = pzFunH (sgOf a b c d)`; likewise `pzHat_pzE_mk`,
  `pzHat_pzH_mk`, `pzHat_pzX_mk`, `pzHat_pzY_mk`, `pzHat_pzZ_mk`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- The sign vector of `(-a, -b, -c, -d)` is the negation of the sign vector of `(a, b, c, d)`. -/
theorem sgOf_neg (a b c d : ℤ) : sgOf (-a) (-b) (-c) (-d) = (sgOf a b c d).neg := by
  unfold sgOf Sg.neg
  congr 1 <;> rw [← Int.sign_neg] <;> congr 1 <;> ring

/-- `pzFunS s + pzFunS s.neg`, the sign-vector form of `pzHat pzFun` (`pzHat_pzFun_mk`). -/
def pzFunH (s : Sg) : ℚ := pzFunS s + pzFunS s.neg

/-- `pzES s + pzES s.neg`, the sign-vector form of `pzHat pzE` (`pzHat_pzE_mk`). -/
def pzEH (s : Sg) : ℚ := pzES s + pzES s.neg

/-- `pzHS s + pzHS s.neg`, the sign-vector form of `pzHat pzH` (`pzHat_pzH_mk`). -/
def pzHH (s : Sg) : ℚ := pzHS s + pzHS s.neg

/-- `pzXS s + pzXS s.neg`, the sign-vector form of `pzHat pzX` (`pzHat_pzX_mk`). -/
def pzXH (s : Sg) : ℚ := pzXS s + pzXS s.neg

/-- `pzYS s + pzYS s.neg`, the sign-vector form of `pzHat pzY` (`pzHat_pzY_mk`). -/
def pzYH (s : Sg) : ℚ := pzYS s + pzYS s.neg

/-- `pzZS s + pzZS s.neg`, the sign-vector form of `pzHat pzZ` (`pzHat_pzZ_mk`). -/
def pzZH (s : Sg) : ℚ := pzZS s + pzZS s.neg

/-- `-[[a, b], [c, d]] = [[-a, -b], [-c, -d]]`. -/
theorem neg_mk (a b c d : ℤ) : -(!![a, b; c, d] : Mat2) = !![-a, -b; -c, -d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `pzFun` of `[[a, b], [c, d]]` is `pzFunS` of the sign vector `sgOf a b c d`. -/
theorem pzFun_eq (a b c d : ℤ) : pzFun !![a, b; c, d] = pzFunS (sgOf a b c d) := by
  simp only [pzFun, pzFunS, pzT1_eq, pzT2_eq, pzT3_eq, pzT4_eq]

/-- `pzHat pzFun` of `[[a, b], [c, d]]` is `pzFunH` of the sign vector `sgOf a b c d`. -/
theorem pzHat_pzFun_mk (a b c d : ℤ) : pzHat pzFun !![a, b; c, d] = pzFunH (sgOf a b c d) := by
  simp only [pzHat, pzFunH, neg_mk, pzFun_eq, sgOf_neg]

/-- `pzHat pzE` of `[[a, b], [c, d]]` is `pzEH` of the sign vector `sgOf a b c d`. -/
theorem pzHat_pzE_mk (a b c d : ℤ) : pzHat pzE !![a, b; c, d] = pzEH (sgOf a b c d) := by
  simp only [pzHat, pzEH, neg_mk, pzE_eq, sgOf_neg]

/-- `pzHat pzH` of `[[a, b], [c, d]]` is `pzHH` of the sign vector `sgOf a b c d`. -/
theorem pzHat_pzH_mk (a b c d : ℤ) : pzHat pzH !![a, b; c, d] = pzHH (sgOf a b c d) := by
  simp only [pzHat, pzHH, neg_mk, pzH_eq, sgOf_neg]

/-- `pzHat pzX` of `[[a, b], [c, d]]` is `pzXH` of the sign vector `sgOf a b c d`. -/
theorem pzHat_pzX_mk (a b c d : ℤ) : pzHat pzX !![a, b; c, d] = pzXH (sgOf a b c d) := by
  simp only [pzHat, pzXH, neg_mk, pzX_eq, sgOf_neg]

/-- `pzHat pzY` of `[[a, b], [c, d]]` is `pzYH` of the sign vector `sgOf a b c d`. -/
theorem pzHat_pzY_mk (a b c d : ℤ) : pzHat pzY !![a, b; c, d] = pzYH (sgOf a b c d) := by
  simp only [pzHat, pzYH, neg_mk, pzY_eq, sgOf_neg]

/-- `pzHat pzZ` of `[[a, b], [c, d]]` is `pzZH` of the sign vector `sgOf a b c d`. -/
theorem pzHat_pzZ_mk (a b c d : ℤ) : pzHat pzZ !![a, b; c, d] = pzZH (sgOf a b c d) := by
  simp only [pzHat, pzZH, neg_mk, pzZ_eq, sgOf_neg]

/-- Every `N : Mat2` equals `!![N 0 0, N 0 1; N 1 0, N 1 1]`. -/
theorem mat_mk (N : Mat2) : N = !![N 0 0, N 0 1; N 1 0, N 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end RamanujanPetersson
