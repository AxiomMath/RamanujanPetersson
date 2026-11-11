module

public import RamanujanPetersson.Modular.ES.PZ.Region

/-!
# Sign vectors for the Popa–Zagier coefficient functions

The coefficient functions `pzT1`, `pzT2`, `pzT3`, `pzT4`, `pzE`, `pzH`, `pzX`, `pzY`, `pzZ` of a
matrix `[[a, b], [c, d]]` depend on `(a, b, c, d)` only through the signs of the ten linear forms
`a, b, c, d, a - c, a - d, a - d + b, b + c, d - b, a - d - c`. This file defines the vector of
these signs and the corresponding functions of a sign vector.

## Main definitions

* `Sg`: a vector of ten integers, one for each of the ten linear forms.
* `sgOf`: the sign vector of `(a, b, c, d)`.
* `pzT1S`, `pzT2S`, `pzT3S`, `pzT4S`, `pzES`, `pzHS`, `pzXS`, `pzYS`, `pzZS`: the coefficient
  functions written in terms of the sign vector.
* `pzFunS`: `pzT1S - pzT2S - pzT3S - pzT4S`, the sign-vector form of `pzFun`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- Ten integers indexed by the linear forms `a`, `b`, `c`, `d`, `a - c`, `a - d`, `a - d + b`,
`b + c`, `d - b`, `a - d - c` in the entries of `[[a, b], [c, d]]`; `sgOf` fills them with the
signs of these forms. -/
structure Sg where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  ac : ℤ
  amd : ℤ
  amdb : ℤ
  bc : ℤ
  db : ℤ
  amdc : ℤ

/-- The componentwise negation of a sign vector: `(sgOf a b c d).neg = sgOf (-a) (-b) (-c) (-d)`
(`sgOf_neg`). -/
def Sg.neg (s : Sg) : Sg :=
  ⟨-s.a, -s.b, -s.c, -s.d, -s.ac, -s.amd, -s.amdb, -s.bc, -s.db, -s.amdc⟩

/-- The sign vector of `(a, b, c, d)`: the signs `Int.sign` of `a`, `b`, `c`, `d`, `a - c`,
`a - d`, `a - d + b`, `b + c`, `d - b`, `a - d - c`. -/
def sgOf (a b c d : ℤ) : Sg :=
  ⟨Int.sign a, Int.sign b, Int.sign c, Int.sign d, Int.sign (a - c), Int.sign (a - d),
    Int.sign (a - d + b), Int.sign (b + c), Int.sign (d - b), Int.sign (a - d - c)⟩

/-- `pzT1` written in terms of the sign vector: `pzT1 !![a, b; c, d] = pzT1S (sgOf a b c d)`
(`pzT1_eq`). -/
def pzT1S (s : Sg) : ℚ :=
  if 0 ≤ s.c ∧ 0 < s.ac ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then wt2 (s.amdb = 0) (s.bc = 0) (1 / 6) else 0

/-- `pzT2` written in terms of the sign vector: `pzT2 !![a, b; c, d] = pzT2S (sgOf a b c d)`
(`pzT2_eq`). -/
def pzT2S (s : Sg) : ℚ :=
  if 0 < s.db ∧ s.d ≤ 0 ∧ 0 ≤ s.amdb ∧ s.amdc ≤ 0 then wt2 (s.amdb = 0) (s.amdc = 0) (1 / 6)
  else 0

/-- `pzT3` written in terms of the sign vector: `pzT3 !![a, b; c, d] = pzT3S (sgOf a b c d)`
(`pzT3_eq`). -/
def pzT3S (s : Sg) : ℚ :=
  if s.a ≤ 0 ∧ 0 < s.c ∧ 0 ≤ s.amd ∧ s.amdc ≤ 0 ∧ s.bc ≤ 0 then
    wt3 (s.amd = 0) (s.amdc = 0) (s.bc = 0) else 0

/-- `pzT4` written in terms of the sign vector: `pzT4 !![a, b; c, d] = pzT4S (sgOf a b c d)`
(`pzT4_eq`). -/
def pzT4S (s : Sg) : ℚ :=
  if s.d ≤ 0 ∧ s.b < 0 ∧ 0 ≤ s.amd ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then
    wt3 (s.amd = 0) (s.amdb = 0) (s.bc = 0) else 0

/-- `pzE` written in terms of the sign vector: `pzE !![a, b; c, d] = pzES (sgOf a b c d)`
(`pzE_eq`). -/
def pzES (s : Sg) : ℚ :=
  if s.b < 0 ∧ 0 < s.c ∧ 0 ≤ s.amd ∧ s.amdb ≤ 0 ∧ s.amdc ≤ 0 then
    (if s.amdb = 0 ∧ s.amdc = 0 then 1 / 3
      else if s.amd = 0 ∨ s.amdb = 0 ∨ s.amdc = 0 then 1 / 2 else 1)
  else 0

/-- `pzH` written in terms of the sign vector: `pzH !![a, b; c, d] = pzHS (sgOf a b c d)`
(`pzH_eq`). -/
def pzHS (s : Sg) : ℚ :=
  if s.c = 0 ∧ 0 < s.a ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then wt2 (s.amdb = 0) (s.bc = 0) (1 / 6) else 0

/-- `pzX` written in terms of the sign vector: `pzX !![a, b; c, d] = pzXS (sgOf a b c d)`
(`pzX_eq`). -/
def pzXS (s : Sg) : ℚ :=
  if s.b < 0 ∧ 0 < s.d ∧ 0 ≤ s.amd ∧ 0 ≤ s.bc then wt2 (s.amd = 0) (s.bc = 0) (1 / 4) else 0

/-- `pzY` written in terms of the sign vector: `pzY !![a, b; c, d] = pzYS (sgOf a b c d)`
(`pzY_eq`). -/
def pzYS (s : Sg) : ℚ :=
  if 0 < s.c ∧ 0 < s.ac ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then wt2 (s.amdb = 0) (s.bc = 0) (1 / 6) else 0

/-- `pzZ` written in terms of the sign vector: `pzZ !![a, b; c, d] = pzZS (sgOf a b c d)`
(`pzZ_eq`). -/
def pzZS (s : Sg) : ℚ :=
  if 0 < s.a ∧ 0 < s.c ∧ s.amdc ≤ 0 ∧ s.bc ≤ 0 then wt2 (s.amdc = 0) (s.bc = 0) (1 / 6) else 0

/-- `pzT1S - pzT2S - pzT3S - pzT4S`, the sign-vector form of `pzFun` (`pzFun_eq`). -/
def pzFunS (s : Sg) : ℚ := pzT1S s - pzT2S s - pzT3S s - pzT4S s

/-- `Int.sign x = 1` for `0 < x`. -/
theorem sgn_pos {x : ℤ} (h : 0 < x) : Int.sign x = 1 := Int.sign_eq_one_of_pos h

/-- `Int.sign x = -1` for `x < 0`. -/
theorem sgn_neg {x : ℤ} (h : x < 0) : Int.sign x = -1 := Int.sign_eq_neg_one_of_neg h

/-- `Int.sign x = 0` for `x = 0`. -/
theorem sgn_zero {x : ℤ} (h : x = 0) : Int.sign x = 0 := by simp [h]

end RamanujanPetersson
