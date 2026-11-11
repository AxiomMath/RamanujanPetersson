module

public import RamanujanPetersson.Modular.ES.Basic

/-!
# The Popa–Zagier coefficient functions

Popa–Zagier (arXiv:1711.00327, §4) define `T̃ = -E + H + X - SXS + Y - U²YU + Z - U²ZU` (eq. (12))
and simplify it to `T̃ = T₁ - T₂ - T₃ - T₄` (eq. (13), Lemma 5(b)). Here all of these are
*functions* `Mat2 → ℚ` of the entries `(a, b, c, d)` of `M = [[a, b], [c, d]]`, defined on matrices
with representative normalised by `c > 0` or `c = 0 < a` (the regions force this). The coefficient
of a region `⟨inequalities⟩` is `1` in the interior, `1/2` if exactly one inequality of the first
line is an equality, and `1/4`, `1/3`, `1/6` if two are (independent, overlapping, nested), exactly
as in the paper. The identities `pzFun_twelve`, `pzFun_B1` and `pzFun_B2` between these functions
hold pointwise on `ℤ⁴`, with no hypothesis on the determinant.

## Main definitions

* `wt2`, `wt3`: the weight of a region at a point, according to which of the inequalities of its
  first line are equalities there.
* `pzE`, `pzH`, `pzX`, `pzY`, `pzZ`, `pzT1`, `pzT2`, `pzT3`, `pzT4`: the coefficient functions of
  the regions `E`, `H`, `X`, `Y`, `Z`, `T₁`, `T₂`, `T₃`, `T₄`.
* `pzFun`: `T̃ = T₁ - T₂ - T₃ - T₄` as a coefficient function.
* `pzHat`: the symmetrisation `f M + f (-M)` of a coefficient function.
-/

@[expose] public section

namespace RamanujanPetersson

/-- The weight of a region whose first line is a chain of two inequalities `A ≤ B ≤ C`, with
`e₁ : A = B` and `e₂ : B = C`: `w` if both are equalities, `1/2` if exactly one is, `1` otherwise.
-/
def wt2 (e₁ e₂ : Prop) [Decidable e₁] [Decidable e₂] (w : ℚ) : ℚ :=
  if e₁ ∧ e₂ then w else if e₁ ∨ e₂ then 1 / 2 else 1

/-- The weight of a region with three first-line equality conditions `e₁`, `e₂`, `e₃`, of which
`(e₁, e₃)` are independent and `(e₁, e₂)`, `(e₂, e₃)` nested: `1/4` if `e₁` and `e₃` hold, else
`1/6` if `e₁, e₂` or `e₂, e₃` hold, else `1/2` if one of them holds, else `1`. -/
def wt3 (e₁ e₂ e₃ : Prop) [Decidable e₁] [Decidable e₂] [Decidable e₃] : ℚ :=
  if e₁ ∧ e₃ then 1 / 4 else if (e₁ ∧ e₂) ∨ (e₂ ∧ e₃) then 1 / 6
  else if e₁ ∨ e₂ ∨ e₃ then 1 / 2 else 1

/-- `E`: elliptic matrices with fixed point in `F`: `⟨0 ≤ a-d ≤ -b; a-d ≤ c | b < 0 < c⟩`. -/
def pzE (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if b < 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ -b ∧ a - d ≤ c then
    (if a - d = -b ∧ a - d = c then 1 / 3
      else if 0 = a - d ∨ a - d = -b ∨ a - d = c then 1 / 2 else 1)
  else 0

/-- `H`: `⟨a-d ≤ -b ≤ c | c = 0 < a⟩` (split hyperbolic upper triangular, and scalar). -/
def pzH (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if c = 0 ∧ 0 < a ∧ a - d ≤ -b ∧ -b ≤ c then wt2 (a - d = -b) (-b = c) (1 / 6) else 0

/-- `X = ⟨0 ≤ a-d; -b ≤ c | b < 0 < d⟩`. -/
def pzX (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if b < 0 ∧ 0 < d ∧ 0 ≤ a - d ∧ -b ≤ c then wt2 (0 = a - d) (-b = c) (1 / 4) else 0

/-- `Y = ⟨a-d ≤ -b ≤ c | 0 < c < a⟩`. -/
def pzY (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if 0 < c ∧ c < a ∧ a - d ≤ -b ∧ -b ≤ c then wt2 (a - d = -b) (-b = c) (1 / 6) else 0

/-- `Z = ⟨a-d ≤ c ≤ -b | 0 < a; 0 < c⟩`. -/
def pzZ (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if 0 < a ∧ 0 < c ∧ a - d ≤ c ∧ c ≤ -b then wt2 (a - d = c) (c = -b) (1 / 6) else 0

/-- `T₁ = ⟨a-d ≤ -b ≤ c | 0 ≤ c < a⟩`. -/
def pzT1 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if 0 ≤ c ∧ c < a ∧ a - d ≤ -b ∧ -b ≤ c then wt2 (a - d = -b) (-b = c) (1 / 6) else 0

/-- `T₂ = ⟨-b ≤ a-d ≤ c | b < d ≤ 0⟩`. -/
def pzT2 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if b < d ∧ d ≤ 0 ∧ -b ≤ a - d ∧ a - d ≤ c then wt2 (-b = a - d) (a - d = c) (1 / 6) else 0

/-- `T₃ = ⟨0 ≤ a-d ≤ c ≤ -b | a ≤ 0 < c⟩`. -/
def pzT3 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if a ≤ 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ c ∧ c ≤ -b then wt3 (0 = a - d) (a - d = c) (c = -b)
  else 0

/-- `T₄ = ⟨0 ≤ a-d ≤ -b ≤ c | d ≤ 0 < -b⟩`. -/
def pzT4 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if d ≤ 0 ∧ 0 < -b ∧ 0 ≤ a - d ∧ a - d ≤ -b ∧ -b ≤ c then wt3 (0 = a - d) (a - d = -b) (-b = c)
  else 0

/-- Popa–Zagier's `T̃ = T₁ - T₂ - T₃ - T₄` (eq. (13)) as a coefficient function. -/
def pzFun (M : Mat2) : ℚ := pzT1 M - pzT2 M - pzT3 M - pzT4 M

/-- The symmetrisation `f(M) + f(-M)` (the coefficient of `±M` in the image in `ℚ[M₂(ℤ)/±1]`). -/
def pzHat (f : Mat2 → ℚ) (M : Mat2) : ℚ := f M + f (-M)

/-- `S⁻¹ = adj S = [[0, 1], [-1, 0]]` (`det S = 1`). -/
abbrev matSinv : Mat2 := Matrix.adjugate matS
/-- `U⁻¹ = adj U = [[0, 1], [-1, 1]]` (`det U = 1`). -/
abbrev matUinv : Mat2 := Matrix.adjugate matU

end RamanujanPetersson
