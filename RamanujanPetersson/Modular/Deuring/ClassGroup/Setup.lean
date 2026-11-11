module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.RedForms
public import Mathlib.RingTheory.ClassGroup.Basic

/-!
# Class groups of imaginary quadratic orders: setup

`QOrd O` bundles a domain `O = ℤ ⊕ ℤω` with `ω² = sω - m`, `s² - 4m < 0`. We record the coordinates
`x z, y z` (`z = x + yω`), the conjugation `cj` (`ω ↦ s - ω`) and the norm form.

## Main definitions

* `QOrd`: an imaginary quadratic order `ℤ[ω]`, `ω² = sω - m`, `s² - 4m < 0`.
* `QOrd.x`, `QOrd.y`: the coordinates of `z = x + yω`.
* `QOrd.cj`: the conjugation `x + yω ↦ (x + sy) - yω`.
* `QOrd.nf`: the norm form `x² + sxy + my²`.

## Main results

* `QOrd.mul_cj`: `z · cj z = nf (x z) (y z)`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- An imaginary quadratic order `ℤ[ω]`: every element is uniquely `u + vω` with `u, v ∈ ℤ`,
`ω² = sω - m`, and `s² - 4m < 0`. -/
structure QOrd (O : Type*) [CommRing O] where
  ω : O
  s : ℤ
  m : ℤ
  basis : ∀ z : O, ∃! uv : ℤ × ℤ, z = (uv.1 : O) + (uv.2 : O) * ω
  rel : ω ^ 2 = (s : O) * ω - (m : O)
  neg : s ^ 2 - 4 * m < 0

namespace QOrd

variable {O : Type*} [CommRing O] (Q : QOrd O)

/-- The `1`-coordinate `x` of `z = x + yω`. -/
noncomputable def x (z : O) : ℤ := (Q.basis z).choose.1

/-- The `ω`-coordinate `y` of `z = x + yω`. -/
noncomputable def y (z : O) : ℤ := (Q.basis z).choose.2

/-- `z = x z + y z · ω`. -/
theorem eq_xy (z : O) : z = (Q.x z : O) + (Q.y z : O) * Q.ω := (Q.basis z).choose_spec.1

/-- If `z = a + bω` with `a, b ∈ ℤ`, then `x z = a` and `y z = b`. -/
theorem coord_unique {z : O} {a b : ℤ} (h : z = (a : O) + (b : O) * Q.ω) :
    Q.x z = a ∧ Q.y z = b := by
  have h1 := (Q.basis z).choose_spec.2 (a, b) h
  have h2 : (Q.basis z).choose = (a, b) := h1.symm
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- `x (a + bω) = a`. -/
theorem x_add (a b : ℤ) : Q.x ((a : O) + (b : O) * Q.ω) = a := (Q.coord_unique rfl).1

/-- `y (a + bω) = b`. -/
theorem y_add (a b : ℤ) : Q.y ((a : O) + (b : O) * Q.ω) = b := (Q.coord_unique rfl).2

/-- `1` and `ω` are linearly independent: `a + bω = 0` forces `a = b = 0`. -/
theorem lin_indep {a b : ℤ} (h : (a : O) + (b : O) * Q.ω = 0) : a = 0 ∧ b = 0 := by
  have h2 := Q.coord_unique (z := (a : O) + (b : O) * Q.ω) (a := a) (b := b) rfl
  rw [h] at h2
  have h3 := Q.coord_unique (z := (0 : O)) (a := 0) (b := 0) (by simp)
  exact ⟨h2.1.symm.trans h3.1, h2.2.symm.trans h3.2⟩

/-- A nonzero integer is nonzero in `O`. -/
theorem cast_ne (Q : QOrd O) {n : ℤ} (hn : n ≠ 0) : (n : O) ≠ 0 := fun h =>
  hn (Q.lin_indep (a := n) (b := 0) (by simpa using h)).1

/-- Elements with the same coordinates are equal. -/
theorem ext_coord {z w : O} (h1 : Q.x z = Q.x w) (h2 : Q.y z = Q.y w) : z = w := by
  rw [Q.eq_xy z, Q.eq_xy w, h1, h2]

/-- Conjugation `ω ↦ s - ω`: `x + yω ↦ (x + sy) - yω`. -/
noncomputable def cj (z : O) : O := ((Q.x z + Q.y z * Q.s : ℤ) : O) - (Q.y z : O) * Q.ω

/-- The norm form `x² + sxy + my²`. -/
def nf (a b : ℤ) : ℤ := a ^ 2 + Q.s * a * b + Q.m * b ^ 2

/-- `z · cj z = nf (x z) (y z)`: the product of `z` with its conjugate is its norm. -/
theorem mul_cj (z : O) : z * Q.cj z = ((Q.nf (Q.x z) (Q.y z) : ℤ) : O) := by
  have hz := Q.eq_xy z
  unfold cj nf
  generalize Q.x z = a at hz ⊢
  generalize Q.y z = b at hz ⊢
  subst hz
  push_cast
  linear_combination (-(b : O) ^ 2) * Q.rel

end QOrd

end RamanujanPetersson
