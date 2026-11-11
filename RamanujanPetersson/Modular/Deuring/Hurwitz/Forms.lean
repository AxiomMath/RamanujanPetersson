module

public import RamanujanPetersson.Modular.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Binary quadratic forms and the `M₂(ℤ)`-action

A form `[a, b, c]` is `a x² + b x y + c y²`, stored as a triple. `Q.comp g = Q ∘ g` is the
substitution `(x, y)ᵀ ↦ g (x, y)ᵀ`; it satisfies `(Q ∘ g) ∘ h = Q ∘ (g h)`, and
`disc (Q ∘ g) = det g ^ 2 * disc Q` where `disc [a,b,c] = 4ac - b²` (positive for positive definite
forms).

## Main definitions

* `QForm`: a binary quadratic form `[a, b, c]`, stored as a triple of integers.
* `QForm.comp`: the substitution `Q ∘ g`.
* `QForm.disc`: `4ac - b²`.

## Main results

* `QForm.comp_comp`: `(Q ∘ g) ∘ h = Q ∘ (g h)`.
* `QForm.disc_comp`: `disc (Q ∘ g) = det g ^ 2 * disc Q`.
-/

@[expose] public section

namespace RamanujanPetersson

open Matrix

/-- A binary quadratic form `[a, b, c]`. -/
abbrev QForm := ℤ × ℤ × ℤ

/-- The `2 × 2` integer matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

/-- The modular group `SL₂(ℤ)`. -/
abbrev Gam := Matrix.SpecialLinearGroup (Fin 2) ℤ

namespace QForm

/-- `Q(x, y) = a x² + b x y + c y²`. -/
def eval (Q : QForm) (x y : ℤ) : ℤ := Q.1 * x ^ 2 + Q.2.1 * x * y + Q.2.2 * y ^ 2

/-- The discriminant `4ac - b²` of `Q = [a, b, c]`. -/
def disc (Q : QForm) : ℤ := 4 * Q.1 * Q.2.2 - Q.2.1 ^ 2

/-- `Q ∘ g`: substitute `(x, y)ᵀ ↦ g (x, y)ᵀ`. -/
def comp (Q : QForm) (g : M2) : QForm :=
  (Q.eval (g 0 0) (g 1 0),
   2 * Q.1 * g 0 0 * g 0 1 + Q.2.1 * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * Q.2.2 * g 1 0 * g 1 1,
   Q.eval (g 0 1) (g 1 1))

/-- Scalar multiple `m • Q = [m a, m b, m c]`. -/
def smul (m : ℤ) (Q : QForm) : QForm := (m * Q.1, m * Q.2.1, m * Q.2.2)

/-- `m ∣ Q` (all coefficients). -/
def Dvd (m : ℤ) (Q : QForm) : Prop := m ∣ Q.1 ∧ m ∣ Q.2.1 ∧ m ∣ Q.2.2

/-- Whether `m` divides all coefficients of `Q` is decidable. -/
instance (m : ℤ) (Q : QForm) : Decidable (Dvd m Q) := by unfold Dvd; infer_instance

/-- Division of all coefficients by `m` (integer division). -/
def div (Q : QForm) (m : ℤ) : QForm := (Q.1 / m, Q.2.1 / m, Q.2.2 / m)

/-- `(Q ∘ g) ∘ h = Q ∘ (g h)`. -/
theorem comp_comp (Q : QForm) (g h : M2) : (Q.comp g).comp h = Q.comp (g * h) := by
  simp only [comp, eval, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- `Q ∘ 1 = Q`. -/
theorem comp_one (Q : QForm) : Q.comp 1 = Q := by
  simp [comp, eval]

/-- `disc (Q ∘ g) = det g ^ 2 * disc Q`. -/
theorem disc_comp (Q : QForm) (g : M2) : (Q.comp g).disc = g.det ^ 2 * Q.disc := by
  simp only [disc, comp, eval, Matrix.det_fin_two]
  ring

/-- `(m • Q) ∘ g = m • (Q ∘ g)`. -/
theorem comp_smul (Q : QForm) (m : ℤ) (g : M2) : (Q.smul m).comp g = (Q.comp g).smul m := by
  simp only [comp, smul, eval, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- `Q ∘ (m · 1) = m² • Q`. -/
theorem comp_scalar (Q : QForm) (m : ℤ) : Q.comp (m • (1 : M2)) = Q.smul (m ^ 2) := by
  simp only [comp, eval, Fin.isValue, Matrix.smul_apply, one_apply_eq, Int.zsmul_eq_mul, mul_one,
    ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne, mul_zero, add_zero, OfNat.ofNat_ne_zero,
    zero_pow, zero_ne_one, zero_add, zero_mul, smul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end QForm

end RamanujanPetersson
