module

public import RamanujanPetersson.EllipticSums

/-!
# Variable changes preserve the trace of Frobenius

A change of variables `C` gives a bijection `(C • W)(F) ≃ W(F)` of the points of an elliptic
Weierstrass curve, so over a finite field `traceFrob (C • W) = traceFrob W`.

## Main definitions

* `pointEquivVariableChange`: the bijection `(C • W)(F) ≃ W(F)`.

## Main results

* `traceFrob_variableChange`: `traceFrob (C • W) = traceFrob W`.
-/

@[expose] public section

namespace RamanujanPetersson

open WeierstrassCurve WeierstrassCurve.Affine

section

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

/-- `(x, y)` satisfies the equation of `C • W` if and only if `(u²x + r, u³y + u²sx + t)` satisfies
that of `W`, where `C = (u, r, s, t)`. -/
lemma equation_variableChange_iff (x y : F) :
    (C • W).toAffine.Equation x y ↔ W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]
  simp only [Units.val_inv_eq_inv_val]
  have key : ∀ A B : F, B = (C.u : F) ^ 6 * A → (A = 0 ↔ B = 0) := by
    intro A B h
    rw [h]; simp [hu]
  apply key
  field_simp
  ring

variable [W.IsElliptic]

/-- The bijection `(C • W)(F) ≃ W(F)` induced by a change of variables. -/
noncomputable def pointEquivVariableChange : (C • W).toAffine.Point ≃ W.toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        (equation_iff_nonsingular.mp
          ((equation_variableChange_iff W C x y).mp (equation_iff_nonsingular.mpr h)))
  invFun
    | .zero => .zero
    | .some X Y h => .some ((C.u : F)⁻¹ ^ 2 * (X - C.r))
        ((C.u : F)⁻¹ ^ 3 * (Y - C.t - C.s * (X - C.r)))
        (equation_iff_nonsingular.mp
          ((equation_variableChange_iff W C _ _).mpr (by
            have hu : (C.u : F) ≠ 0 := C.u.ne_zero
            have e1 : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (X - C.r)) + C.r = X := by
              field_simp; ring
            have e2 : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (Y - C.t - C.s * (X - C.r))) +
                (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (X - C.r)) + C.t = Y := by
              field_simp; ring
            rw [e1, e2]
            exact equation_iff_nonsingular.mpr h)))
  left_inv P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [Point.some.injEq]
      constructor <;> field_simp <;> ring
  right_inv P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => rfl
    | some X Y h =>
      simp only [Point.some.injEq]
      constructor <;> field_simp <;> ring

end

/-- For an elliptic curve `W` over a finite field and a change of variables `C`,
`traceFrob (C • W) = traceFrob W`. -/
theorem traceFrob_variableChange {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] (C : WeierstrassCurve.VariableChange F) :
    traceFrob (C • W) = traceFrob W := by
  unfold traceFrob
  rw [Nat.card_congr (pointEquivVariableChange W C)]

end RamanujanPetersson
