module

public import RamanujanPetersson.Modular.Basic

/-!
# Points of a Weierstrass curve under a variable change

The affine points `(x', y')` of `C • W` correspond to the affine points
`(u² x' + r, u³ y' + u² s x' + t)` of `W`; this gives a bijection of the point types.

## Main definitions

* `varChangePointEquiv`: the bijection between the points of `C • W` and those of `W`.

## Main results

* `natCard_point_varChange`: `C • W` and `W` have the same number of points.
-/

@[expose] public section

namespace RamanujanPetersson

open WeierstrassCurve

variable {F : Type*} [Field F]

/-- `(x, y)` satisfies the equation of `C • W` iff `(u²x + r, u³y + u²sx + t)` satisfies the
equation of `W`. -/
theorem varChange_equation_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.equation_iff', Affine.equation_iff']
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  have key : ∀ A B : F, A = (C.u : F)⁻¹ ^ 6 * B → (A = 0 ↔ B = 0) := by
    intro A B h
    rw [h]
    simp [hu]
  refine key _ _ ?_
  field_simp
  ring

/-- `(x, y)` is a nonsingular point of `C • W` iff `(u²x + r, u³y + u²sx + t)` is a nonsingular
point of `W`. -/
theorem varChange_nonsingular_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', varChange_equation_iff]
  refine and_congr_right fun _ => ?_
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    Units.val_inv_eq_inv_val]
  have hY : 2 * y + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) =
      (C.u : F)⁻¹ ^ 3 * (2 * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) + W.a₁ *
        (C.u ^ 2 * x + C.r) + W.a₃) := by
    field_simp
    ring
  have hX : (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * y -
      (3 * x ^ 2 + 2 * ((C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x +
        (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t)) =
      (C.u : F)⁻¹ ^ 4 * ((W.a₁ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
        (3 * (C.u ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * (C.u ^ 2 * x + C.r) + W.a₄)) +
        C.s * (2 * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) + W.a₁ * (C.u ^ 2 * x + C.r) +
          W.a₃)) := by
    field_simp
    ring
  rw [hX, hY]
  generalize W.a₁ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
        (3 * (C.u ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * (C.u ^ 2 * x + C.r) + W.a₄) = a
  generalize 2 * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) + W.a₁ * (C.u ^ 2 * x + C.r) + W.a₃ = b
  have hv : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero hu
  by_cases hb : b = 0
  · simp [hb]
  · simp [hb]

/-- The bijection between the points of `C • W` and those of `W` sending `0` to `0` and the affine
point `(x, y)` to `(u²x + r, u³y + u²sx + t)`. -/
noncomputable def varChangePointEquiv (W : WeierstrassCurve F) (C : VariableChange F) :
    (C • W).toAffine.Point ≃ W.toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
        ((varChange_nonsingular_iff W C x y).1 h)
  invFun
    | .zero => .zero
    | .some x y h => .some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
        ((C.u : F)⁻¹ ^ 3 * (y - C.t - C.s * (x - C.r)))
        ((varChange_nonsingular_iff W C _ _).2 (by
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          convert h using 2 <;> field_simp <;> ring))
  left_inv P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> field_simp <;> ring
  right_inv P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> field_simp <;> ring

/-- `C • W` and `W` have the same number of points. -/
theorem natCard_point_varChange [Finite F] (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr (varChangePointEquiv W C)

end RamanujanPetersson
