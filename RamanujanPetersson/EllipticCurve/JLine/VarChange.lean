module

public import RamanujanPetersson.EllipticSums

/-!
# Variable changes preserve the number of points

For an elliptic Weierstrass curve `W` over a finite field and a variable change `C`, `C • W` has as
many affine points as `W`, hence the same `traceFrob`.

## Main definitions

* `vcEquiv`: the bijection of `F × F` attached to a variable change.
* `pointEquivOption`: the points of a curve with `Δ ≠ 0` as the point at infinity and the solutions
  of its equation.
* `pointEquivNS`: the points of a curve as the point at infinity and the nonsingular affine points.

## Main results

* `natCard_point`: a curve with `Δ ≠ 0` has one more point than its equation has solutions.
* `natCard_point_variableChange`: `C • W` and `W` have the same number of points.
-/

@[expose] public section

namespace RamanujanPetersson

open WeierstrassCurve

variable {F : Type*} [Field F]

/-- The bijection `(x', y') ↦ (u²x' + r, u³y' + u²sx' + t)` of `F × F` attached to a variable
change `C = (u, r, s, t)`. -/
def vcEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun p := ((C.u : F) ^ 2 * p.1 + C.r, (C.u : F) ^ 3 * p.2 + (C.u : F) ^ 2 * C.s * p.1 + C.t)
  invFun p := ((C.u : F)⁻¹ ^ 2 * (p.1 - C.r),
    (C.u : F)⁻¹ ^ 3 * (p.2 - C.t - (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (p.1 - C.r))))
  left_inv p := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring
  right_inv p := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring

/-- `(x, y)` satisfies the equation of `C • W` if and only if `vcEquiv C (x, y)` satisfies that of
`W`. -/
lemma equation_variableChange (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (vcEquiv C (x, y)).1 (vcEquiv C (x, y)).2 := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.equation_iff, Affine.equation_iff]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val, vcEquiv, Equiv.coe_fn_mk]
  have key : ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
      W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
      W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
      (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
        W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
        (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
          (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
            3 * C.r ^ 2 - 2 * C.s * C.t) * x +
          (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁))) := by
    field_simp
    ring
  constructor
  · intro h
    linear_combination key + (C.u : F) ^ 6 * h
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 6 hu)
    linear_combination (-1 : F) * key + h

/-- Points of a Weierstrass curve with `Δ ≠ 0` are the point at infinity and the solutions of the
equation. -/
def pointEquivOption (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    W.toAffine.Point ≃ Option {p : F × F // W.toAffine.Equation p.1 p.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp p.2)
  left_inv P := by cases P <;> rfl
  right_inv o := by rcases o with _ | p <;> rfl

/-- Over a finite field, a Weierstrass curve with `Δ ≠ 0` has one more point (the point at
infinity) than its affine equation has solutions. -/
lemma natCard_point [Finite F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    Nat.card W.toAffine.Point = Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} + 1 := by
  have := Fintype.ofFinite F
  classical
  rw [Nat.card_congr (pointEquivOption W hΔ), Nat.card_eq_fintype_card, Fintype.card_option,
    Nat.card_eq_fintype_card]

/-- The affine equations of `C • W` and of `W` have the same number of solutions. -/
lemma natCard_equation_variableChange (C : VariableChange F) (W : WeierstrassCurve F) :
    Nat.card {p : F × F // (C • W).toAffine.Equation p.1 p.2} =
      Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} :=
  Nat.card_congr ((vcEquiv C).subtypeEquiv fun p => equation_variableChange C W p.1 p.2)

/-- Over a finite field, if `Δ(W) ≠ 0` then `C • W` and `W` have the same number of points. -/
lemma natCard_point_variableChange [Finite F] (C : VariableChange F) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) : Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have h : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (by simp)) hΔ
  rw [natCard_point _ h, natCard_point _ hΔ, natCard_equation_variableChange]

/-- `(x, y)` is a nonsingular point of `C • W` if and only if `vcEquiv C (x, y)` is a nonsingular
point of `W`. -/
lemma nonsingular_variableChange (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
    (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular (vcEquiv C (x, y)).1 (vcEquiv C (x, y)).2 := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', equation_variableChange]
  refine and_congr_right fun _ => ?_
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    Units.val_inv_eq_inv_val, vcEquiv, Equiv.coe_fn_mk]
  have g1 : (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * y -
      (3 * x ^ 2 + 2 * ((C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x +
        (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t)) =
      (C.u : F)⁻¹ ^ 4 * ((W.a₁ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
        (3 * ((C.u : F) ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x + C.r) + W.a₄)) +
        C.s * (2 * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) + W.a₃)) := by
    field_simp
    ring
  have g2 : 2 * y + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x +
      (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) =
      (C.u : F)⁻¹ ^ 3 * (2 * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) + W.a₃) := by
    field_simp
    ring
  rw [g1, g2]
  have hi : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero hu
  simp only [mul_ne_zero_iff, ne_eq, pow_eq_zero_iff, hi, not_false_eq_true, true_and,
    OfNat.ofNat_ne_zero]
  by_cases h : 2 * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) + W.a₃ = 0
  · simp [h]
  · simp [h]

/-- The points of `W` are the point at infinity and the nonsingular affine points:
`W.toAffine.Point ≃ Option {p : F × F // W.toAffine.Nonsingular p.1 p.2}`. -/
noncomputable def pointEquivNS (W : WeierstrassCurve F) :
    W.toAffine.Point ≃ Option {p : F × F // W.toAffine.Nonsingular p.1 p.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 p.2
  left_inv P := by cases P <;> rfl
  right_inv o := by rcases o with _ | p <;> rfl

end RamanujanPetersson
