module

public import RamanujanPetersson.EllipticCurve.Hasse.ShortGroupLaw
public import RamanujanPetersson.EllipticCurve.JLine.VarChange
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Reduction to short Weierstrass form

For an elliptic curve `W` over a field with `2, 3 ≠ 0`, a change of variables takes `W` to a curve
`y² = x³ + ax + b` (`WeierstrassCurve.exists_variableChange_isShortNF`), and changes of variables
induce bijections on points.

## Main results

* `natCard_point_variableChange`: a change of variables preserves the number of points.
* `shortCurve_isElliptic`: `y² = x³ + a x + b` is elliptic when `2 ≠ 0` and `4a³ + 27b² ≠ 0`.
* `exists_short`: in characteristic `≠ 2, 3`, an elliptic curve has as many points as some
  `y² = x³ + a x + b` with `4a³ + 27b² ≠ 0`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open WeierstrassCurve WeierstrassCurve.Affine

/-- A change of variables `C` does not change the number of points: `#(C • W)(F) = #W(F)`. -/
theorem natCard_point_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : WeierstrassCurve.VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr ((pointEquivNS (C • W)).trans
    ((Equiv.optionCongr ((vcEquiv C).subtypeEquiv fun p =>
      nonsingular_variableChange C W p.1 p.2)).trans (pointEquivNS W).symm))

/-- If `2 ≠ 0` and `4a³ + 27b² ≠ 0`, then `y² = x³ + a x + b` is an elliptic curve. -/
theorem shortCurve_isElliptic {F : Type*} [Field F] (a b : F) (h2 : (2 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortCurve a b).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  have : (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortCurve, Δ, b₂, b₄, b₆, b₈]; ring
  rw [this]
  exact mul_ne_zero (by
    have : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [this]; exact neg_ne_zero.mpr (pow_ne_zero _ h2)) hΔ

/-- In characteristic `≠ 2, 3`, an elliptic curve `W` over a field has as many points as some curve
`y² = x³ + a x + b` with `4a³ + 27b² ≠ 0`. -/
theorem exists_short {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
      Nat.card W.toAffine.Point = Nat.card (shortCurve a b).toAffine.Point := by
  let : Invertible (2 : F) := invertibleOfNonzero h2
  let : Invertible (3 : F) := invertibleOfNonzero h3
  set C := W.toShortNF
  have hS : (C • W).IsShortNF := W.toShortNF_spec
  have heq : C • W = shortCurve (C • W).a₄ (C • W).a₆ := by
    ext <;> simp [shortCurve, a₂_of_isShortNF]
  refine ⟨(C • W).a₄, (C • W).a₆, ?_, ?_⟩
  · have h := (C • W).isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF] at h
    intro h0; apply h; rw [h0]; ring
  · rw [← heq]; exact (natCard_point_variableChange W C).symm

end RamanujanPetersson.Hasse
