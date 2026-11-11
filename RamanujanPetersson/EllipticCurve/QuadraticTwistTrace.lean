module

public import RamanujanPetersson.EllipticSums
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic twists negate the trace of Frobenius

Over a finite field `F` of odd characteristic with quadratic character `χ`, an elliptic curve
`y² = x³ + a₂x² + a₄x + a₆` has trace of Frobenius `-∑_x χ(x³ + a₂x² + a₄x + a₆)`. For a nonsquare
`d`, its quadratic twist `y² = x³ + d a₂x² + d² a₄x + d³ a₆` has the opposite trace.

## Main definitions

* `pointEquivOptionQ`: the points of an elliptic curve as `∞` or a solution of its equation.

## Main results

* `traceFrob_eq_neg_sum`: `traceFrob W = -∑_x χ(x³ + a₂x² + a₄x + a₆)` when `a₁ = a₃ = 0`.
* `traceFrob_twist`: the quadratic twist by a nonsquare negates the trace of Frobenius.
* `traceFrob_twist_short`: the same for `y² = x³ + A x + B` and `y² = x³ + d² A x + d³ B`.
-/

@[expose] public section

namespace RamanujanPetersson

open WeierstrassCurve WeierstrassCurve.Affine

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Points of an elliptic Weierstrass curve are `∞` or a solution of the equation. -/
noncomputable def pointEquivOptionQ (W : WeierstrassCurve F) [W.IsElliptic] :
    W.toAffine.Point ≃ Option {xy : F × F // W.toAffine.Equation xy.1 xy.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), equation_iff_nonsingular.mpr h⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 (equation_iff_nonsingular.mp p.2)
  left_inv P := by cases P <;> rfl
  right_inv P := by rcases P with _ | ⟨⟨x, y⟩, h⟩ <;> rfl

/-- If `char F ≠ 2` and `W` is elliptic with `a₁ = a₃ = 0`, then
`traceFrob W = -∑_x χ(x³ + a₂x² + a₄x + a₆)`, where `χ` is the quadratic character of `F`. -/
theorem traceFrob_eq_neg_sum (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) :
    traceFrob W = - ∑ x : F, quadraticChar F (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  classical
  unfold traceFrob
  rw [Nat.card_congr (pointEquivOptionQ W), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun xy : F × F => W.toAffine.Equation xy.1 xy.2).card =
      ∑ x : F, ((x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ : F) |> fun c =>
        (Finset.univ.filter fun y : F => y ^ 2 = c).card) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = (Finset.univ.filter fun y : F => y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆).card
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
      rw [equation_iff]; simp [h1, h3]
    simp only [this]
  rw [hsub]
  have hq : ∀ c : F, ((Finset.univ.filter fun y : F => y ^ 2 = c).card : ℤ) =
      quadraticChar F c + 1 := by
    intro c
    have := quadraticChar_card_sqrts hF c
    simpa [Set.toFinset_ofPred] using this
  push_cast
  simp only [hq, Finset.sum_add_distrib]
  simp [Finset.card_univ]

omit [Fintype F] [DecidableEq F] in
/-- The discriminant of the quadratic twist by `d` (with `a₁ = a₃ = 0`) is `d⁶ Δ`. -/
lemma Δ_twist (W W' : WeierstrassCurve F) (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (d : F)
    (h1' : W'.a₁ = 0) (h2' : W'.a₂ = d * W.a₂) (h3' : W'.a₃ = 0) (h4' : W'.a₄ = d ^ 2 * W.a₄)
    (h6' : W'.a₆ = d ^ 3 * W.a₆) : W'.Δ = d ^ 6 * W.Δ := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h1, h3, h1', h2', h3', h4', h6']
  ring

omit [Fintype F] [DecidableEq F] in
/-- The twist of an elliptic curve (`a₁ = a₃ = 0`) by a nonzero `d` is elliptic. -/
lemma isElliptic_twist (W W' : WeierstrassCurve F) [W.IsElliptic] (h1 : W.a₁ = 0)
    (h3 : W.a₃ = 0) (d : F) (hd : d ≠ 0)
    (h1' : W'.a₁ = 0) (h2' : W'.a₂ = d * W.a₂) (h3' : W'.a₃ = 0) (h4' : W'.a₄ = d ^ 2 * W.a₄)
    (h6' : W'.a₆ = d ^ 3 * W.a₆) : W'.IsElliptic := by
  rw [isElliptic_iff, Δ_twist W W' h1 h3 d h1' h2' h3' h4' h6']
  exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hd)).mul W.isUnit_Δ

omit [DecidableEq F] in
/-- In odd characteristic, for `W` elliptic with `a₁ = a₃ = 0` and `d` a nonsquare, the twist `W'`
with coefficients `(0, d a₂, 0, d² a₄, d³ a₆)` has `traceFrob W' = - traceFrob W`. -/
theorem traceFrob_twist (hF : ringChar F ≠ 2) (W W' : WeierstrassCurve F) [W.IsElliptic]
    [W'.IsElliptic] (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (d : F) (hd : ¬ IsSquare d)
    (h1' : W'.a₁ = 0) (h2' : W'.a₂ = d * W.a₂) (h3' : W'.a₃ = 0) (h4' : W'.a₄ = d ^ 2 * W.a₄)
    (h6' : W'.a₆ = d ^ 3 * W.a₆) : traceFrob W' = - traceFrob W := by
  classical
  have hd0 : d ≠ 0 := fun h => hd (h ▸ ⟨0, by simp⟩)
  rw [traceFrob_eq_neg_sum hF W' h1' h3', traceFrob_eq_neg_sum hF W h1 h3, neg_neg,
    ← Equiv.sum_comp (Equiv.mulLeft₀ d hd0)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change -quadraticChar F ((d * y) ^ 3 + W'.a₂ * (d * y) ^ 2 + W'.a₄ * (d * y) + W'.a₆) = _
  have e : (d * y) ^ 3 + W'.a₂ * (d * y) ^ 2 + W'.a₄ * (d * y) + W'.a₆ =
      d ^ 3 * (y ^ 3 + W.a₂ * y ^ 2 + W.a₄ * y + W.a₆) := by
    rw [h2', h4', h6']; ring
  rw [e, map_mul, map_pow, quadraticChar_neg_one_iff_not_isSquare.mpr hd]
  norm_num

omit [DecidableEq F] in
/-- In odd characteristic, for a nonsquare `d`, the elliptic curves `y² = x³ + d² A x + d³ B` and
`y² = x³ + A x + B` have opposite traces of Frobenius. -/
theorem traceFrob_twist_short (hF : ringChar F ≠ 2) (A B d : F) (hd : ¬ IsSquare d)
    [(⟨0, 0, 0, A, B⟩ : WeierstrassCurve F).IsElliptic]
    [(⟨0, 0, 0, d ^ 2 * A, d ^ 3 * B⟩ : WeierstrassCurve F).IsElliptic] :
    traceFrob (⟨0, 0, 0, d ^ 2 * A, d ^ 3 * B⟩ : WeierstrassCurve F) =
      - traceFrob (⟨0, 0, 0, A, B⟩ : WeierstrassCurve F) :=
  traceFrob_twist hF _ _ rfl rfl d hd rfl (by simp) rfl rfl rfl

end

end RamanujanPetersson
