module

public import RamanujanPetersson.EllipticCurve.Hasse.Doubling
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

/-!
# The addition-subtraction map computes `x(P + Q)` and `x(P - Q)`

For an elliptic curve `y² = x³ + a x + b` over a field and points `P`, `Q`,
`shortSigma a b (sym2x P Q) = c • sym2x (P + Q) (P - Q)` for some `c ≠ 0`, where `sym2x P Q` is
projectively `(x(P) x(Q), x(P) + x(Q), 1)` (`WeierstrassCurve.Affine.Point.sym2x`).

## Main definitions

* `shortCurve`: the Weierstrass curve `y² = x³ + a x + b`.

## Main results

* `shortSigma_sym2x`: `shortSigma a b (sym2x P Q) = c • sym2x (P + Q) (P - Q)` with `c ≠ 0`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open WeierstrassCurve WeierstrassCurve.Affine

/-- The short Weierstrass curve `y² = x³ + a x + b`. -/
def shortCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R := ⟨0, 0, 0, a, b⟩

section

private lemma two_ne_zero_of_isElliptic {L : Type*} [Field L] (a b : L)
    [(shortCurve a b).IsElliptic] : (2 : L) ≠ 0 := by
  intro h
  have hΔ := (shortCurve a b).isUnit_Δ.ne_zero
  apply hΔ
  have : (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortCurve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; ring
  rw [this]
  have h16 : (16 : L) = 2 * 2 * 2 * 2 := by norm_num
  rw [h16, h]; ring

private lemma sym2x_zero_left {L : Type*} [Field L] (a b : L)
    [(shortCurve a b).IsElliptic] (Q : (shortCurve a b).toAffine.Point) :
    shortSigma a b ((0 : (shortCurve a b).toAffine.Point).sym2x Q) = Q.sym2x Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def]; ext i; fin_cases i <;> simp [shortSigma]
  · ext i; fin_cases i <;> simp [shortSigma] <;> ring

private lemma doubling_case {L : Type*} [Field L] [DecidableEq L] (a b : L)
    [(shortCurve a b).IsElliptic] (P : (shortCurve a b).toAffine.Point) :
    ∃ c : L, c ≠ 0 ∧ shortSigma a b (P.sym2x P) = c • (P + P).sym2x 0 := by
  have h2 := two_ne_zero_of_isElliptic a b
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [← Point.zero_def, zero_add]
    ext i; fin_cases i <;> simp [shortSigma]
  · have hy : y = (shortCurve a b).toAffine.negY x y ↔ y = 0 := by
      simp only [WeierstrassCurve.Affine.negY, shortCurve]
      constructor
      · intro e
        have : (2 : L) * y = 0 := by linear_combination e
        simpa [h2] using this
      · intro e; simp [e]
    have heq := (equation_iff x y).mp h.1
    simp only [shortCurve] at heq
    by_cases hy0 : y = 0
    · have hy' := hy.mpr hy0
      rw [Point.add_self_of_Y_eq hy']
      have hns : 3 * x ^ 2 + a ≠ 0 := by
        have := ((nonsingular_iff' x y).mp h).2
        simp only [shortCurve, hy0] at this
        rcases this with h' | h'
        · intro e; apply h'; linear_combination (-1 : L) * e
        · simp at h'
      refine ⟨(3 * x ^ 2 + a) ^ 2, pow_ne_zero 2 hns, ?_⟩
      subst hy0
      ext i
      fin_cases i <;> simp [shortSigma]
      · linear_combination (8 * x) * heq
      · linear_combination (-4) * heq
      · ring
    · have hy' : y ≠ (shortCurve a b).toAffine.negY x y := fun e => hy0 (hy.mp e)
      refine ⟨4 * y ^ 2, mul_ne_zero (by
        have : (4 : L) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2) (pow_ne_zero 2 hy0), ?_⟩
      have hx := Point.xRep_add_self_of_Y_ne h hy'
      rw [Point.add_self_of_Y_ne hy'] at hx
      rw [Point.add_self_of_Y_ne hy', Point.sym2x_some_zero]
      have hx0 := congrFun hx 0
      simp only [Point.xRep_some] at hx0
      simp only [Matrix.cons_val_zero] at hx0
      rw [hx0]
      have hd : (4 * x ^ 3 + b₂ (shortCurve a b).toAffine * x ^ 2 +
          2 * b₄ (shortCurve a b).toAffine * x + b₆ (shortCurve a b).toAffine) = 4 * y ^ 2 := by
        simp only [shortCurve, b₂, b₄, b₆]; linear_combination (-4 : L) * heq
      have hy2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by
        have : (4 : L) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2) (pow_ne_zero 2 hy0)
      rw [hd, Point.sym2x_some_some]
      ext i
      fin_cases i <;> simp [shortSigma, shortCurve, b₄, b₆, b₈] <;> field_simp
      · have h4 : (4 : L) ≠ 0 := by
          have : (4 : L) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero h2 h2
        field_simp
        ring1
      · linear_combination (-4) * heq
      · ring1

end

/-- For an elliptic curve `y² = x³ + a x + b` over a field and points `P`, `Q`,
`shortSigma a b (sym2x P Q) = c • sym2x (P + Q) (P - Q)` for some `c ≠ 0`. -/
theorem shortSigma_sym2x {L : Type*} [Field L] [DecidableEq L] (a b : L)
    [(shortCurve a b).IsElliptic] (P Q : (shortCurve a b).toAffine.Point) :
    ∃ c : L, c ≠ 0 ∧ shortSigma a b (P.sym2x Q) = c • (P + Q).sym2x (P - Q) := by
  have h2 := two_ne_zero_of_isElliptic a b
  have h2' : (2 : L) ≠ 0 := h2
  by_cases hP : P = 0
  · subst hP
    refine ⟨1, one_ne_zero, ?_⟩
    rw [sym2x_zero_left, zero_add, zero_sub, Point.sym2x_neg_right, one_smul]
  by_cases hQ : Q = 0
  · subst hQ
    refine ⟨1, one_ne_zero, ?_⟩
    rw [Point.sym2x_comm, sym2x_zero_left, add_zero, sub_zero, one_smul]
  rcases P with _ | ⟨x1, y1, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x2, y2, h2q⟩
  · exact absurd rfl hQ
  by_cases hx : x1 = x2
  · rcases Point.X_eq_iff.mp hx with e | e
    · rw [← e]
      obtain ⟨c, hc, hc'⟩ := doubling_case a b (Point.some x1 y1 h1)
      refine ⟨c, hc, ?_⟩
      rw [sub_self, hc']
    · have e' : Point.some x2 y2 h2q = -Point.some x1 y1 h1 := by rw [e, neg_neg]
      rw [e']
      obtain ⟨c, hc, hc'⟩ := doubling_case a b (Point.some x1 y1 h1)
      refine ⟨c, hc, ?_⟩
      rw [Point.sym2x_neg_right, hc', add_neg_cancel, sub_neg_eq_add, Point.sym2x_comm]
  · have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
    refine ⟨(x1 - x2) ^ 2, pow_ne_zero 2 hd, ?_⟩
    have hn : Point.some x2 ((shortCurve a b).toAffine.negY x2 y2)
        ((nonsingular_neg _ _).mpr h2q) = -Point.some x2 y2 h2q := rfl
    rw [sub_eq_add_neg (Point.some x1 y1 h1), Point.neg_some h2q, Point.add_of_X_ne hx,
      Point.add_of_X_ne hx, Point.sym2x_some_some, Point.sym2x_some_some]
    have e1 := (equation_iff x1 y1).mp h1.1
    have e2 := (equation_iff x2 y2).mp h2q.1
    simp only [shortCurve] at e1 e2
    ext i
    fin_cases i <;> simp [shortSigma, shortCurve, addX, slope_of_X_ne hx, negY]
    · field_simp
      linear_combination (-(y1 ^ 2 - y2 ^ 2 + (x1 ^ 3 + a * x1 + b) - (x2 ^ 3 + a * x2 + b) -
          2 * ((x1 + x2) * (x1 - x2) ^ 2))) * e1 +
        ((y1 ^ 2 - y2 ^ 2 + (x1 ^ 3 + a * x1 + b) - (x2 ^ 3 + a * x2 + b)) +
          2 * ((x1 + x2) * (x1 - x2) ^ 2)) * e2
    · field_simp
      linear_combination (-2) * e1 + (-2) * e2
    · field_simp
      ring

end RamanujanPetersson.Hasse
