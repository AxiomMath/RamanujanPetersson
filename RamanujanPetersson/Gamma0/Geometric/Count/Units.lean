module

public import RamanujanPetersson.Gamma0.Geometric.Count.Transport
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm

/-!
# Points of order `> 3` are centres of a Tate normal form

At a nonsingular point `(x, y)` of exact order `n > 3`, the division-polynomial values `ψ₂(x, y)`
and `Ψ₃(x)` are nonzero; these are the conditions for a change of variables taking `(x, y)` to the
point `(0, 0)` of a Tate normal form.

## Main results

* `isUnit_of_ordAt`: `ψ₂(x, y)` and `Ψ₃(x)` are units at a point of exact order `n > 3`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]

/-- At a nonsingular point `(x, y)` of exact order `n > 2`, `ψ₂(x, y) ≠ 0`. -/
theorem ψ₂_ne_zero_of_ordAt (W : WeierstrassCurve K) {n : ℕ} (hn : 2 < n) {x y : K}
    (h : OrdAt W n x y) : W.ψ₂.evalEval x y ≠ 0 := by
  obtain ⟨hns, ho⟩ := h
  intro h0
  have := (addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero W hns).mpr h0
  omega

/-- At a nonsingular point `(x, y)` of exact order `n > 3`, `Ψ₃(x) ≠ 0`. -/
theorem Ψ₃_ne_zero_of_ordAt (W : WeierstrassCurve K) {n : ℕ} (hn : 3 < n) {x y : K}
    (h : OrdAt W n x y) : W.Ψ₃.eval x ≠ 0 := by
  obtain ⟨hns, ho⟩ := h
  intro h0
  have h1 : (W.ΨSq 3).eval x = 0 := by
    rw [ΨSq_three]; simp [h0]
  have h2 := (eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hns 3).mp h1
  have h3 : (3 : ℕ) • Point.some x y hns = 0 := by
    have := (zsmul_fromAffine_eq_zero_iff (E := W) (P := Point.some x y hns) (n := 3)).mp
    exact this (by exact_mod_cast h2)
  have := addOrderOf_dvd_of_nsmul_eq_zero h3
  rw [ho] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- At a nonsingular point `(x, y)` of exact order `n > 3`, `ψ₂(x, y)` and `Ψ₃(x)` are units. -/
theorem isUnit_of_ordAt (W : WeierstrassCurve K) {n : ℕ} (hn : 3 < n) {x y : K}
    (h : OrdAt W n x y) :
    IsUnit (W.ψ₂.evalEval x y) ∧ IsUnit (W.Ψ₃.eval x) :=
  ⟨(ψ₂_ne_zero_of_ordAt W (by omega) h).isUnit, (Ψ₃_ne_zero_of_ordAt W hn h).isUnit⟩

end RamanujanPeterssonGeneral
