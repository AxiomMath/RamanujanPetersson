module

public import RamanujanPetersson.Modular.ES.ES.FunAct
public import RamanujanPetersson.Modular.ES.ES.W10Basis

/-!
# `polyAct` is the restriction of the function action to polynomials

For `P ∈ V10`, the weight `-10` action on the function `z ↦ P(z)` agrees with `polyAct` at every
point where the denominators `cz + d` do not vanish.

## Main results

* `fa_eval`: `(P|M)(z) = (polyAct M P)(z)`.
* `faAlg_eval`: `(P|ξ)(z) = (algAct ξ P)(z)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- For `P ∈ V10` and `cz + d ≠ 0`, `(P|M)(z) = (polyAct M P)(z)`. -/
theorem fa_eval (M : Mat2) (P : ℂ[X]) (hP : P ∈ V10) (z : ℂ) (hz : jj M z ≠ 0) :
    fa M (fun w => P.eval w) z = (polyAct M P).eval z := by
  have e : fa M (fun w => P.eval w) z = jj M z ^ 10 * P.eval (((M 0 0 : ℂ) * z + M 0 1) / jj M z) :=
    rfl
  rw [e]
  conv_lhs => rw [sum_form P hP]
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, eval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 10 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : jj M z ^ 10 = jj M z ^ i * jj M z ^ (10 - i) := by rw [← pow_add]; congr 1; omega
  unfold jj at *
  rw [this, div_pow]
  field_simp

/-- For `P ∈ V10`, `(P|ξ)(z) = (algAct ξ P)(z)` when `cz + d ≠ 0` for every `M` in the support of
`ξ`. -/
theorem faAlg_eval (ξ : HeckeAlg) (P : ℂ[X]) (hP : P ∈ V10) (z : ℂ)
    (h : ∀ M ∈ ξ.coeff.support, jj M z ≠ 0) :
    faAlg ξ (fun w => P.eval w) z = (algAct ξ P).eval z := by
  unfold faAlg algAct
  rw [LinearMap.sum_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [LinearMap.smul_apply, fa_eval M P hP z (h M hM)]
  simp [Polynomial.smul_eq_C_mul]

end RamanujanPetersson
