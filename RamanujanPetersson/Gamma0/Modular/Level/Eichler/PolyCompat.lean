module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.ActF

/-!
# `actF` on polynomial families is `actN`

For a polynomial `P` of degree `≤ w` and `jj M z ≠ 0`, the polynomial `polyActW w M P` evaluated at
`z` is `jj M z ^ w * P (mob M z) = (cz + d)^w P((az + b)/(cz + d))`. Hence, for `det M > 0` and a
family `Q` of polynomials of degree `≤ w`, evaluating `Q` on the upper half plane intertwines
`actN N w M` with `actF N w M`.

## Main results

* `eval_polyActW_an3`: `(polyActW w M P).eval z = jj M z ^ w * P.eval (mob M z)`.
* `actF_poly_an3`: `actF N w M (fun x z => (Q x).eval z) y z = (actN N w M Q y).eval z` for
  `0 < z.im`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `P` of degree `≤ w` and `jj M z ≠ 0`,
`(polyActW w M P).eval z = jj M z ^ w * P.eval (mob M z)`. -/
theorem eval_polyActW_an3 (w : ℕ) (M : Mat2) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) {z : ℂ}
    (hj : jj M z ≠ 0) :
    (polyActW w M P).eval z = jj M z ^ w * P.eval (mob M z) := by
  have hdeg : P.natDegree < w + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · have := (mem_degreeLT.mp hP); exact (natDegree_lt_iff_degree_lt h0).mpr this
  have e : (polyActW w M P) = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i) := rfl
  rw [e, eval_finset_sum, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjj : jj M z = (M 1 0 : ℂ) * z + M 1 1 := rfl
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mob, div_pow]
  rw [← hjj]
  have : jj M z ^ w = jj M z ^ (w - i) * jj M z ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [this]
  field_simp

/-- For `det M > 0`, a family `Q` of polynomials of degree `≤ w` and `0 < z.im`:
`actF N w M (fun x z => (Q x).eval z) y z = (actN N w M Q y).eval z`. -/
theorem actF_poly_an3 (N : ℕ) [NeZero N] (w : ℕ) {M : Mat2} (hM : 0 < M.det) (Q : FunN N)
    (hQ : ∀ x, Q x ∈ degreeLT ℂ (w + 1)) (y : PVec N) {z : ℂ} (hz : 0 < z.im) :
    actF N w M (fun x z => (Q x).eval z) y z = (actN N w M Q y).eval z := by
  have hj : jj M z ≠ 0 := jj_ne_zero hM hz
  unfold actF
  show _ = (∑ x ∈ Finset.univ.filter fun x : PVec N => rowAct N x M = y, polyActW w M (Q x)).eval z
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_polyActW_an3 w M (hQ x) hj]

end RamanujanPeterssonGeneral
