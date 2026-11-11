module

public import RamanujanPetersson.Gamma0.Modular.Level.EigenMask
public import RamanujanPetersson.Modular.ES.ES.FunActPoly

/-!
# Evaluating polynomial families

For a family `Φ : FunN L` with values of degree `≤ w`, evaluating the polynomial action `actN`
(resp. `algActN`) at `z` gives the function-family action `actF` (resp. `algActF`) of the evaluated
family, wherever the automorphy factors `cz + d` do not vanish.

## Main results

* `polyActW_eval`: `(P|M)(z) = (cz + d)^w P(M z)` for `deg P ≤ w`.
* `actN_eval`, `algActN_eval`: evaluation intertwines `actN` with `actF` and `algActN` with
  `algActF`.
* `funN_ext_upper`: two polynomial families agreeing on the upper half-plane are equal.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral.An4

open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset

/-- A polynomial of degree `≤ w` is `∑_{i ≤ w} pᵢ Xⁱ`. -/
theorem sum_form_w (w : ℕ) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    P = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) * X ^ i := by
  have h : P.natDegree < w + 1 := by
    rw [Polynomial.mem_degreeLT] at hP
    by_cases h0 : P = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
  conv_lhs => rw [Polynomial.as_sum_range' P (w + 1) h]
  simp [← Polynomial.C_mul_X_pow_eq_monomial]

/-- For `deg P ≤ w`, `M = [[a, b], [c, d]]` and `cz + d ≠ 0`:
`(polyActW w M P)(z) = (cz + d)^w · P(mob M z)`. -/
theorem polyActW_eval (w : ℕ) (M : Mat2) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) (z : ℂ)
    (hz : jj M z ≠ 0) : (polyActW w M P).eval z = jj M z ^ w * P.eval (mob M z) := by
  conv_rhs => rw [sum_form_w w P hP]
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk, eval_finset_sum, eval_mul, eval_C,
    eval_pow, eval_X, eval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : jj M z ^ w = jj M z ^ i * jj M z ^ (w - i) := by rw [← pow_add]; congr 1; omega
  unfold mob
  rw [this, div_pow]
  field_simp
  unfold jj
  ring

/-- For a family `Φ` with values of degree `≤ w` and `cz + d ≠ 0`, evaluating `actN L w M Φ y` at
`z` gives `actF L w M` applied to the evaluated family `x ↦ (t ↦ (Φ x)(t))`, at `y` and `z`. -/
theorem actN_eval (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Φ : FunN L)
    (hΦ : ∀ x, Φ x ∈ degreeLT ℂ (w + 1)) (y : PVec L) (z : ℂ) (hz : jj M z ≠ 0) :
    (actN L w M Φ y).eval z = actF L w M (fun x t => (Φ x).eval t) y z := by
  show (∑ x with rowAct L x M = y, polyActW w M (Φ x)).eval z = _
  rw [eval_finset_sum, actF_def]
  exact Finset.sum_congr rfl fun x _ => polyActW_eval w M _ (hΦ x) z hz

/-- For a family `Φ` with values of degree `≤ w`, and `cz + d ≠ 0` for every matrix in the support
of `ξ`, evaluating `algActN L w ξ Φ y` at `z` gives `algActF L w ξ` applied to the evaluated
family, at `y` and `z`. -/
theorem algActN_eval (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Φ : FunN L)
    (hΦ : ∀ x, Φ x ∈ degreeLT ℂ (w + 1)) (y : PVec L) (z : ℂ)
    (hz : ∀ M ∈ ξ.coeff.support, jj M z ≠ 0) :
    (algActN L w ξ Φ y).eval z = algActF L w ξ (fun x t => (Φ x).eval t) y z := by
  rw [algActF_def, linA]
  unfold algActN
  rw [LinearMap.sum_apply, Finset.sum_apply, eval_finset_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, Polynomial.eval_smul,
    actN_eval L w M Φ hΦ y z (hz M hM), smul_eq_mul]

/-- Two polynomial families `Φ`, `Φ'` with `(Φ y)(z) = (Φ' y)(z)` for all `y` and all `z` with
`0 < z.im` are equal. -/
theorem funN_ext_upper {L : ℕ} {Φ Φ' : FunN L}
    (h : ∀ y z, 0 < z.im → (Φ y).eval z = (Φ' y).eval z) : Φ = Φ' :=
  funext fun y => eq_of_eval_eq_on_upper (h y)

end RamanujanPeterssonGeneral.An4
