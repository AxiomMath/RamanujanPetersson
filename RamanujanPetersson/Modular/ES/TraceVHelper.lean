module

public import RamanujanPetersson.Modular.ES.Action
public import Mathlib.LinearAlgebra.Trace

/-!
# The trace of `polyAct M` on `V10`

For `M = [[a, b], [c, d]]`, the trace of `P ↦ polyAct M P` on `V10 = ℂ[X]_{≤ 10}`, computed in the
basis `1, X, …, X^10`, is `p₁₀(a + d, ad - bc)`, where `p₁₀ = symTrace 10`.

## Main definitions

* `V10basis`: the basis `1, X, …, X^10` of `V10`.

## Main results

* `trace_polyAct_eq`: `tr(polyAct M | V10) = symTrace 10 (tr M) (det M)`.
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial Finset

/-- For `i ≤ 10` and `M = [[a, b], [c, d]]`, `polyAct M (Xⁱ) = (aX + b)ⁱ (cX + d)^(10 - i)`. -/
lemma polyAct_X_pow (M : Mat2) (i : ℕ) (hi : i ≤ 10) :
    polyAct M (X ^ i) = (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i *
      (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i) := by
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The coefficient of `Xᵏ` in `(aX + b)ᵐ` is `aᵏ b^(m - k) (m choose k)`. -/
lemma coeff_lin_pow (a b : ℂ) (m k : ℕ) :
    ((C a * X + C b) ^ m).coeff k = a ^ k * b ^ (m - k) * (m.choose k : ℂ) := by
  rw [add_pow, finsetSum_coeff]
  have h : ∀ x ∈ Finset.range (m + 1),
      ((C a * X) ^ x * C b ^ (m - x) * (m.choose x : ℂ[X])).coeff k
        = if x = k then a ^ k * b ^ (m - k) * (m.choose k : ℂ) else 0 := by
    intro x _
    have : (C a * X) ^ x * C b ^ (m - x) * (m.choose x : ℂ[X]) =
        C (a ^ x * b ^ (m - x) * (m.choose x : ℂ)) * X ^ x := by
      simp only [mul_pow, ← C_pow, map_mul, map_natCast]; ring
    rw [this, coeff_C_mul, coeff_X_pow]
    by_cases hx : k = x
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · simp at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]

/-- For `i ≤ 10` and `M = [[a, b], [c, d]]`, the coefficient of `Xⁱ` in `polyAct M (Xⁱ)` is
`∑_{x ≤ i} aˣ b^(i - x) (i choose x) · c^(i - x) d^(10 - i - (i - x)) ((10 - i) choose (i - x))`.
-/
lemma coeff_diag (M : Mat2) (i : ℕ) (hi : i ≤ 10) :
    (polyAct M (X ^ i)).coeff i =
      ∑ x ∈ Finset.range (i + 1), (M 0 0 : ℂ) ^ x * (M 0 1 : ℂ) ^ (i - x) * (i.choose x : ℂ) *
        ((M 1 0 : ℂ) ^ (i - x) * (M 1 1 : ℂ) ^ (10 - i - (i - x)) *
          ((10 - i).choose (i - x) : ℂ)) := by
  rw [polyAct_X_pow M i hi, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [coeff_lin_pow]

/-- The sum over `i ≤ 10` of the coefficient of `Xⁱ` in `polyAct [[a, b], [c, d]] (Xⁱ)`, in the
form of `coeff_diag`, equals `symTrace 10 (a + d) (ad - bc)`. -/
lemma trace_sum_eq (a b c d : ℤ) :
    ∑ i ∈ Finset.range 11, ∑ x ∈ Finset.range (i + 1),
        (a : ℂ) ^ x * (b : ℂ) ^ (i - x) * (i.choose x : ℂ) *
          ((c : ℂ) ^ (i - x) * (d : ℂ) ^ (10 - i - (i - x)) * ((10 - i).choose (i - x) : ℂ)) =
      (symTrace 10 (a + d) (a * d - b * c) : ℂ) := by
  simp [Finset.sum_range_succ, Nat.choose, symTrace]
  ring

/-- The basis `1, X, …, X^10` of `V10`. -/
noncomputable def V10basis : Module.Basis (Fin 11) ℂ (degreeLT ℂ 11) :=
  (Pi.basisFun ℂ (Fin 11)).map (Polynomial.degreeLTEquiv ℂ 11).symm

/-- The `i`-th vector of `V10basis` is `Xⁱ`. -/
lemma V10basis_coe (i : Fin 11) : (V10basis i : ℂ[X]) = X ^ (i : ℕ) := by
  rw [V10basis, Module.Basis.map_apply]
  change (∑ j : Fin 11, monomial (j : ℕ) (Pi.basisFun ℂ (Fin 11) i j)) = X ^ (i : ℕ)
  simp [Pi.basisFun_apply, Pi.single_apply, ← C_mul_X_pow_eq_monomial]

/-- The `i`-th coordinate of `p` in `V10basis` is the coefficient of `Xⁱ` in `p`. -/
lemma V10basis_repr (p : degreeLT ℂ 11) (i : Fin 11) :
    V10basis.repr p i = (p : ℂ[X]).coeff i := by
  simp [V10basis, Module.Basis.map_repr, Polynomial.degreeLTEquiv]

/-- The trace of `polyAct M` on `degreeLT ℂ 11` is the sum over `i ≤ 10` of the coefficient of `Xⁱ`
in `polyAct M (Xⁱ)`. -/
theorem trace_polyAct_aux (M : Mat2) (h : ∀ P, P ∈ degreeLT ℂ 11 → polyAct M P ∈ degreeLT ℂ 11) :
    LinearMap.trace ℂ (degreeLT ℂ 11) ((polyAct M).restrict h) =
      ∑ i : Fin 11, (polyAct M (X ^ (i : ℕ))).coeff i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ V10basis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, V10basis_repr]
  simp [V10basis_coe]

/-- `tr(polyAct M | V10) = symTrace 10 (tr M) (det M)`. -/
theorem trace_polyAct_eq (M : Mat2) (h : ∀ P, P ∈ V10 → polyAct M P ∈ V10) :
    LinearMap.trace ℂ V10 ((polyAct M).restrict h) =
      (symTrace 10 M.trace M.det : ℂ) := by
  have := trace_polyAct_aux M h
  refine this.trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (polyAct M (X ^ i)).coeff i) 11]
  rw [Finset.sum_congr rfl fun i hi => coeff_diag M i (by have := Finset.mem_range.1 hi; omega)]
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  exact trace_sum_eq _ _ _ _

end RamanujanPetersson
