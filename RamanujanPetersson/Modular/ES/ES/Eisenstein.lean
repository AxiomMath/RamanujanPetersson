module

public import RamanujanPetersson.Modular.ES.ES.W10Basis
public import RamanujanPetersson.Modular.ES.ES.ActHelpers

/-!
# The Eisenstein eigenvector `X¹⁰ - 1`

From (A) applied to the constant `1` (`1|T = 1`, so `1|(1 - T) = 0`):
`(1|(1 - S))|ξ = (1|T_n^∞)|(1 - S)`, `1|(1 - S) = 1 - X¹⁰`,
`1|T_n^∞ = ∑_{ad = n} d¹⁰ · d = σ₁₁(n)`.

## Main results

* `algAct_heckeInfty_one`: `1|T_n^∞ = σ₁₁(n)`.
* `algAct_p0`: `(X¹⁰ - 1)|ξ = σ₁₁(n) (X¹⁰ - 1)` under (A).
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

/-- `1 ∈ V10`. -/
theorem one_mem_V10 : (1 : ℂ[X]) ∈ V10 := by
  simp [V10, Polynomial.mem_degreeLT]

/-- `polyAct M 1 = (cX + d)¹⁰` for `M = [[a, b], [c, d]]`. -/
theorem polyAct_one_poly (M : Mat2) :
    polyAct M 1 = (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ 10 := by
  simp [polyAct, Finset.sum_range_succ', coeff_one]

/-- `1|(1 - S) = 1 - X¹⁰`. -/
theorem algAct_S_one : algAct (1 - hk matS) 1 = 1 - X ^ 10 := by
  rw [algAct_sub, LinearMap.sub_apply, algAct_one _ one_mem_V10, algAct_hk, polyAct_one_poly]
  simp [matS]

/-- `1|(1 - T) = 0`. -/
theorem algAct_T_one : algAct (1 - hk matT) 1 = 0 := by
  rw [algAct_sub, LinearMap.sub_apply, algAct_one _ one_mem_V10, algAct_hk, polyAct_one_poly]
  simp [matT]

/-- `1|T_n^∞ = σ₁₁(n)`. -/
theorem algAct_heckeInfty_one (n : ℕ) :
    algAct (heckeInfty n) 1 = (ArithmeticFunction.sigma 11 n : ℂ) • (1 : ℂ[X]) := by
  unfold heckeInfty
  rw [algAct_sum, LinearMap.sum_apply]
  have : ∀ a ∈ n.divisors, algAct (∑ b ∈ Finset.range (n / a),
      hk !![(a : ℤ), b; 0, (n / a : ℕ)]) 1 = (((n / a : ℕ) : ℂ) ^ 11) • (1 : ℂ[X]) := by
    intro a ha
    rw [algAct_sum, LinearMap.sum_apply]
    simp only [algAct_hk, polyAct_one_poly]
    have h : ∀ x ∈ Finset.range (n / a), (C (((!![(a : ℤ), (x : ℤ); 0, ((n / a : ℕ) : ℤ)] :
        Mat2) 1 0 : ℤ) : ℂ) * X + C (((!![(a : ℤ), (x : ℤ); 0, ((n / a : ℕ) : ℤ)] :
        Mat2) 1 1 : ℤ) : ℂ)) ^ 10 = C (((n / a : ℕ) : ℂ) ^ 10) := by
      intro x _
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_zero, map_zero, zero_mul, zero_add,
        Int.cast_natCast, C_pow]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← C_eq_natCast,
      ← C_mul, smul_eq_C_mul, mul_one]
    congr 1; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_smul, ArithmeticFunction.sigma_apply]
  congr 1
  push_cast
  rw [Nat.sum_div_divisors n (fun d => (d : ℂ) ^ 11)]

/-- If `ξ` is supported on matrices of determinant `n ≥ 1` and satisfies (A), then
`(X¹⁰ - 1)|ξ = σ₁₁(n) (X¹⁰ - 1)`. -/
theorem algAct_p0 (n : ℕ) (_hn : 1 ≤ n) (ξ : HeckeAlg) (_hS : SupportedDet n ξ) (hA : PropA n ξ) :
    algAct ξ (X ^ 10 - 1 : ℂ[X]) = (ArithmeticFunction.sigma 11 n : ℂ) • (X ^ 10 - 1 : ℂ[X]) := by
  obtain ⟨η, hη⟩ := hA
  have h := algAct_eq_of_pmEq hη 1 one_mem_V10
  rw [algAct_sub, LinearMap.sub_apply, algAct_mul _ _ _ one_mem_V10, algAct_mul _ _ _ one_mem_V10,
    algAct_mul _ _ _ one_mem_V10,
    algAct_S_one, algAct_heckeInfty_one, map_smul, algAct_S_one, algAct_T_one, map_zero] at h
  have h2 : algAct ξ (1 - X ^ 10) = (ArithmeticFunction.sigma 11 n : ℂ) • (1 - X ^ 10 : ℂ[X]) := by
    exact sub_eq_zero.mp h
  have h3 : (X ^ 10 - 1 : ℂ[X]) = -(1 - X ^ 10) := by ring
  rw [h3, map_neg, h2, smul_neg]

end RamanujanPetersson
