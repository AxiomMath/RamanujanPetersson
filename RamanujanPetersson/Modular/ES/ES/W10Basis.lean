module

public import RamanujanPetersson.Modular.ES.ES.ActHelpers

/-!
# Explicit description of `W10`

`W10 = {P ∈ V10 : P|(1 + S) = 0, P|(1 + U + U²) = 0}` has dimension `3`; explicitly
`P = ∑ cᵢ Xⁱ ∈ W10` iff
`c₀ = -c₁₀, c₁ = c₉, c₂ = -c₈, c₃ = c₇ = -25c₉/4, c₄ = 3c₈, c₅ = 21c₉/2, c₆ = -3c₈` (free
parameters `c₈, c₉, c₁₀`).

## Main definitions

* `q9`: the polynomial `X - 25/4 X³ + 21/2 X⁵ - 25/4 X⁷ + X⁹`.
* `q8`: the polynomial `-X² + 3X⁴ - 3X⁶ + X⁸`.

## Main results

* `mem_W10_iff`: the linear equations cutting out `W10` in `V10`.
* `W10_eq_span`: `W10` is spanned by `X¹⁰ - 1`, `q9`, `q8`.
* `finrank_W10`: `dim W10 = 3`.
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

/-- A polynomial `P ∈ V10` is `∑_{i ≤ 10} P.coeff i Xⁱ`. -/
theorem sum_form (P : ℂ[X]) (hP : P ∈ V10) : P = ∑ i ∈ Finset.range 11, C (P.coeff i) * X ^ i := by
  have h : P.natDegree < 11 := by
    simp only [V10, Polynomial.mem_degreeLT] at hP
    by_cases h0 : P = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
  conv_lhs => rw [Polynomial.as_sum_range' P 11 h]
  simp [← Polynomial.C_mul_X_pow_eq_monomial]

/-- The coefficients of `P|(1 + S)` for `P ∈ V10`, in terms of those of `P`, written out degree by
degree. -/
theorem algAct_S_formula (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (1 + hk matS) P = C (P.coeff 0 + P.coeff 10) * X ^ 0 +
      C (P.coeff 1 - P.coeff 9) * X ^ 1 + C (P.coeff 2 + P.coeff 8) * X ^ 2 +
      C (P.coeff 3 - P.coeff 7) * X ^ 3 + C (P.coeff 4 + P.coeff 6) * X ^ 4 + C (0) * X ^ 5 +
      C (P.coeff 4 + P.coeff 6) * X ^ 6 + C (-P.coeff 3 + P.coeff 7) * X ^ 7 +
      C (P.coeff 2 + P.coeff 8) * X ^ 8 + C (-P.coeff 1 + P.coeff 9) * X ^ 9 +
      C (P.coeff 0 + P.coeff 10) * X ^ 10 := by
  rw [algAct_add, LinearMap.add_apply, algAct_one _ hP, algAct_hk]
  conv_lhs => arg 1; rw [sum_form P hP]
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, matS]
  simp
  ring


/-- The coefficients of `P|(1 + U + U²)` for `P ∈ V10`, in terms of those of `P`, written out
degree by degree. -/
theorem algAct_U_formula (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (1 + hk matU + hk (matU * matU)) P =
      C (2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
          P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9) * X ^ 0 +
      C (-10 * P.coeff 0 - 8 * P.coeff 1 - 10 * P.coeff 10 - 8 * P.coeff 2 - 7 * P.coeff 3 -
          6 * P.coeff 4 - 5 * P.coeff 5 - 4 * P.coeff 6 - 3 * P.coeff 7 - 2 * P.coeff 8 -
          2 * P.coeff 9) * X ^ 1 +
      C (45 * P.coeff 0 + 36 * P.coeff 1 + 45 * P.coeff 10 + 29 * P.coeff 2 + 21 * P.coeff 3 +
          15 * P.coeff 4 + 10 * P.coeff 5 + 6 * P.coeff 6 + 3 * P.coeff 7 + 2 * P.coeff 8 +
          9 * P.coeff 9) * X ^ 2 +
      C (-120 * P.coeff 0 - 84 * P.coeff 1 - 120 * P.coeff 10 - 56 * P.coeff 2 - 34 * P.coeff 3 -
          20 * P.coeff 4 - 10 * P.coeff 5 - 4 * P.coeff 6 - 2 * P.coeff 7 - 8 * P.coeff 8 -
          36 * P.coeff 9) * X ^ 3 +
      C (210 * P.coeff 0 + 126 * P.coeff 1 + 210 * P.coeff 10 + 70 * P.coeff 2 + 35 * P.coeff 3 +
          16 * P.coeff 4 + 5 * P.coeff 5 + 2 * P.coeff 6 + 7 * P.coeff 7 + 28 * P.coeff 8 +
          84 * P.coeff 9) * X ^ 4 +
      C (-252 * P.coeff 0 - 126 * P.coeff 1 - 252 * P.coeff 10 - 56 * P.coeff 2 - 21 * P.coeff 3 -
          6 * P.coeff 4 - P.coeff 5 - 6 * P.coeff 6 - 21 * P.coeff 7 - 56 * P.coeff 8 -
          126 * P.coeff 9) * X ^ 5 +
      C (210 * P.coeff 0 + 84 * P.coeff 1 + 210 * P.coeff 10 + 28 * P.coeff 2 + 7 * P.coeff 3 +
          2 * P.coeff 4 + 5 * P.coeff 5 + 16 * P.coeff 6 + 35 * P.coeff 7 + 70 * P.coeff 8 +
          126 * P.coeff 9) * X ^ 6 +
      C (-120 * P.coeff 0 - 36 * P.coeff 1 - 120 * P.coeff 10 - 8 * P.coeff 2 - 2 * P.coeff 3 -
          4 * P.coeff 4 - 10 * P.coeff 5 - 20 * P.coeff 6 - 34 * P.coeff 7 - 56 * P.coeff 8 -
          84 * P.coeff 9) * X ^ 7 +
      C (45 * P.coeff 0 + 9 * P.coeff 1 + 45 * P.coeff 10 + 2 * P.coeff 2 + 3 * P.coeff 3 +
          6 * P.coeff 4 + 10 * P.coeff 5 + 15 * P.coeff 6 + 21 * P.coeff 7 + 29 * P.coeff 8 +
          36 * P.coeff 9) * X ^ 8 +
      C (-10 * P.coeff 0 - 2 * P.coeff 1 - 10 * P.coeff 10 - 2 * P.coeff 2 - 3 * P.coeff 3 -
          4 * P.coeff 4 - 5 * P.coeff 5 - 6 * P.coeff 6 - 7 * P.coeff 7 - 8 * P.coeff 8 -
          8 * P.coeff 9) * X ^ 9 +
      C (2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
          P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9) * X ^ 10 := by
  rw [algAct_add, algAct_add]
  simp only [LinearMap.add_apply, algAct_one _ hP, algAct_hk]
  conv_lhs => arg 1; arg 1; rw [sum_form P hP]
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, matU, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  simp only [map_ofNat]
  ring


/-- `P ∈ W10` if and only if `P ∈ V10` and `c₀ = -c₁₀`, `c₁ = c₉`, `c₂ = -c₈`, `c₃ = c₇ = -25c₉/4`,
`c₄ = 3c₈`, `c₅ = 21c₉/2`, `c₆ = -3c₈`, where `cᵢ = P.coeff i`. -/
theorem mem_W10_iff (P : ℂ[X]) :
    P ∈ W10 ↔ P ∈ V10 ∧ (P.coeff 0 = -P.coeff 10 ∧ P.coeff 1 = P.coeff 9 ∧ P.coeff 2 = -P.coeff 8 ∧
      P.coeff 3 = -(25/4 : ℂ) * P.coeff 9 ∧ P.coeff 4 = 3 * P.coeff 8 ∧
      P.coeff 5 = (21/2 : ℂ) * P.coeff 9 ∧ P.coeff 6 = -3 * P.coeff 8 ∧
      P.coeff 7 = -(25/4 : ℂ) * P.coeff 9) := by
  constructor
  · rintro ⟨⟨hV, hS⟩, hU⟩
    have h1 := algAct_S_formula P hV
    have h2 := algAct_U_formula P hV
    rw [show algAct (1 + hk matS) P = 0 from hS] at h1
    rw [show algAct (1 + hk matU + hk (matU * matU)) P = 0 from hU] at h2
    have a0 : P.coeff 0 + P.coeff 10 = 0 := by
      have := congrArg (fun q => q.coeff 0) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a1 : P.coeff 1 - P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 1) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a2 : P.coeff 2 + P.coeff 8 = 0 := by
      have := congrArg (fun q => q.coeff 2) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a3 : P.coeff 3 - P.coeff 7 = 0 := by
      have := congrArg (fun q => q.coeff 3) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a4 : P.coeff 4 + P.coeff 6 = 0 := by
      have := congrArg (fun q => q.coeff 4) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a6 : P.coeff 4 + P.coeff 6 = 0 := by
      have := congrArg (fun q => q.coeff 6) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a7 : -P.coeff 3 + P.coeff 7 = 0 := by
      have := congrArg (fun q => q.coeff 7) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a8 : P.coeff 2 + P.coeff 8 = 0 := by
      have := congrArg (fun q => q.coeff 8) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a9 : -P.coeff 1 + P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 9) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a10 : P.coeff 0 + P.coeff 10 = 0 := by
      have := congrArg (fun q => q.coeff 10) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b0 : 2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
        P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 0) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b1 : -10 * P.coeff 0 - 8 * P.coeff 1 - 10 * P.coeff 10 - 8 * P.coeff 2 - 7 * P.coeff 3 -
        6 * P.coeff 4 - 5 * P.coeff 5 - 4 * P.coeff 6 - 3 * P.coeff 7 - 2 * P.coeff 8 -
        2 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 1) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b2 : 45 * P.coeff 0 + 36 * P.coeff 1 + 45 * P.coeff 10 + 29 * P.coeff 2 + 21 * P.coeff 3 +
        15 * P.coeff 4 + 10 * P.coeff 5 + 6 * P.coeff 6 + 3 * P.coeff 7 + 2 * P.coeff 8 +
        9 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 2) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b3 : -120 * P.coeff 0 - 84 * P.coeff 1 - 120 * P.coeff 10 - 56 * P.coeff 2 -
        34 * P.coeff 3 - 20 * P.coeff 4 - 10 * P.coeff 5 - 4 * P.coeff 6 - 2 * P.coeff 7 -
        8 * P.coeff 8 - 36 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 3) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b4 : 210 * P.coeff 0 + 126 * P.coeff 1 + 210 * P.coeff 10 + 70 * P.coeff 2 +
        35 * P.coeff 3 + 16 * P.coeff 4 + 5 * P.coeff 5 + 2 * P.coeff 6 + 7 * P.coeff 7 +
        28 * P.coeff 8 + 84 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 4) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b5 : -252 * P.coeff 0 - 126 * P.coeff 1 - 252 * P.coeff 10 - 56 * P.coeff 2 -
        21 * P.coeff 3 - 6 * P.coeff 4 - P.coeff 5 - 6 * P.coeff 6 - 21 * P.coeff 7 -
        56 * P.coeff 8 - 126 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 5) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b6 : 210 * P.coeff 0 + 84 * P.coeff 1 + 210 * P.coeff 10 + 28 * P.coeff 2 +
        7 * P.coeff 3 + 2 * P.coeff 4 + 5 * P.coeff 5 + 16 * P.coeff 6 + 35 * P.coeff 7 +
        70 * P.coeff 8 + 126 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 6) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b7 : -120 * P.coeff 0 - 36 * P.coeff 1 - 120 * P.coeff 10 - 8 * P.coeff 2 -
        2 * P.coeff 3 - 4 * P.coeff 4 - 10 * P.coeff 5 - 20 * P.coeff 6 - 34 * P.coeff 7 -
        56 * P.coeff 8 - 84 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 7) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b8 : 45 * P.coeff 0 + 9 * P.coeff 1 + 45 * P.coeff 10 + 2 * P.coeff 2 + 3 * P.coeff 3 +
        6 * P.coeff 4 + 10 * P.coeff 5 + 15 * P.coeff 6 + 21 * P.coeff 7 + 29 * P.coeff 8 +
        36 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 8) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b9 : -10 * P.coeff 0 - 2 * P.coeff 1 - 10 * P.coeff 10 - 2 * P.coeff 2 - 3 * P.coeff 3 -
        4 * P.coeff 4 - 5 * P.coeff 5 - 6 * P.coeff 6 - 7 * P.coeff 7 - 8 * P.coeff 8 -
        8 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 9) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b10 : 2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
        P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 10) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    refine ⟨hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (1) * a0
    · linear_combination (1) * a1
    · linear_combination (1) * a2
    · linear_combination (-(25/4 : ℂ)) * a0 + (-(25/8 : ℂ)) * a1 + (-(11/8 : ℂ)) * a2 +
        ((1/2 : ℂ)) * a3 + (-(1/8 : ℂ)) * a4 + ((25/8 : ℂ)) * b0 + ((9/8 : ℂ)) * b1 +
        ((1/4 : ℂ)) * b2
    · linear_combination (-(3/2 : ℂ)) * a1 + (-(3/2 : ℂ)) * a2 + (-1) * a3 + ((1/2 : ℂ)) * a4 +
        (-(5/2 : ℂ)) * b0 + (-(1/2 : ℂ)) * b1
    · linear_combination ((21/2 : ℂ)) * a0 + ((21/4 : ℂ)) * a1 + ((7/4 : ℂ)) * a2 +
        (-(3/4 : ℂ)) * a4 + (-(21/4 : ℂ)) * b0 + (-(9/4 : ℂ)) * b1 + (-(1/2 : ℂ)) * b2
    · linear_combination ((3/2 : ℂ)) * a1 + ((3/2 : ℂ)) * a2 + (1) * a3 + ((1/2 : ℂ)) * a4 +
        ((5/2 : ℂ)) * b0 + ((1/2 : ℂ)) * b1
    · linear_combination (-(25/4 : ℂ)) * a0 + (-(25/8 : ℂ)) * a1 + (-(11/8 : ℂ)) * a2 +
        (-(1/2 : ℂ)) * a3 + (-(1/8 : ℂ)) * a4 + ((25/8 : ℂ)) * b0 + ((9/8 : ℂ)) * b1 +
        ((1/4 : ℂ)) * b2
  · rintro ⟨hV, r0, r1, r2, r3, r4, r5, r6, r7⟩
    refine ⟨⟨hV, ?_⟩, ?_⟩
    · change algAct (1 + hk matS) P = 0
      rw [algAct_S_formula P hV]
      have a0 : P.coeff 0 + P.coeff 10 = 0 := by linear_combination (1) * (r0)
      have a1 : P.coeff 1 - P.coeff 9 = 0 := by linear_combination (1) * (r1)
      have a2 : P.coeff 2 + P.coeff 8 = 0 := by linear_combination (1) * (r2)
      have a3 : P.coeff 3 - P.coeff 7 = 0 := by linear_combination (1) * (r3) + (-1) * (r7)
      have a4 : P.coeff 4 + P.coeff 6 = 0 := by linear_combination (1) * (r4) + (1) * (r6)
      have a6 : P.coeff 4 + P.coeff 6 = 0 := by linear_combination (1) * (r4) + (1) * (r6)
      have a7 : -P.coeff 3 + P.coeff 7 = 0 := by linear_combination (-1) * (r3) + (1) * (r7)
      have a8 : P.coeff 2 + P.coeff 8 = 0 := by linear_combination (1) * (r2)
      have a9 : -P.coeff 1 + P.coeff 9 = 0 := by linear_combination (-1) * (r1)
      have a10 : P.coeff 0 + P.coeff 10 = 0 := by linear_combination (1) * (r0)
      rw [a0, a1, a2, a3, a4, a7, a9]
      simp
    · change algAct (1 + hk matU + hk (matU * matU)) P = 0
      rw [algAct_U_formula P hV]
      have b0 : 2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
          P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9 = 0 := by
        linear_combination (2) * (r0) + (1) * (r1) + (1) * (r2) + (1) * (r3) + (1) * (r4) +
          (1) * (r5) + (1) * (r6) + (1) * (r7)
      have b1 : -10 * P.coeff 0 - 8 * P.coeff 1 - 10 * P.coeff 10 - 8 * P.coeff 2 - 7 * P.coeff 3 -
          6 * P.coeff 4 - 5 * P.coeff 5 - 4 * P.coeff 6 - 3 * P.coeff 7 - 2 * P.coeff 8 -
          2 * P.coeff 9 = 0 := by
        linear_combination (-10) * (r0) + (-8) * (r1) + (-8) * (r2) + (-7) * (r3) + (-6) * (r4) +
          (-5) * (r5) + (-4) * (r6) + (-3) * (r7)
      have b2 : 45 * P.coeff 0 + 36 * P.coeff 1 + 45 * P.coeff 10 + 29 * P.coeff 2 +
          21 * P.coeff 3 + 15 * P.coeff 4 + 10 * P.coeff 5 + 6 * P.coeff 6 + 3 * P.coeff 7 +
          2 * P.coeff 8 + 9 * P.coeff 9 = 0 := by
        linear_combination (45) * (r0) + (36) * (r1) + (29) * (r2) + (21) * (r3) + (15) * (r4) +
          (10) * (r5) + (6) * (r6) + (3) * (r7)
      have b3 : -120 * P.coeff 0 - 84 * P.coeff 1 - 120 * P.coeff 10 - 56 * P.coeff 2 -
          34 * P.coeff 3 - 20 * P.coeff 4 - 10 * P.coeff 5 - 4 * P.coeff 6 - 2 * P.coeff 7 -
          8 * P.coeff 8 - 36 * P.coeff 9 = 0 := by
        linear_combination (-120) * (r0) + (-84) * (r1) + (-56) * (r2) + (-34) * (r3) +
          (-20) * (r4) + (-10) * (r5) + (-4) * (r6) + (-2) * (r7)
      have b4 : 210 * P.coeff 0 + 126 * P.coeff 1 + 210 * P.coeff 10 + 70 * P.coeff 2 +
          35 * P.coeff 3 + 16 * P.coeff 4 + 5 * P.coeff 5 + 2 * P.coeff 6 + 7 * P.coeff 7 +
          28 * P.coeff 8 + 84 * P.coeff 9 = 0 := by
        linear_combination (210) * (r0) + (126) * (r1) + (70) * (r2) + (35) * (r3) + (16) * (r4) +
          (5) * (r5) + (2) * (r6) + (7) * (r7)
      have b5 : -252 * P.coeff 0 - 126 * P.coeff 1 - 252 * P.coeff 10 - 56 * P.coeff 2 -
          21 * P.coeff 3 - 6 * P.coeff 4 - P.coeff 5 - 6 * P.coeff 6 - 21 * P.coeff 7 -
          56 * P.coeff 8 - 126 * P.coeff 9 = 0 := by
        linear_combination (-252) * (r0) + (-126) * (r1) + (-56) * (r2) + (-21) * (r3) +
          (-6) * (r4) + (-1) * (r5) + (-6) * (r6) + (-21) * (r7)
      have b6 : 210 * P.coeff 0 + 84 * P.coeff 1 + 210 * P.coeff 10 + 28 * P.coeff 2 +
          7 * P.coeff 3 + 2 * P.coeff 4 + 5 * P.coeff 5 + 16 * P.coeff 6 + 35 * P.coeff 7 +
          70 * P.coeff 8 + 126 * P.coeff 9 = 0 := by
        linear_combination (210) * (r0) + (84) * (r1) + (28) * (r2) + (7) * (r3) + (2) * (r4) +
          (5) * (r5) + (16) * (r6) + (35) * (r7)
      have b7 : -120 * P.coeff 0 - 36 * P.coeff 1 - 120 * P.coeff 10 - 8 * P.coeff 2 -
          2 * P.coeff 3 - 4 * P.coeff 4 - 10 * P.coeff 5 - 20 * P.coeff 6 - 34 * P.coeff 7 -
          56 * P.coeff 8 - 84 * P.coeff 9 = 0 := by
        linear_combination (-120) * (r0) + (-36) * (r1) + (-8) * (r2) + (-2) * (r3) + (-4) * (r4) +
          (-10) * (r5) + (-20) * (r6) + (-34) * (r7)
      have b8 : 45 * P.coeff 0 + 9 * P.coeff 1 + 45 * P.coeff 10 + 2 * P.coeff 2 + 3 * P.coeff 3 +
          6 * P.coeff 4 + 10 * P.coeff 5 + 15 * P.coeff 6 + 21 * P.coeff 7 + 29 * P.coeff 8 +
          36 * P.coeff 9 = 0 := by
        linear_combination (45) * (r0) + (9) * (r1) + (2) * (r2) + (3) * (r3) + (6) * (r4) +
          (10) * (r5) + (15) * (r6) + (21) * (r7)
      have b9 : -10 * P.coeff 0 - 2 * P.coeff 1 - 10 * P.coeff 10 - 2 * P.coeff 2 - 3 * P.coeff 3 -
          4 * P.coeff 4 - 5 * P.coeff 5 - 6 * P.coeff 6 - 7 * P.coeff 7 - 8 * P.coeff 8 -
          8 * P.coeff 9 = 0 := by
        linear_combination (-10) * (r0) + (-2) * (r1) + (-2) * (r2) + (-3) * (r3) + (-4) * (r4) +
          (-5) * (r5) + (-6) * (r6) + (-7) * (r7)
      have b10 : 2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
          P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9 = 0 := by
        linear_combination (2) * (r0) + (1) * (r1) + (1) * (r2) + (1) * (r3) + (1) * (r4) +
          (1) * (r5) + (1) * (r6) + (1) * (r7)
      rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
      simp


/-- A polynomial of degree at most `10` lies in `V10`. -/
theorem V10_of_natDegree_le {P : ℂ[X]} (h : P.natDegree ≤ 10) : P ∈ V10 := by
  simp only [V10, Polynomial.mem_degreeLT]
  exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le h)

/-- The coefficients of `P ∈ V10` vanish in degrees `≥ 11`. -/
theorem coeff_eq_zero_of_V10 {P : ℂ[X]} (h : P ∈ V10) {k : ℕ} (hk : 11 ≤ k) : P.coeff k = 0 := by
  simp only [V10, Polynomial.mem_degreeLT] at h
  exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le h (by exact_mod_cast hk))

/-- `X¹⁰ - 1 ∈ W10`. -/
theorem p0_mem_W10 : (X ^ 10 - 1 : ℂ[X]) ∈ W10 := by
  rw [mem_W10_iff]
  refine ⟨V10_of_natDegree_le ?_, ?_⟩
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

/-- The polynomial `X - 25/4 X³ + 21/2 X⁵ - 25/4 X⁷ + X⁹`. -/
noncomputable def q9 : ℂ[X] :=
  X - C (25/4 : ℂ) * X ^ 3 + C (21/2 : ℂ) * X ^ 5 - C (25/4 : ℂ) * X ^ 7 + X ^ 9

/-- The polynomial `-X² + 3X⁴ - 3X⁶ + X⁸`. -/
noncomputable def q8 : ℂ[X] := -X ^ 2 + C 3 * X ^ 4 - C 3 * X ^ 6 + X ^ 8

/-- The coefficients of `q9`. -/
theorem coeff_q9 (k : ℕ) : q9.coeff k =
    if k = 1 ∨ k = 9 then 1 else if k = 3 ∨ k = 7 then -(25/4 : ℂ)
    else if k = 5 then (21/2 : ℂ) else 0 := by
  simp only [q9, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X]
  by_cases h1 : k = 1 <;> by_cases h3 : k = 3 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
    by_cases h9 : k = 9 <;> simp [h1, h3, h5, h7, h9, eq_comm]

/-- The coefficients of `q8`. -/
theorem coeff_q8 (k : ℕ) : q8.coeff k = if k = 8 then 1 else if k = 2 then -1 else if k = 4 then 3
    else if k = 6 then -3 else 0 := by
  simp only [q8, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h2 : k = 2 <;> by_cases h4 : k = 4 <;> by_cases h6 : k = 6 <;> by_cases h8 : k = 8 <;>
    simp [h2, h4, h6, h8]

/-- `X¹⁰ - 1`, `q9`, `q8` are linearly independent. -/
theorem linearIndependent_basis : LinearIndependent ℂ ![(X ^ 10 - 1 : ℂ[X]), q9, q8] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • (X ^ 10 - 1 : ℂ[X]) + g 1 • q9 + g 2 • q8 = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have k10 := congrArg (fun P => P.coeff 10) hg'
  have k9 := congrArg (fun P => P.coeff 9) hg'
  have k8 := congrArg (fun P => P.coeff 8) hg'
  simp [coeff_q9, coeff_q8, Polynomial.coeff_X_pow, Polynomial.coeff_one] at k10 k9 k8
  intro i; fin_cases i <;> simpa using ‹_›

/-- `W10` is the span of `X¹⁰ - 1`, `q9` and `q8`. -/
theorem W10_eq_span : W10 = Submodule.span ℂ (Set.range ![(X ^ 10 - 1 : ℂ[X]), q9, q8]) := by
  ext P
  constructor
  · intro hP
    obtain ⟨hV, r0, r1, r2, r3, r4, r5, r6, r7⟩ := (mem_W10_iff P).mp hP
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![P.coeff 10, P.coeff 9, P.coeff 8], ?_⟩
    ext k
    simp only [Fin.sum_univ_three, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply]
    by_cases hk : 11 ≤ k
    · rw [coeff_eq_zero_of_V10 hV hk]
      simp [coeff_q9, coeff_q8, Polynomial.coeff_X_pow, Polynomial.coeff_one, show k ≠ 0 by omega,
        show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega,
        show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega,
        show k ≠ 9 by omega, show k ≠ 10 by omega]
    · interval_cases k <;> simp [coeff_q9, coeff_q8, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        r0, r1, r2, r3, r4, r5, r6, r7] <;> ring
  · intro hP
    refine Submodule.span_le.mpr ?_ hP
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact p0_mem_W10
    · change q9 ∈ W10
      rw [mem_W10_iff]
      refine ⟨V10_of_natDegree_le ?_, ?_⟩
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [coeff_q9]
        split_ifs <;> first | omega | rfl
      · simp [coeff_q9]
    · change q8 ∈ W10
      rw [mem_W10_iff]
      refine ⟨V10_of_natDegree_le ?_, ?_⟩
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [coeff_q8]
        split_ifs <;> first | omega | rfl
      · simp [coeff_q8]

/-- `dim W10 = 3`. -/
theorem finrank_W10 : Module.finrank ℂ W10 = 3 := by
  rw [W10_eq_span, finrank_span_eq_card linearIndependent_basis]
  simp

end RamanujanPetersson
