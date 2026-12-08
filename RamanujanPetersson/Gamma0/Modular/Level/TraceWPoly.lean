module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs

/-!
# Polynomials fixed by `[[1, N], [0, 1]]` and `[[1, 0], [N, 1]]`

Write `P|M = polyActW w M P`. For `N ≠ 0` and `w > 0`, the polynomials `P - P|[[1, N], [0, 1]]` for
`P ∈ ℂ[X]_{≤ w}`, together with `1 - 1|[[1, 0], [N, 1]]`, span `ℂ[X]_{≤ w}`, and no nonzero
`P ∈ ℂ[X]_{≤ w}` is fixed by both matrices.

## Main definitions

* `matTN_trw N`: `T^N = [[1, N], [0, 1]]`.
* `matLN_trw N`: `[[1, 0], [N, 1]]`.

## Main results

* `degreeLT_le_of_gens_trw`: a submodule containing these polynomials contains `ℂ[X]_{≤ w}`.
* `fixed_zero_trw`: a polynomial in `ℂ[X]_{≤ w}` fixed by both matrices is `0`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- `T^N = [[1, N], [0, 1]]`. -/
def matTN_trw (N : ℕ) : Mat2 := !![1, (N : ℤ); 0, 1]

/-- `[[1, 0], [N, 1]]`. -/
def matLN_trw (N : ℕ) : Mat2 := !![1, 0; (N : ℤ), 1]

/-- For `j ≤ w`, `polyActW w (matTN_trw N) (X^j) = (X + N)^j`. -/
theorem polyActW_matTN_X_pow_trw (N w j : ℕ) (hj : j ≤ w) :
    polyActW w (matTN_trw N) (X ^ j) = (X + C (N : ℂ)) ^ j := by
  simp only [polyActW, matTN_trw, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  simp [Matrix.of_apply]
  intro h; exact absurd h (by omega)

/-- `(X + N)^(j+1) - X^(j+1) - (j + 1) N X^j` has degree `< j`. -/
theorem remainder_mem_degreeLT_trw (N j : ℕ) :
    (X + C (N : ℂ)) ^ (j + 1) - X ^ (j + 1) - C (((j + 1 : ℕ) : ℂ) * N) * X ^ j ∈ degreeLT ℂ j := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  simp only [coeff_sub, coeff_X_add_C_pow, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge j m with h | h
  · rcases Nat.lt_or_ge (j + 1) m with h2 | h2
    · have a : m ≠ j + 1 := by omega
      have b : m ≠ j := by omega
      simp [Nat.choose_eq_zero_of_lt h2, a, b]
    · have : m = j + 1 := by omega
      subst this; simp
  · have : m = j := by omega
    subst this
    simp [Nat.choose_succ_self_right]
    ring

/-- For `N ≠ 0` and `j < w`, `X^j` lies in the image of `ℂ[X]_{≤ w}` under
`P ↦ P - polyActW w (matTN_trw N) P`. -/
theorem X_pow_mem_map_T_trw (N w : ℕ) (hN : N ≠ 0) :
    ∀ j, j < w → (X : ℂ[X]) ^ j ∈
      (degreeLT ℂ (w + 1)).map (LinearMap.id - polyActW w (matTN_trw N)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    set D := LinearMap.id - polyActW w (matTN_trw N) with hD
    have hQ : (X : ℂ[X]) ^ (j + 1) ∈ degreeLT ℂ (w + 1) := by
      rw [mem_degreeLT, degree_X_pow]; exact_mod_cast (by omega : j + 1 < w + 1)
    have hDQ : D (X ^ (j + 1)) ∈ (degreeLT ℂ (w + 1)).map D := Submodule.mem_map_of_mem hQ
    have hr := remainder_mem_degreeLT_trw N j
    have hle : degreeLT ℂ j ≤ (degreeLT ℂ (w + 1)).map D := by
      rw [degreeLT_eq_span_X_pow, Submodule.span_le]
      intro y hy
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact ih i hi (by omega)
    have hr' := hle hr
    have hDQ_eq : D (X ^ (j + 1)) = X ^ (j + 1) - (X + C (N : ℂ)) ^ (j + 1) := by
      rw [hD, LinearMap.sub_apply, polyActW_matTN_X_pow_trw N w (j + 1) (by omega)]; rfl
    have hc : (((j + 1 : ℕ) : ℂ) * N) ≠ 0 := by
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) this
    have key : (X : ℂ[X]) ^ j = (-(((j + 1 : ℕ) : ℂ) * N)⁻¹) •
        (D (X ^ (j + 1)) + ((X + C (N : ℂ)) ^ (j + 1) - X ^ (j + 1) -
          C (((j + 1 : ℕ) : ℂ) * N) * X ^ j)) := by
      rw [hDQ_eq, smul_eq_C_mul]
      have e : X ^ (j + 1) - (X + C (N : ℂ)) ^ (j + 1) + ((X + C (N : ℂ)) ^ (j + 1) - X ^ (j + 1) -
          C (((j + 1 : ℕ) : ℂ) * N) * X ^ j) = -(C (((j + 1 : ℕ) : ℂ) * N) * X ^ j) := by ring
      rw [e, mul_neg, ← mul_assoc, ← C_mul]
      have h1 : (-(((j + 1 : ℕ) : ℂ) * N)⁻¹) * (((j + 1 : ℕ) : ℂ) * N) = -1 := by
        field_simp
      rw [h1]; simp
    rw [key]
    exact Submodule.smul_mem _ _ (add_mem hDQ hr')

/-- `polyActW w (matLN_trw N) 1 = (NX + 1)^w`. -/
theorem polyActW_matLN_one_trw (N w : ℕ) :
    polyActW w (matLN_trw N) 1 = (C (N : ℂ) * X + 1) ^ w := by
  simp only [polyActW, matLN_trw, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single 0]
  · simp [Matrix.of_apply]
  · intro i _ hi; simp [coeff_one, hi]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- For `w > 0`, `1 - (NX + 1)^w + N^w X^w` has degree `< w`. -/
theorem lowerRemainder_mem_trw (N w : ℕ) (hw : 0 < w) :
    (1 - (C (N : ℂ) * X + 1) ^ w) + C ((N : ℂ) ^ w) * X ^ w ∈ degreeLT ℂ w := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  have e : (C (N : ℂ) * X + 1) ^ w = ((1 + X) ^ w).comp (C (N : ℂ) * X) := by
    simp [add_comm]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, e, comp_C_mul_X_coeff,
    coeff_one_add_X_pow, coeff_one]
  rcases Nat.lt_or_ge w m with h | h
  · have a : m ≠ 0 := by omega
    have b : m ≠ w := by omega
    simp [Nat.choose_eq_zero_of_lt h, a, b]
  · have : m = w := by omega
    subst this
    have a : m ≠ 0 := by omega
    simp [a]

/-- For `N ≠ 0` and `w > 0`, a submodule `S` of `ℂ[X]` that contains
`P - polyActW w (matTN_trw N) P` for every `P ∈ ℂ[X]_{≤ w}`, and contains
`1 - polyActW w (matLN_trw N) 1`, contains `ℂ[X]_{≤ w}`. -/
theorem degreeLT_le_of_gens_trw (N w : ℕ) (hN : N ≠ 0) (hw : 0 < w) (S : Submodule ℂ ℂ[X])
    (hT : ∀ P ∈ degreeLT ℂ (w + 1), P - polyActW w (matTN_trw N) P ∈ S)
    (hL : (1 : ℂ[X]) - polyActW w (matLN_trw N) 1 ∈ S) : degreeLT ℂ (w + 1) ≤ S := by
  have hmap : ∀ k, k < w → (X : ℂ[X]) ^ k ∈ S := by
    intro k hk
    obtain ⟨P, hP, hPk⟩ := Submodule.mem_map.1 (X_pow_mem_map_T_trw N w hN k hk)
    rw [← hPk]
    simpa using hT P hP
  have hlow : degreeLT ℂ w ≤ S := by
    rw [degreeLT_eq_span_X_pow, Submodule.span_le]
    intro y hy
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact hmap i hi
  rw [degreeLT_eq_span_X_pow, Submodule.span_le]
  intro y hy
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  rcases Nat.lt_or_ge i w with h | h
  · exact hmap i h
  · have : i = w := by omega
    subst this
    rw [polyActW_matLN_one_trw] at hL
    have hr := hlow (lowerRemainder_mem_trw N i hw)
    have hN' : ((N : ℂ) ^ i) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN)
    have key : (X : ℂ[X]) ^ i = (((N : ℂ) ^ i)⁻¹) •
        (((1 - (C (N : ℂ) * X + 1) ^ i) + C ((N : ℂ) ^ i) * X ^ i) -
          (1 - (C (N : ℂ) * X + 1) ^ i)) := by
      rw [add_sub_cancel_left, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hN']
      simp
    rw [key]
    exact Submodule.smul_mem _ _ (sub_mem hr hL)

/-- For `P ∈ ℂ[X]_{≤ w}`, `polyActW w (matTN_trw N) P = P(X + N)`. -/
theorem polyActW_matTN_comp_trw (N w : ℕ) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w (matTN_trw N) P = P.comp (X + C (N : ℂ)) := by
  have hd : P.natDegree < w + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · rw [mem_degreeLT] at hP
      exact (natDegree_lt_iff_degree_lt h0).2 hP
  conv_lhs => rw [as_sum_range' P (w + 1) hd]
  conv_rhs => rw [as_sum_range' P (w + 1) hd]
  rw [map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, polyActW_matTN_X_pow_trw N w i hi']
  simp [smul_eq_C_mul]

/-- For `N ≠ 0`, a polynomial with `P(X + N) = P` is the constant `P(0)`. -/
theorem const_of_comp_eq_trw (N : ℕ) (hN : N ≠ 0) (P : ℂ[X]) (h : P.comp (X + C (N : ℂ)) = P) :
    P = C (P.eval 0) := by
  have key : ∀ k : ℕ, P.eval ((k : ℂ) * N) = P.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      have := congrArg (fun q => q.eval ((k : ℂ) * N)) h
      simp only [eval_comp, eval_add, eval_X, eval_C] at this
      rw [← this]
      congr 1
      push_cast; ring
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : ℂ) * N)
  · intro a b hab
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    have := mul_right_cancel₀ this hab
    exact_mod_cast this
  · intro k
    simpa using key k

/-- For `N ≠ 0` and `w > 0`, a polynomial `P ∈ ℂ[X]_{≤ w}` fixed by `polyActW w (matTN_trw N)` and
by `polyActW w (matLN_trw N)` is `0`. -/
theorem fixed_zero_trw (N w : ℕ) (hN : N ≠ 0) (hw : 0 < w) (P : ℂ[X])
    (hP : P ∈ degreeLT ℂ (w + 1)) (h1 : polyActW w (matTN_trw N) P = P)
    (h2 : polyActW w (matLN_trw N) P = P) : P = 0 := by
  rw [polyActW_matTN_comp_trw N w P hP] at h1
  have hc := const_of_comp_eq_trw N hN P h1
  set c := P.eval 0
  rw [hc] at h2
  have hC : (C c : ℂ[X]) = c • (1 : ℂ[X]) := by simp [smul_eq_C_mul]
  rw [hC, map_smul, polyActW_matLN_one_trw] at h2
  have := congrArg (fun q => q.coeff w) h2
  have e : (C (N : ℂ) * X + 1) ^ w = ((1 + X) ^ w).comp (C (N : ℂ) * X) := by
    simp [add_comm]
  simp only [AddMonoidAlgebra.coeff_smul_apply, e, comp_C_mul_X_coeff,
    coeff_one_add_X_pow, coeff_one] at this
  have hw' : w ≠ 0 := by omega
  simp [hw'] at this
  rw [hc]
  rcases this with h | h
  · simp [h]
  · exact absurd h hN

end RamanujanPeterssonGeneral
