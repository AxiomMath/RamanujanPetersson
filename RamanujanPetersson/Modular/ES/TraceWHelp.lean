module

public import RamanujanPetersson.Modular.ES.Action

/-!
# The subspaces `A = V10 ∩ ker (1 + S)` and `B = V10 ∩ ker (1 + U + U²)`

The period polynomials are `W10 = A ∩ B`. For `P ∈ V10`, `P - P|S ∈ A` and `P - P|U ∈ B`, hence
`P - P|T ∈ A + B`; it follows that every `Xʲ` with `j ≤ 10` lies in `A + B`.

## Main definitions

* `A10`: `V10 ∩ ker (1 + S)`.
* `B10`: `V10 ∩ ker (1 + U + U²)`.

## Main results

* `W10_eq`: `W10 = A10 ⊓ B10`.
* `X_pow_mem_sup`: `Xʲ ∈ A10 ⊔ B10` for `j ≤ 10`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- `1 = [1]` in `ℚ[M₂(ℤ)]`. -/
theorem one_eq_hk : (1 : HeckeAlg) = hk 1 := by
  simp [hk, MonoidAlgebra.one_def]

/-- `polyAct (-M) P = polyAct M P` for `P ∈ V10`. -/
theorem polyAct_neg_apply (M : Mat2) (P : ℂ[X]) (_hP : P ∈ V10) :
    polyAct (-M) P = polyAct M P := by
  rw [polyAct_neg]

/-- `polyAct 1 P = P` for `P ∈ V10`. -/
theorem polyAct_one (P : ℂ[X]) (hP : P ∈ V10) : polyAct 1 P = P := by
  rw [← algAct_hk, ← one_eq_hk, algAct_one P hP]

/-- `S² = -1`. -/
theorem matS_mul_matS : matS * matS = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]

/-- `U³ = -1`. -/
theorem matU_mul_matU_mul_matU : matU * matU * matU = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matU, Matrix.mul_apply, Fin.sum_univ_two]

/-- `US = -T`. -/
theorem matU_mul_matS : matU * matS = -matT := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matU, matS, matT, Matrix.mul_apply, Fin.sum_univ_two]

/-- `polyAct S (polyAct S P) = P` for `P ∈ V10`. -/
theorem polyAct_S_S (P : ℂ[X]) (hP : P ∈ V10) : polyAct matS (polyAct matS P) = P := by
  rw [← polyAct_mul _ _ _ hP, matS_mul_matS, polyAct_neg_apply _ _ hP, polyAct_one _ hP]

/-- `polyAct (U U) P = polyAct U (polyAct U P)` for `P ∈ V10`. -/
theorem polyAct_U_U (P : ℂ[X]) (hP : P ∈ V10) :
    polyAct (matU * matU) P = polyAct matU (polyAct matU P) :=
  polyAct_mul _ _ _ hP

/-- `polyAct U (polyAct U (polyAct U P)) = P` for `P ∈ V10`. -/
theorem polyAct_U_U_U (P : ℂ[X]) (hP : P ∈ V10) :
    polyAct matU (polyAct matU (polyAct matU P)) = P := by
  rw [← polyAct_U_U _ hP, ← polyAct_mul _ _ _ hP, matU_mul_matU_mul_matU, polyAct_neg_apply _ _ hP,
    polyAct_one _ hP]

/-- `algAct (1 + S) P = P + polyAct S P` for `P ∈ V10`. -/
theorem algAct_one_add_S (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (1 + hk matS) P = P + polyAct matS P := by
  rw [algAct_add, LinearMap.add_apply, algAct_one P hP, algAct_hk]

/-- `algAct (1 + U + U²) P = P + polyAct U P + polyAct U² P` for `P ∈ V10`. -/
theorem algAct_one_add_U (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (1 + hk matU + hk (matU * matU)) P =
      P + polyAct matU P + polyAct (matU * matU) P := by
  rw [algAct_add, algAct_add, LinearMap.add_apply, LinearMap.add_apply, algAct_one P hP,
    algAct_hk, algAct_hk]

/-- `A = V10 ∩ ker (1 + S)`. -/
def A10 : Submodule ℂ ℂ[X] := V10 ⊓ LinearMap.ker (algAct (1 + hk matS))

/-- `B = V10 ∩ ker (1 + U + U²)`. -/
def B10 : Submodule ℂ ℂ[X] := V10 ⊓ LinearMap.ker (algAct (1 + hk matU + hk (matU * matU)))

/-- `W10 = A10 ⊓ B10`. -/
theorem W10_eq : W10 = A10 ⊓ B10 := by
  ext P
  simp only [W10, A10, B10, Submodule.mem_inf]
  tauto

/-- For `P ∈ V10`, `P - polyAct S P ∈ A10`. -/
theorem sub_S_mem_A10 (P : ℂ[X]) (hP : P ∈ V10) : P - polyAct matS P ∈ A10 := by
  have h1 : polyAct matS P ∈ V10 := polyAct_mem_V10 _ _
  have h2 : P - polyAct matS P ∈ V10 := V10.sub_mem hP h1
  refine ⟨h2, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, algAct_one_add_S _ h2, map_sub, polyAct_S_S _ hP]
  abel

/-- For `P ∈ V10`, `P - polyAct U P ∈ B10`. -/
theorem sub_U_mem_B10 (P : ℂ[X]) (hP : P ∈ V10) : P - polyAct matU P ∈ B10 := by
  have h1 : polyAct matU P ∈ V10 := polyAct_mem_V10 _ _
  have h2 : P - polyAct matU P ∈ V10 := V10.sub_mem hP h1
  refine ⟨h2, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, algAct_one_add_U _ h2, polyAct_U_U _ h2, map_sub,
    map_sub, polyAct_U_U_U _ hP]
  abel

/-- `polyAct T P = polyAct S (polyAct U P)` for `P ∈ V10`. -/
theorem polyAct_T_eq (P : ℂ[X]) (hP : P ∈ V10) :
    polyAct matT P = polyAct matS (polyAct matU P) := by
  rw [← polyAct_mul _ _ _ hP, matU_mul_matS, polyAct_neg_apply _ _ hP]

/-- For `P ∈ V10`, `P - polyAct T P ∈ A10 ⊔ B10`. -/
theorem sub_T_mem (P : ℂ[X]) (hP : P ∈ V10) : P - polyAct matT P ∈ A10 ⊔ B10 := by
  have h1 : polyAct matU P ∈ V10 := polyAct_mem_V10 _ _
  have : P - polyAct matT P =
      (P - polyAct matU P) + (polyAct matU P - polyAct matS (polyAct matU P)) := by
    rw [polyAct_T_eq _ hP]; abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (sub_U_mem_B10 _ hP))
    (Submodule.mem_sup_left (sub_S_mem_A10 _ h1))

/-- `Xⁱ ∈ V10` for `i ≤ 10`. -/
theorem X_pow_mem_V10 {i : ℕ} (hi : i ≤ 10) : (X : ℂ[X]) ^ i ∈ V10 := by
  rw [V10, mem_degreeLT, degree_X_pow]
  exact_mod_cast Nat.lt_succ_of_le hi

/-- `polyAct T (Xⁱ) = (X + 1)ⁱ` for `i ≤ 10`. -/
theorem polyAct_T_X_pow {i : ℕ} (hi : i ≤ 10) : polyAct matT ((X : ℂ[X]) ^ i) = (X + 1) ^ i := by
  have hi' : i ∈ Finset.range 11 := Finset.mem_range.2 (by omega)
  simp [polyAct, matT, coeff_X_pow, hi']

/-- `polyAct S 1 = X¹⁰`. -/
theorem polyAct_S_one : polyAct matS (1 : ℂ[X]) = X ^ 10 := by
  simp [polyAct, matS, coeff_one, Finset.sum_ite_eq']

/-- `(X + 1)^(j + 1) - X^(j + 1) = ∑_{k < j} ((j + 1) choose k) Xᵏ + (j + 1) Xʲ`. -/
theorem binom_expand (j : ℕ) :
    ((X : ℂ[X]) + 1) ^ (j + 1) - X ^ (j + 1) =
      ∑ k ∈ Finset.range j, ((j + 1).choose k : ℂ) • (X : ℂ[X]) ^ k +
        ((j + 1 : ℕ) : ℂ) • X ^ j := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [Nat.choose_succ_self_right, smul_eq_C_mul, mul_comm]

/-- `Xʲ ∈ A10 ⊔ B10` for `j ≤ 10`. -/
theorem X_pow_mem_sup : ∀ j, j ≤ 10 → (X : ℂ[X]) ^ j ∈ A10 ⊔ B10 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases h10 : j = 10
    · subst h10
      have h1 : (1 : ℂ[X]) ∈ A10 ⊔ B10 := by simpa using ih 0 (by omega) (by omega)
      have h2 : (1 : ℂ[X]) - polyAct matS 1 ∈ A10 ⊔ B10 :=
        Submodule.mem_sup_left (sub_S_mem_A10 1 (by simpa using X_pow_mem_V10 (i := 0) (by omega)))
      rw [polyAct_S_one] at h2
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    · have hD := sub_T_mem (X ^ (j + 1)) (X_pow_mem_V10 (by omega))
      rw [polyAct_T_X_pow (by omega)] at hD
      have hsum : ∑ k ∈ Finset.range j, ((j + 1).choose k : ℂ) • (X : ℂ[X]) ^ k ∈ A10 ⊔ B10 :=
        Submodule.sum_mem _ fun k hk =>
          Submodule.smul_mem _ _
            (ih k (Finset.mem_range.1 hk) (by have := Finset.mem_range.1 hk; omega))
      have hc : ((j + 1 : ℕ) : ℂ) • (X : ℂ[X]) ^ j ∈ A10 ⊔ B10 := by
        have := Submodule.sub_mem _ (Submodule.neg_mem _ hD) hsum
        convert this using 1
        rw [neg_sub, binom_expand j]
        abel
      have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have := Submodule.smul_mem _ (((j + 1 : ℕ) : ℂ)⁻¹) hc
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

end RamanujanPetersson
