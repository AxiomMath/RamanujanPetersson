module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeCoset

/-!
# The nebentypus datum of the Hecke coset decomposition

Let `p ∤ N` be prime, `x`, `y` primitive rows modulo `N`, and `U = [[a, b], [0, p/a]]` with
`x · U = y`. Then `liftSL N x · U = σ · U' · liftSL N y` for some `σ ∈ Γ₀(N)` and
`U' = [[a', b'], [0, p/a']]`, and the lower-right entry of `σ` satisfies
`σ₁₁ · (p/a') ≡ 1 (mod N)`. For a form with nebentypus `χ`, the scalar `χ(σ₁₁)` in the slash law of
`σ` is therefore `χ(p/a')⁻¹`.

## Main results

* `exists_coset_an2_with_lowerRight`: the coset decomposition with the congruence for `σ₁₁`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson RamanujanPeterssonGeneral
open CongruenceSubgroup
open scoped MatrixGroups

private theorem rowAct_e1_mul_liftSL_inv (N : ℕ) [NeZero N]
    (y : PVec N) (hy : addOrderOf y = N) :
    rowAct N y (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2) = e1_an2 N := by
  have hrow := rowAct_e1_liftSL_an2 N y hy
  have hmul := rowAct_mul_an2 N (e1_an2 N)
    ((liftSL N y : SL(2, ℤ)) : Mat2)
    (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2)
  rw [hrow] at hmul
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one] at hmul
  calc
    rowAct N y (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2) =
        rowAct N (e1_an2 N) 1 := hmul
    _ = e1_an2 N := by
      simp [rowAct, matN_one_an2, Matrix.vecMul_one]

/-- Let `p ∤ N` be prime, `x`, `y` primitive rows, and `U = [[a, b], [0, p/a]]` with `a ∣ p`,
`b < p/a` and `x · U = y`. Then there are `σ ∈ Γ₀(N)` and `U' = [[a', b'], [0, p/a']]` with
`a' ∣ p`, `b' < p/a'`, `liftSL N x · U = σ · U' · liftSL N y` and `σ₁₁ · (p/a') ≡ 1 (mod N)`. -/
theorem exists_coset_an2_with_lowerRight (N : ℕ) [NeZero N]
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (y x : PVec N) (hy : addOrderOf y = N) (hx : addOrderOf x = N)
    (a b : ℕ) (ha : a ∣ p) (hb : b < p / a)
    (hxM : rowAct N x (upM_an2 a b (p / a)) = y) :
    ∃ (σ : SL(2, ℤ)) (a' b' : ℕ),
      σ ∈ Gamma0 N ∧ a' ∣ p ∧ b' < p / a' ∧
      ((liftSL N x : SL(2, ℤ)) : Mat2) * upM_an2 a b (p / a) =
        (σ : Mat2) * upM_an2 a' b' (p / a') *
          ((liftSL N y : SL(2, ℤ)) : Mat2) ∧
      (((σ 1 1 : ℤ) : ZMod N) * ((p / a' : ℕ) : ZMod N) = 1) := by
  obtain ⟨σ, a', b', hσ, ha', hb', heq⟩ :=
    exists_coset_an2 N p hpN y x hy hx a b ha hb hxM
  refine ⟨σ, a', b', hσ, ha', hb', heq, ?_⟩
  have heq' :
      (((liftSL N x : SL(2, ℤ)) : Mat2) * upM_an2 a b (p / a)) *
          (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2) =
        (σ : Mat2) * upM_an2 a' b' (p / a') := by
    calc
      (((liftSL N x : SL(2, ℤ)) : Mat2) * upM_an2 a b (p / a)) *
          (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2)
          = ((σ : Mat2) * upM_an2 a' b' (p / a') *
              ((liftSL N y : SL(2, ℤ)) : Mat2)) *
              (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2) := by rw [heq]
      _ = (σ : Mat2) * upM_an2 a' b' (p / a') := by
        rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  have hrow : rowAct N (e1_an2 N)
      ((σ : Mat2) * upM_an2 a' b' (p / a')) = e1_an2 N := by
    rw [← heq', ← rowAct_mul_an2, ← rowAct_mul_an2,
      rowAct_e1_liftSL_an2 N x hx, hxM,
      rowAct_e1_mul_liftSL_inv N y hy]
  have h1 := congrFun hrow 1
  have hσ10 : ((σ 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hσ
  have h1' :
      ((σ 1 1 : ℤ) : ZMod N) *
          (((p : ℤ) / (a' : ℤ) : ℤ) : ZMod N) = 1 := by
    simpa [rowAct, e1_an2, matN, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, upM_an2, hσ10] using h1
  rw [← Int.natCast_div p a'] at h1'
  simp only [Int.cast_natCast] at h1'
  simpa using h1'

end RamanujanPeterssonNebentypus
