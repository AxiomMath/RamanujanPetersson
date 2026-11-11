module

public import RamanujanPetersson.Gamma0.Modular.Level.TraceWZero

/-!
# Matrices with unit determinant mod `N` act bijectively on `(ZMod N)²`

If `det M` is a unit mod `N`, then `x ↦ x · M` is a bijection of `(ZMod N)²` with inverse
`y ↦ y · (M mod N)⁻¹`. It preserves additive orders, and the sum defining `actN N w M Φ y` has the
single term `x = y · (M mod N)⁻¹`.

## Main results

* `rowAct_injective_trw`: `x ↦ x · M` is injective.
* `addOrderOf_rowAct_trw`: `x ↦ x · M` preserves additive orders.
* `actN_apply_of_eq_trw`: `actN N w M Φ y = polyActW w M (Φ z₀)` for the `z₀` with `z₀ · M = y`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

section

variable (N : ℕ) [NeZero N]

/-- `matN N (M * M') = matN N M * matN N M'`. -/
theorem matN_mul_trw (M M' : Mat2) : matN N (M * M') = matN N M * matN N M' := by
  unfold matN
  exact (Int.castRingHom (ZMod N)).mapMatrix.map_mul M M'

/-- `det (M mod N) = det M mod N`. -/
theorem matN_det_trw (M : Mat2) : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
  unfold matN
  exact ((Int.castRingHom (ZMod N)).map_det M).symm

/-- `(x · M) · M' = x · (M M')`. -/
theorem rowAct_mul_trw (x : PVec N) (M M' : Mat2) :
    rowAct N (rowAct N x M) M' = rowAct N x (M * M') := by
  simp [rowAct, matN_mul_trw, Matrix.vecMul_vecMul]

variable {N}

/-- If `det M` is a unit mod `N`, then `(x · M) · (M mod N)⁻¹ = x`. -/
theorem rowAct_cancel_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (x : PVec N) :
    Matrix.vecMul (rowAct N x M) (matN N M)⁻¹ = x := by
  have h : IsUnit (matN N M).det := by rw [matN_det_trw]; exact hM
  rw [rowAct, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h, Matrix.vecMul_one]

/-- If `det M` is a unit mod `N`, then `(y · (M mod N)⁻¹) · M = y`. -/
theorem rowAct_inv_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (y : PVec N) :
    rowAct N (Matrix.vecMul y (matN N M)⁻¹) M = y := by
  have h : IsUnit (matN N M).det := by rw [matN_det_trw]; exact hM
  rw [rowAct, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h, Matrix.vecMul_one]

/-- If `det M` is a unit mod `N`, then `x ↦ x · M` is injective. -/
theorem rowAct_injective_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    Function.Injective (fun x => rowAct N x M) := by
  intro x x' h
  have := congrArg (fun y => Matrix.vecMul y (matN N M)⁻¹) h
  simpa [rowAct_cancel_trw hM] using this

/-- If `det M` is a unit mod `N`, then `x ↦ x · M` preserves additive orders. -/
theorem addOrderOf_rowAct_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (x : PVec N) :
    addOrderOf (rowAct N x M) = addOrderOf x := by
  let f : PVec N →+ PVec N := (Matrix.vecMulLinear (matN N M)).toAddMonoidHom
  have hf : Function.Injective f := rowAct_injective_trw hM
  exact addOrderOf_injective f hf x

/-- If `det M` is a unit mod `N` and `z₀ · M = y`, then `actN N w M Φ y = polyActW w M (Φ z₀)`. -/
theorem actN_apply_of_eq_trw (w : ℕ) {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (Φ : FunN N)
    (z0 y : PVec N) (h : rowAct N z0 M = y) :
    actN N w M Φ y = polyActW w M (Φ z0) := by
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single z0]
  · intro z hz hne
    exfalso
    simp at hz
    exact hne (rowAct_injective_trw hM (hz.trans h.symm))
  · intro hz; simp at hz; exact absurd (by simpa using h) hz
  
end

end RamanujanPeterssonGeneral
