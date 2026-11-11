module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeCoset

/-!
# Additivity of `algActF`, and preimages under `x ↦ x · M`

The action `algActF N w ξ` of `ξ ∈ ℚ[M₂(ℤ)]` on function families is additive in `ξ` and sends a
basis element `[M]` to `actF N w M`. On row vectors mod `N`, `x ↦ x · M` is a bijection when
`det M` is a unit mod `N`, and `x` has additive order `N` whenever `x · M` does.

## Main results

* `algActF_sum_hk_an2`: a finite sum `∑ i ∈ s, [g i]` acts as `∑ i ∈ s, actF N w (g i)`.
* `exists_unique_row_an2`: if `det M` is a unit mod `N`, every `y` has exactly one preimage under
  `x ↦ x · M`.
* `addOrderOf_of_rowAct_an2`: if `x · M = y` and `addOrderOf y = N`, then `addOrderOf x = N`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson
open scoped MatrixGroups

/-- If the support of `ξ` is contained in the finite set `s`, then
`algActF N w ξ Ψ y z = ∑ M ∈ s, ξ.coeff M * actF N w M Ψ y z`. -/
theorem algActF_eq_sum_of_subset_an2 (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg)
    (Ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) (s : Finset Mat2) (hs : ξ.coeff.support ⊆ s) :
    algActF N w ξ Ψ y z = ∑ M ∈ s, (ξ.coeff M : ℂ) * actF N w M Ψ y z := by
  unfold algActF
  refine Finset.sum_subset hs fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]
  simp

/-- `algActF` is additive in the algebra element:
`algActF N w (ξ + η) Ψ y z = algActF N w ξ Ψ y z + algActF N w η Ψ y z`. -/
theorem algActF_add_an2 (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec N → ℂ → ℂ)
    (y : PVec N) (z : ℂ) :
    algActF N w (ξ + η) Ψ y z = algActF N w ξ Ψ y z + algActF N w η Ψ y z := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [algActF_eq_sum_of_subset_an2 _ _ _ _ _ _ _ hs,
    algActF_eq_sum_of_subset_an2 N w ξ Ψ y z (ξ.coeff.support ∪ η.coeff.support)
      Finset.subset_union_left,
    algActF_eq_sum_of_subset_an2 N w η Ψ y z (ξ.coeff.support ∪ η.coeff.support)
      Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add]
  simp [add_mul]

/-- The zero element of `ℚ[M₂(ℤ)]` acts as `0`: `algActF N w 0 Ψ y z = 0`. -/
theorem algActF_zero_an2 (N : ℕ) [NeZero N] (w : ℕ) (Ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w 0 Ψ y z = 0 := by
  simp [algActF]

/-- The basis element `[M] = hk M` acts as `actF N w M`. -/
theorem algActF_hk_an2 (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Ψ : PVec N → ℂ → ℂ) (y : PVec N)
    (z : ℂ) : algActF N w (hk M) Ψ y z = actF N w M Ψ y z := by
  have : hk M = MonoidAlgebra.single M (1 : ℚ) := by
    simp [hk, MonoidAlgebra.of_apply]
  rw [this]
  unfold algActF
  rw [MonoidAlgebra.coeff_single]
  rw [Finsupp.support_single_ne_zero _ one_ne_zero]
  simp

/-- A finite sum of basis elements acts termwise:
`algActF N w (∑ i ∈ s, hk (g i)) Ψ y z = ∑ i ∈ s, actF N w (g i) Ψ y z`. -/
theorem algActF_sum_hk_an2 {ι : Type*} (N : ℕ) [NeZero N] (w : ℕ) (s : Finset ι) (g : ι → Mat2)
    (Ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w (∑ i ∈ s, hk (g i)) Ψ y z = ∑ i ∈ s, actF N w (g i) Ψ y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algActF_zero_an2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, algActF_add_an2, ih, algActF_hk_an2]

/-- If `det M` is a unit mod `N`, then every `y` has exactly one preimage `x` under `x ↦ x · M`
(mod `N`). -/
theorem exists_unique_row_an2 (N : ℕ) [NeZero N] (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (y : PVec N) :
    ∃ x : PVec N, rowAct N x M = y ∧ ∀ x' : PVec N, rowAct N x' M = y → x' = x := by
  have hdet : IsUnit (matN N M).det := by
    have : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
      simp only [matN]
      have := (Int.castRingHom (ZMod N)).map_det M
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [this]; exact hM
  refine ⟨Matrix.vecMul y (matN N M)⁻¹, ?_, ?_⟩
  · simp only [rowAct, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  · intro x' hx'
    simp only [rowAct] at hx'
    rw [← hx', Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]

/-- If `x · M = y` (mod `N`) and `y` has additive order `N`, then `x` has additive order `N`. -/
theorem addOrderOf_of_rowAct_an2 (N : ℕ) [NeZero N] (M : Mat2) (x y : PVec N)
    (hy : addOrderOf y = N) (hxy : rowAct N x M = y) : addOrderOf x = N := by
  let f : PVec N →+ PVec N :=
    { toFun := fun x => rowAct N x M
      map_zero' := by simp [rowAct]
      map_add' := fun a b => by simp [rowAct, Matrix.add_vecMul] }
  have h1 : addOrderOf x ∣ N := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    funext i
    simp
  have h2 : N ∣ addOrderOf x := by
    have e : f x = y := hxy
    have : addOrderOf (f x) ∣ addOrderOf x :=
      addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
    rw [e, hy] at this
    exact this
  exact Nat.dvd_antisymm h1 h2

end RamanujanPeterssonGeneral
