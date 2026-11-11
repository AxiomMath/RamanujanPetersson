module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Kronecker product of matrices, reindexed to `Fin (a * b)`

## Main definitions

* `tensorMat`: the Kronecker product of square matrices of sizes `a` and `b`, indexed by
  `Fin (a * b)` via `finProdFinEquiv`.
* `tensorVec`: the tensor product of vectors of lengths `a` and `b`, indexed by `Fin (a * b)`.

## Main results

* `tensorMat_mul`, `tensorMat_one`: `tensorMat` is multiplicative and unital.
* `trace_tensorMat`: `tr (tensorMat A B) = tr A * tr B`.
* `vecMul_tensorMat`: `tensorVec v₁ v₂ ᵥ* tensorMat A B = tensorVec (v₁ ᵥ* A) (v₂ ᵥ* B)`.
-/

@[expose] public section

open Matrix

namespace RamanujanPeterssonGeneral

section

variable {K : Type*} [CommRing K] {a b : ℕ}

/-- The Kronecker product of `A` and `B`, reindexed along `finProdFinEquiv`. -/
def tensorMat (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    Matrix (Fin (a * b)) (Fin (a * b)) K :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B)

/-- The entry of `tensorMat A B` at the indices of `(i, j)` and `(k, l)` is `A i k * B j l`. -/
theorem tensorMat_apply (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i k : Fin a) (j l : Fin b) :
    tensorMat A B (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) = A i k * B j l := by
  simp [tensorMat]

/-- `tensorMat A B * tensorMat A' B' = tensorMat (A * A') (B * B')`. -/
theorem tensorMat_mul (A A' : Matrix (Fin a) (Fin a) K) (B B' : Matrix (Fin b) (Fin b) K) :
    tensorMat A B * tensorMat A' B' = tensorMat (A * A') (B * B') := by
  simp only [tensorMat, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

/-- `tensorMat 1 1 = 1`. -/
theorem tensorMat_one : tensorMat (1 : Matrix (Fin a) (Fin a) K) (1 : Matrix (Fin b) (Fin b) K) = 1 := by
  simp [tensorMat, Matrix.one_kronecker_one]

/-- The trace of `tensorMat A B` is the product of the traces of `A` and `B`. -/
theorem trace_tensorMat (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    (tensorMat A B).trace = A.trace * B.trace := by
  have : (tensorMat A B).trace = (Matrix.kroneckerMap (· * ·) A B).trace := by
    simp only [Matrix.trace, tensorMat, Matrix.reindex_apply, Matrix.diag_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp finProdFinEquiv.symm (fun x => Matrix.kroneckerMap (· * ·) A B x x)
  rw [this, Matrix.trace_kronecker]

/-- Applying a ring homomorphism `ι` entrywise commutes with `tensorMat`. -/
theorem map_tensorMat {L : Type*} [CommRing L] (ι : K →+* L) (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) :
    (tensorMat A B).map ι = tensorMat (A.map ι) (B.map ι) := by
  ext i j
  simp [tensorMat]

/-- If `f` and `g` are continuous matrix-valued maps, so is `x ↦ tensorMat (f x) (g x)`. -/
theorem continuous_tensorMat {X : Type*} [TopologicalSpace X] [TopologicalSpace K] [IsTopologicalRing K]
    {f : X → Matrix (Fin a) (Fin a) K} {g : X → Matrix (Fin b) (Fin b) K}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => tensorMat (f x) (g x) := by
  refine continuous_matrix fun i j => ?_
  have : ∀ x, tensorMat (f x) (g x) i j = f x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      g x (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := fun x => by simp [tensorMat]
  simp only [this]
  exact (hf.matrix_elem _ _).mul (hg.matrix_elem _ _)

/-- The tensor product of two vectors, indexed by `Fin (a * b)` via `finProdFinEquiv`. -/
def tensorVec (v₁ : Fin a → K) (v₂ : Fin b → K) : Fin (a * b) → K :=
  fun k => v₁ (finProdFinEquiv.symm k).1 * v₂ (finProdFinEquiv.symm k).2

/-- The row vector `tensorVec v₁ v₂` times `tensorMat A B` is
`tensorVec (vecMul v₁ A) (vecMul v₂ B)`. -/
theorem vecMul_tensorMat (v₁ : Fin a → K) (v₂ : Fin b → K)
    (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    vecMul (tensorVec v₁ v₂) (tensorMat A B) = tensorVec (vecMul v₁ A) (vecMul v₂ B) := by
  funext k
  obtain ⟨⟨k₁, k₂⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [vecMul, dotProduct, tensorVec, Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply, tensorMat_apply]
  ring

/-- Over a domain, the tensor product of nonzero vectors is nonzero. -/
theorem tensorVec_ne_zero {v₁ : Fin a → K} {v₂ : Fin b → K} [IsDomain K] (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) :
    tensorVec v₁ v₂ ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h₁
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h₂
  intro h
  have := congrFun h (finProdFinEquiv (i, j))
  simp [tensorVec] at this
  tauto

end

end RamanujanPeterssonGeneral
