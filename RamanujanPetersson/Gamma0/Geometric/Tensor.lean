module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic
public import RamanujanPetersson.Gamma0.Geometric.TensorMatrix
public import RamanujanPetersson.Gamma0.Geometric.TensorEigen

/-!
# Tensor product of two matrix representations

The tensor product `ρ₁ ⊗ ρ₂` of two continuous matrix representations of a topological group, given
by the Kronecker product of matrices (`tensorMat`), is a continuous representation. Its trace is
the product of the traces; over `ℂ` its eigenvalues are products of eigenvalues of the factors, so
eigenvalues of absolute value one are preserved; and the tensor product of fixed row vectors is a
fixed row vector.

## Main results

* `exists_tensorRep`: the tensor product representation, with these properties.
-/

@[expose] public section

open Polynomial Matrix

namespace RamanujanPeterssonGeneral

/-- For continuous homomorphisms `ρ₁ : G →* GL (Fin a) K` and `ρ₂ : G →* GL (Fin b) K`, there is a
continuous `ρ : G →* GL (Fin (a * b)) K` such that the trace of `ρ σ` is the product of the traces
of `ρ₁ σ` and `ρ₂ σ`; if, under `ι : K →+* ℂ`, every root of the characteristic polynomials of
`ρ₁ σ` and `ρ₂ σ` has norm `1`, then so does every root of that of `ρ σ`; and nonzero row vectors
fixed by all `ρ₁ σ` and all `ρ₂ σ` give a nonzero row vector fixed by all `ρ σ`. -/
theorem exists_tensorRep {G : Type*} [Group G] [TopologicalSpace G]
    {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {a b : ℕ}
    (ρ₁ : G →* GL (Fin a) K) (ρ₂ : G →* GL (Fin b) K) (h₁ : Continuous ρ₁) (h₂ : Continuous ρ₂) :
    ∃ ρ : G →* GL (Fin (a * b)) K, Continuous ρ ∧
      (∀ σ, ((ρ σ : GL (Fin (a * b)) K) : Matrix (Fin (a * b)) (Fin (a * b)) K).trace =
        ((ρ₁ σ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).trace * ((ρ₂ σ : GL (Fin b) K) : Matrix (Fin b) (Fin b) K).trace) ∧
      (∀ (σ : G) (ι : K →+* ℂ),
        (∀ z, (((ρ₁ σ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).charpoly.map ι).IsRoot z → ‖z‖ = 1) →
        (∀ z, (((ρ₂ σ : GL (Fin b) K) : Matrix (Fin b) (Fin b) K).charpoly.map ι).IsRoot z → ‖z‖ = 1) →
        ∀ z, (((ρ σ : GL (Fin (a * b)) K) : Matrix (Fin (a * b)) (Fin (a * b)) K).charpoly.map ι).IsRoot z → ‖z‖ = 1) ∧
      (∀ (v₁ : Fin a → K) (v₂ : Fin b → K), v₁ ≠ 0 → v₂ ≠ 0 →
        (∀ σ, vecMul v₁ ((ρ₁ σ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = v₁) →
        (∀ σ, vecMul v₂ ((ρ₂ σ : GL (Fin b) K) : Matrix (Fin b) (Fin b) K) = v₂) →
        ∃ v : Fin (a * b) → K, v ≠ 0 ∧ ∀ σ, vecMul v ((ρ σ : GL (Fin (a * b)) K) : Matrix (Fin (a * b)) (Fin (a * b)) K) = v) := by
  let T : GL (Fin a) K → GL (Fin b) K → GL (Fin (a * b)) K := fun g h =>
    ⟨tensorMat (g : Matrix (Fin a) (Fin a) K) h, tensorMat ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)
      ((h⁻¹ : GL (Fin b) K) : Matrix (Fin b) (Fin b) K),
      by rw [tensorMat_mul, Units.mul_inv, Units.mul_inv, tensorMat_one],
      by rw [tensorMat_mul, Units.inv_mul, Units.inv_mul, tensorMat_one]⟩
  have hT : ∀ g h, ((T g h : GL (Fin (a * b)) K) : Matrix (Fin (a * b)) (Fin (a * b)) K) =
      tensorMat (g : Matrix (Fin a) (Fin a) K) h := fun g h => rfl
  let ρ : G →* GL (Fin (a * b)) K :=
    { toFun := fun σ => T (ρ₁ σ) (ρ₂ σ)
      map_one' := by
        refine Units.ext ?_
        rw [hT]; simp [tensorMat_one]
      map_mul' := fun σ τ => by
        refine Units.ext ?_
        rw [Units.val_mul, hT, hT, hT, map_mul, map_mul, Units.val_mul, Units.val_mul, tensorMat_mul] }
  have hρ : ∀ σ, ((ρ σ : GL (Fin (a * b)) K) : Matrix (Fin (a * b)) (Fin (a * b)) K) =
      tensorMat ((ρ₁ σ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) ((ρ₂ σ : GL (Fin b) K) : Matrix (Fin b) (Fin b) K) :=
    fun σ => rfl
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · rw [Units.continuous_iff] at h₁ h₂ ⊢
    refine ⟨?_, ?_⟩
    · exact continuous_tensorMat h₁.1 h₂.1
    · exact continuous_tensorMat h₁.2 h₂.2
  · intro σ
    rw [hρ, trace_tensorMat]
  · intro σ ι h1 h2
    rw [hρ]
    intro z hz
    rw [← Matrix.charpoly_map, map_tensorMat] at hz
    rw [← Matrix.charpoly_map] at h1 h2
    exact norm_root_tensorMat _ _ h1 h2 z hz
  · intro v₁ v₂ hv₁ hv₂ f₁ f₂
    refine ⟨tensorVec v₁ v₂, tensorVec_ne_zero hv₁ hv₂, fun σ => ?_⟩
    rw [hρ, vecMul_tensorMat, f₁, f₂]

end RamanujanPeterssonGeneral
