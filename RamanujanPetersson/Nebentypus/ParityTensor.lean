module

public import RamanujanPetersson.Gamma0.Geometric.Tensor

/-!
# The tensor product of a representation with a unitary one

If every eigenvalue of `A` has absolute value `r` and every eigenvalue of `B` absolute value `1`,
then every eigenvalue of the Kronecker product `tensorMat A B` has absolute value `r`. For
continuous matrix representations `ρ₁`, `ρ₂` of a topological group, the representation
`σ ↦ tensorMat (ρ₁ σ) (ρ₂ σ)` is continuous, has this property at every `σ`, and fixes a nonzero
vector when `ρ₁` and `ρ₂` do.

## Main results

* `norm_root_tensorMat_right_unit`: the eigenvalue statement for `tensorMat A B`.
* `exists_tensorRep_right_unit`: the tensor product representation and its properties.
-/

@[expose] public noncomputable section

open Polynomial Matrix

namespace RamanujanPeterssonNebentypus

open RamanujanPeterssonGeneral

/-- If every root of the characteristic polynomial of `A` has norm `r` and every root of that of
`B` has norm `1`, then every root of the characteristic polynomial of `tensorMat A B` has norm
`r`. -/
theorem norm_root_tensorMat_right_unit
    {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ)
    (r : ℝ)
    (hA : ∀ z, A.charpoly.IsRoot z → ‖z‖ = r)
    (hB : ∀ z, B.charpoly.IsRoot z → ‖z‖ = 1) :
    ∀ z, (tensorMat A B).charpoly.IsRoot z → ‖z‖ = r := by
  intro z hz
  rw [tensorMat, Matrix.charpoly_reindex] at hz
  obtain ⟨v, hv0, hv⟩ :=
    exists_eigenvector_of_isRoot _ z hz
  set MP : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
    Matrix.kroneckerMap (· * ·) A 1 with hMP
  set MQ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
    Matrix.kroneckerMap (· * ·) 1 B with hMQ
  have hPQ :
      MP * MQ = Matrix.kroneckerMap (· * ·) A B := by
    rw [hMP, hMQ, ← Matrix.mul_kronecker_mul]
    simp
  have hQP :
      MQ * MP = Matrix.kroneckerMap (· * ·) A B := by
    rw [hMP, hMQ, ← Matrix.mul_kronecker_mul]
    simp
  have hcomm :
      Commute
        (Matrix.toLin' MP :
          Module.End ℂ (Fin a × Fin b → ℂ))
        (Matrix.toLin' MQ) := by
    show _ * _ = _ * _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hPQ, hQP]
  have heig :
      Module.End.HasEigenvalue
        (Matrix.toLin' MP * Matrix.toLin' MQ :
          Module.End ℂ (Fin a × Fin b → ℂ)) z := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff, Module.End.mul_eq_comp,
      ← Matrix.toLin'_mul, hPQ]
    simpa using hv
  obtain ⟨l, m, u, hu0, huP, huQ, hlm⟩ :=
    exists_joint_eigenvector _ _ hcomm z heig
  rw [Matrix.toLin'_apply] at huP huQ
  obtain ⟨⟨i0, j0⟩, hij⟩ : ∃ x, u x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu0 (funext hcon)
  have hl : ‖l‖ = r := by
    refine hA l
      (isRoot_of_exists_eigenvector A l
        (fun i => u (i, j0)) ?_ ?_)
    · intro h0
      exact hij (by simpa using congrFun h0 i0)
    · funext i
      have h := congrFun huP (i, j0)
      simpa [hMP, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.one_apply] using h
  have hm : ‖m‖ = 1 := by
    refine hB m
      (isRoot_of_exists_eigenvector B m
        (fun j => u (i0, j)) ?_ ?_)
    · intro h0
      exact hij (by simpa using congrFun h0 j0)
    · funext j
      have h := congrFun huQ (i0, j)
      simpa [hMQ, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.one_apply] using h
  rw [← hlm, norm_mul, hl, hm, mul_one]

/-- For continuous `ρ₁ : G →* GL_a(K)` and `ρ₂ : G →* GL_b(K)`, there is a continuous
`ρ : G →* GL_{ab}(K)` with `ρ σ = tensorMat (ρ₁ σ) (ρ₂ σ)` such that: for every `ι : K →+* ℂ`, if
the eigenvalues of `ρ₁ σ` (read along `ι`) have norm `r` and those of `ρ₂ σ` have norm `1`, then
those of `ρ σ` have norm `r`; and if `ρ₁` and `ρ₂` fix nonzero vectors `v₁` and `v₂`, then `ρ`
fixes a nonzero vector. -/
theorem exists_tensorRep_right_unit
    {G : Type*} [Group G] [TopologicalSpace G]
    {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {a b : ℕ}
    (ρ₁ : G →* GL (Fin a) K)
    (ρ₂ : G →* GL (Fin b) K)
    (h₁ : Continuous ρ₁) (h₂ : Continuous ρ₂) :
    ∃ ρ : G →* GL (Fin (a * b)) K,
      Continuous ρ ∧
      (∀ σ,
        ((ρ σ : GL (Fin (a * b)) K) :
          Matrix (Fin (a * b)) (Fin (a * b)) K) =
        tensorMat
          ((ρ₁ σ : GL (Fin a) K) :
            Matrix (Fin a) (Fin a) K)
          ((ρ₂ σ : GL (Fin b) K) :
            Matrix (Fin b) (Fin b) K)) ∧
      (∀ (σ : G) (ι : K →+* ℂ) (r : ℝ),
        (∀ z,
          (((ρ₁ σ : GL (Fin a) K) :
            Matrix (Fin a) (Fin a) K).charpoly.map ι).IsRoot z →
          ‖z‖ = r) →
        (∀ z,
          (((ρ₂ σ : GL (Fin b) K) :
            Matrix (Fin b) (Fin b) K).charpoly.map ι).IsRoot z →
          ‖z‖ = 1) →
        ∀ z,
          (((ρ σ : GL (Fin (a * b)) K) :
            Matrix (Fin (a * b)) (Fin (a * b)) K).charpoly.map ι).IsRoot z →
          ‖z‖ = r) ∧
      (∀ (v₁ : Fin a → K) (v₂ : Fin b → K),
        v₁ ≠ 0 → v₂ ≠ 0 →
        (∀ σ, Matrix.vecMul v₁
          ((ρ₁ σ : GL (Fin a) K) :
            Matrix (Fin a) (Fin a) K) = v₁) →
        (∀ σ, Matrix.vecMul v₂
          ((ρ₂ σ : GL (Fin b) K) :
            Matrix (Fin b) (Fin b) K) = v₂) →
        ∃ v : Fin (a * b) → K, v ≠ 0 ∧
          ∀ σ, Matrix.vecMul v
            ((ρ σ : GL (Fin (a * b)) K) :
              Matrix (Fin (a * b)) (Fin (a * b)) K) = v) := by
  let T : GL (Fin a) K → GL (Fin b) K →
      GL (Fin (a * b)) K := fun g h =>
    ⟨tensorMat
        (g : Matrix (Fin a) (Fin a) K)
        (h : Matrix (Fin b) (Fin b) K),
      tensorMat
        ((g⁻¹ : GL (Fin a) K) :
          Matrix (Fin a) (Fin a) K)
        ((h⁻¹ : GL (Fin b) K) :
          Matrix (Fin b) (Fin b) K),
      by
        rw [tensorMat_mul, Units.mul_inv, Units.mul_inv,
          tensorMat_one],
      by
        rw [tensorMat_mul, Units.inv_mul, Units.inv_mul,
          tensorMat_one]⟩
  have hT : ∀ g h,
      ((T g h : GL (Fin (a * b)) K) :
        Matrix (Fin (a * b)) (Fin (a * b)) K) =
      tensorMat
        (g : Matrix (Fin a) (Fin a) K)
        (h : Matrix (Fin b) (Fin b) K) :=
    fun _ _ => rfl
  let ρ : G →* GL (Fin (a * b)) K :=
    { toFun := fun σ => T (ρ₁ σ) (ρ₂ σ)
      map_one' := by
        refine Units.ext ?_
        rw [hT]
        simp [tensorMat_one]
      map_mul' := fun σ τ => by
        refine Units.ext ?_
        rw [Units.val_mul, hT, hT, hT, map_mul, map_mul,
          Units.val_mul, Units.val_mul, tensorMat_mul] }
  have hρ : ∀ σ,
      ((ρ σ : GL (Fin (a * b)) K) :
        Matrix (Fin (a * b)) (Fin (a * b)) K) =
      tensorMat
        ((ρ₁ σ : GL (Fin a) K) :
          Matrix (Fin a) (Fin a) K)
        ((ρ₂ σ : GL (Fin b) K) :
          Matrix (Fin b) (Fin b) K) :=
    fun _ => rfl
  refine ⟨ρ, ?_, hρ, ?_, ?_⟩
  · rw [Units.continuous_iff] at h₁ h₂ ⊢
    exact ⟨continuous_tensorMat h₁.1 h₂.1,
      continuous_tensorMat h₁.2 h₂.2⟩
  · intro σ ι r hA hB z hz
    rw [hρ, ← Matrix.charpoly_map, map_tensorMat] at hz
    rw [← Matrix.charpoly_map] at hA hB
    exact norm_root_tensorMat_right_unit _ _ r hA hB z hz
  · intro v₁ v₂ hv₁ hv₂ hfix₁ hfix₂
    refine ⟨tensorVec v₁ v₂, tensorVec_ne_zero hv₁ hv₂,
      fun σ => ?_⟩
    rw [hρ, vecMul_tensorMat, hfix₁, hfix₂]

end RamanujanPeterssonNebentypus
