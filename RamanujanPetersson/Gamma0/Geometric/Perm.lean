module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StrongMixReduction
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacter

/-!
# The permutation representation of `π₁(U_g)` on the fibre of a finite étale cover

For a finite étale `Y → U_g`, the étale fundamental group `π₁(U_g)` acts on the finite fibre of `Y`
at the geometric base point, and the permutation matrices of this action
(`permMatrixRepresentation`) form a continuous `ℓ`-adic representation, because the stabilizers of
the action are open. The trace of a permutation matrix is its number of fixed points, its
eigenvalues are roots of unity, and the all-ones row vector is fixed by it.

## Main results

* `exists_permRep`: a continuous representation `π₁(U_g) → GL_r(ℚ_ℓ)` whose traces count the fixed
  points on the fibre of `Y`, whose eigenvalues have absolute value `1`, and which fixes a nonzero
  row vector when the fibre is nonempty.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]

section Helpers

variable {G F : Type*} [Group G] [MulAction G F] [DecidableEq F] {n : ℕ} (e : Fin n ≃ F)
  (R : Type*) [CommRing R]

/-- For a group `G` acting on a finite set `F` enumerated by `e : Fin n ≃ F`, some positive power
of the permutation matrix `permMatrix e R σ` is the identity. -/
lemma exists_pow_permMatrix_eq_one [Finite F] (σ : G) :
    ∃ m : ℕ, 0 < m ∧ permMatrix e R σ ^ m = 1 := by
  have : Finite (Equiv.Perm F) := inferInstance
  refine ⟨Nat.card (Equiv.Perm F), Nat.card_pos, ?_⟩
  have h : (MulAction.toPerm σ : Equiv.Perm F) ^ Nat.card (Equiv.Perm F) = 1 := pow_card_eq_one'
  have hx : ∀ x : F, σ ^ Nat.card (Equiv.Perm F) • x = x := by
    intro x
    have h' : MulAction.toPermHom G F (σ ^ Nat.card (Equiv.Perm F)) = 1 := by
      rw [map_pow]; exact h
    exact congrArg (fun q : Equiv.Perm F => q x) h'
  have h2 : permMatrix e R (σ ^ Nat.card (Equiv.Perm F)) = 1 := by
    ext i j
    simp [permMatrix, hx, Matrix.one_apply, e.apply_eq_iff_eq]
  have h3 := map_pow (permMatrixRepresentation e R) σ (Nat.card (Equiv.Perm F))
  have h4 := congrArg (fun A : GL (Fin n) R => (A : Matrix (Fin n) (Fin n) R)) h3
  simp only [Units.val_pow_eq_pow_val, permMatrixRepresentation_val, h2] at h4
  exact h4.symm

/-- The trace of the permutation matrix of `σ` is the number of points of `F` fixed by `σ`. -/
lemma trace_permMatrix [Finite F] (σ : G) :
    (permMatrix e R σ).trace = (Nat.card {z : F // σ • z = z} : R) := by
  classical
  haveI := Fintype.ofFinite F
  simp only [Matrix.trace, Matrix.diag, permMatrix, Matrix.of_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext z
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi.symm
  · intro hz
    exact ⟨e.symm z, by simpa using hz.symm, by simp⟩

/-- The all-ones row vector is fixed by every permutation matrix `permMatrix e R σ`. -/
lemma vecMul_permMatrix_ones (σ : G) :
    Matrix.vecMul (fun _ : Fin n => (1 : R)) (permMatrix e R σ) = fun _ => 1 := by
  ext j
  simp only [Matrix.vecMul, dotProduct, one_mul, permMatrix, Matrix.of_apply]
  have : ∀ i, (e i = σ • e j) ↔ i = e.symm (σ • e j) := fun i => by
    rw [Equiv.eq_symm_apply]
  simp [this]

end Helpers

/-- For a finite étale `Y` over `base g` and a prime `ℓ`, there is a continuous homomorphism `π`
from the étale fundamental group of `base g` to `GL (Fin r) ℚ_[ℓ]` such that the trace of `π σ` is
the number of points of the fibre of `Y` at `basePoint g` fixed by `σ`, every complex root of the
characteristic polynomial of `π σ` (under any `ι : ℚ_[ℓ] →+* ℂ`) has norm `1`, and, if the fibre is
nonempty, some nonzero row vector is fixed by every `π σ`. -/
theorem exists_permRep (Y : FiniteEtaleOver (base g)) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (r : ℕ) (π : EtaleFundamentalGroup (base g) (basePoint g) →* GL (Fin r) ℚ_[ℓ]), Continuous π ∧
      (∀ σ, ((π σ : GL (Fin r) ℚ_[ℓ]) : Matrix (Fin r) (Fin r) ℚ_[ℓ]).trace =
        (Nat.card {z : (finiteEtaleFiberFunctor (basePoint g)).obj Y // σ • z = z} : ℚ_[ℓ])) ∧
      (∀ σ (ι : ℚ_[ℓ] →+* ℂ) (z : ℂ),
        (((π σ : GL (Fin r) ℚ_[ℓ]) : Matrix (Fin r) (Fin r) ℚ_[ℓ]).charpoly.map ι).IsRoot z →
          ‖z‖ = 1) ∧
      (Nonempty ((finiteEtaleFiberFunctor (basePoint g)).obj Y) →
        ∃ v : Fin r → ℚ_[ℓ], v ≠ 0 ∧
          ∀ σ, Matrix.vecMul v ((π σ : GL (Fin r) ℚ_[ℓ]) : Matrix (Fin r) (Fin r) ℚ_[ℓ]) = v) := by
  classical
  haveI : Finite ((finiteEtaleFiberFunctor (basePoint g)).obj Y) :=
    forall_finite_finiteEtaleFiberFunctor_obj (basePoint g) Y
  let e : Fin (Nat.card ((finiteEtaleFiberFunctor (basePoint g)).obj Y)) ≃
      (finiteEtaleFiberFunctor (basePoint g)).obj Y := (Finite.equivFin _).symm
  have hlc : ∀ y : (finiteEtaleFiberFunctor (basePoint g)).obj Y,
      IsLocallyConstant fun σ : EtaleFundamentalGroup (base g) (basePoint g) => σ • y := by
    intro y
    rw [IsLocallyConstant.iff_isOpen_fiber]
    exact fun z => TorsorCover.isOpen_setOf_smul_eq (basePoint g) Y y z
  refine ⟨Nat.card ((finiteEtaleFiberFunctor (basePoint g)).obj Y),
    permMatrixRepresentation e ℚ_[ℓ], ?_, ?_, ?_, ?_⟩
  · rw [Units.continuous_iff]
    constructor
    · refine continuous_matrix fun i j => ?_
      have := ((hlc (e j)).comp fun w => if e i = w then (1 : ℚ_[ℓ]) else 0).continuous
      convert this using 1
      ext σ
      simp [permMatrixRepresentation_val, permMatrix]
    · refine continuous_matrix fun i j => ?_
      have := ((hlc (e i)).comp fun w => if e j = w then (1 : ℚ_[ℓ]) else 0).continuous
      have key : ∀ σ : EtaleFundamentalGroup (base g) (basePoint g),
          ((((permMatrixRepresentation e ℚ_[ℓ] σ)⁻¹ : GL _ ℚ_[ℓ]) : Matrix _ _ ℚ_[ℓ]) i j) =
            if e j = σ • e i then 1 else 0 := by
        intro σ
        rw [← map_inv, permMatrixRepresentation_val]
        simp only [permMatrix, Matrix.of_apply]
        have : (e i = σ⁻¹ • e j) ↔ (e j = σ • e i) := by
          constructor
          · intro h; rw [h, smul_inv_smul]
          · intro h; rw [h, inv_smul_smul]
        simp [this]
      convert this using 1
      ext σ
      exact key σ
  · intro σ
    simp only [permMatrixRepresentation_val]
    rw [trace_permMatrix]
  · intro σ ι z hz
    obtain ⟨m, hm, hpow⟩ := exists_pow_permMatrix_eq_one e ℚ_[ℓ] σ
    rw [permMatrixRepresentation_val] at hz
    rw [← Matrix.charpoly_map] at hz
    have hspec := Matrix.mem_spectrum_of_isRoot_charpoly hz
    have hpow' : (permMatrix e ℚ_[ℓ] σ).map ι ^ m = 1 := by
      have := congrArg (fun A : Matrix _ _ ℚ_[ℓ] => A.map ι) hpow
      simpa [← RingHom.mapMatrix_apply, map_pow] using this
    have h1 := spectrum.subset_polynomial_aeval ((permMatrix e ℚ_[ℓ] σ).map ι)
      (Polynomial.X ^ m : Polynomial ℂ) ⟨z, hspec, rfl⟩
    simp only [map_pow, Polynomial.aeval_X, hpow', Polynomial.eval_pow, Polynomial.eval_X] at h1
    have hz1 : z ^ m = 1 := by
      by_contra hne
      rw [spectrum.mem_iff] at h1
      apply h1
      rw [← map_one (algebraMap ℂ (Matrix (Fin (Nat.card ((finiteEtaleFiberFunctor (basePoint g)).obj Y)))
        (Fin (Nat.card ((finiteEtaleFiberFunctor (basePoint g)).obj Y))) ℂ)), ← map_sub]
      exact (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)).map _
    exact Complex.norm_eq_one_of_pow_eq_one hz1 hm.ne'
  · intro hne
    obtain ⟨z⟩ := hne
    refine ⟨fun _ => 1, ?_, fun σ => ?_⟩
    · intro h
      have := congrFun h (e.symm z)
      simp at this
    · rw [permMatrixRepresentation_val]
      exact vecMul_permMatrix_ones e ℚ_[ℓ] σ

end RamanujanPeterssonGeneral
