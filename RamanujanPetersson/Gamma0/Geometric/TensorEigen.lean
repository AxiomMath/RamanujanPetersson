module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import RamanujanPetersson.Gamma0.Geometric.TensorMatrix

/-!
# Eigenvalues of a product of commuting endomorphisms

If `P` and `Q` are commuting endomorphisms of a finite-dimensional complex vector space and `z` is
an eigenvalue of `P * Q`, then `z = l m` for the eigenvalues `l`, `m` of `P` and `Q` on a common
eigenvector. Hence every eigenvalue of a Kronecker product `tensorMat A B` is a product of an
eigenvalue of `A` and an eigenvalue of `B`.

## Main results

* `exists_joint_eigenvector`: an eigenvalue of `P * Q` is `l m` for a common eigenvector of `P` and
  `Q`.
* `norm_root_tensorMat`: if all eigenvalues of `A` and `B` have absolute value `1`, so do those of
  `tensorMat A B`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open Module End Matrix Polynomial

/-- If `P` and `Q` are commuting endomorphisms of a finite-dimensional complex vector space and `z`
is an eigenvalue of `P * Q`, there are `l`, `m` and `w ≠ 0` with `P w = l • w`, `Q w = m • w` and
`l * m = z`. -/
theorem exists_joint_eigenvector {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (P Q : Module.End ℂ E) (h : Commute P Q) (z : ℂ) (hz : (P * Q).HasEigenvalue z) :
    ∃ (l m : ℂ) (w : E), w ≠ 0 ∧ P w = l • w ∧ Q w = m • w ∧ l * m = z := by
  set F := (P * Q).maxGenEigenspace z with hF
  have hPF : ∀ x ∈ F, P x ∈ F := fun x hx =>
    Module.End.mapsTo_maxGenEigenspace_of_comm ((Commute.refl P).mul_left h.symm) z hx
  have hQF : ∀ x ∈ F, Q x ∈ F := fun x hx =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (h.mul_left (Commute.refl Q)) z hx
  obtain ⟨x0, hx0⟩ := hz.exists_hasEigenvector
  have hx0F : x0 ∈ F := by
    rw [hF, Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simpa [sub_eq_zero] using (Module.End.mem_eigenspace_iff.1 hx0.1)⟩
  haveI : Nontrivial F := ⟨⟨⟨x0, hx0F⟩, 0, fun h' => hx0.2 (congrArg Subtype.val h')⟩⟩
  obtain ⟨m, hm⟩ := Module.End.exists_eigenvalue (Q.restrict hQF)
  obtain ⟨u, hu⟩ := hm.exists_hasEigenvector
  set G : Submodule ℂ E := F ⊓ Module.End.eigenspace Q m with hG
  have huG : (u : E) ∈ G := by
    refine ⟨u.2, ?_⟩
    have := hu.apply_eq_smul
    simpa [Module.End.mem_eigenspace_iff, Subtype.ext_iff] using this
  have hu0 : (u : E) ≠ 0 := fun h' => hu.2 (Subtype.ext h')
  haveI : Nontrivial G := ⟨⟨⟨u, huG⟩, 0, fun h' => hu0 (congrArg Subtype.val h')⟩⟩
  have hPG : ∀ x ∈ G, P x ∈ G := by
    intro x hx
    refine ⟨hPF x hx.1, ?_⟩
    have := SetLike.mem_coe.1 hx.2
    show P x ∈ Q.eigenspace m
    rw [Module.End.mem_eigenspace_iff] at this ⊢
    rw [← Module.End.mul_apply, ← h.eq, Module.End.mul_apply, this, map_smul]
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (P.restrict hPG)
  obtain ⟨w, hw⟩ := hl.exists_hasEigenvector
  have hwP : P w = l • (w : E) := by
    have := hw.apply_eq_smul
    simpa [Subtype.ext_iff] using this
  have hwQ : Q w = m • (w : E) := by
    have := SetLike.mem_coe.1 w.2.2
    rwa [Module.End.mem_eigenspace_iff] at this
  have hw0 : (w : E) ≠ 0 := fun h' => hw.2 (Subtype.ext h')
  refine ⟨l, m, w, hw0, hwP, hwQ, ?_⟩
  have hwF : (w : E) ∈ F := w.2.1
  rw [Module.End.mem_maxGenEigenspace] at hwF
  obtain ⟨k, hk⟩ := hwF
  have hev : (P * Q - z • 1).HasEigenvector (l * m - z) (w : E) := by
    refine ⟨?_, hw0⟩
    rw [Module.End.mem_eigenspace_iff]
    simp [Module.End.mul_apply, hwQ, hwP, sub_smul, mul_smul, smul_comm l m]
  have := hev.pow_apply k
  rw [hk] at this
  have h2 : (l * m - z) ^ k = 0 := by
    by_contra hne
    exact hw0 ((smul_eq_zero.1 this.symm).resolve_left hne)
  exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h2).1


/-- A root `z` of the characteristic polynomial of a complex square matrix `M` has an eigenvector:
`M *ᵥ v = z • v` for some `v ≠ 0`. -/
theorem exists_eigenvector_of_isRoot {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (z : ℂ)
    (h : M.charpoly.IsRoot z) : ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  have h1 : z ∈ spectrum ℂ (Matrix.toLinAlgEquiv' M) := by
    rw [AlgEquiv.spectrum_eq]; exact Matrix.mem_spectrum_iff_isRoot_charpoly.2 h
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2 h1).exists_hasEigenvector
  refine ⟨v, hv.2, ?_⟩
  simpa using hv.apply_eq_smul

/-- If `M *ᵥ v = z • v` for some `v ≠ 0`, then `z` is a root of the characteristic polynomial of
the complex square matrix `M`. -/
theorem isRoot_of_exists_eigenvector {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (z : ℂ)
    (v : n → ℂ) (hv : v ≠ 0) (h : M *ᵥ v = z • v) : M.charpoly.IsRoot z := by
  refine Matrix.mem_spectrum_iff_isRoot_charpoly.1 ?_
  rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := n))]
  refine Module.End.hasEigenvalue_iff_mem_spectrum.1 (Module.End.hasEigenvalue_of_hasEigenvector
    (x := v) ⟨?_, hv⟩)
  rw [Module.End.mem_eigenspace_iff]
  simpa using h

/-- If every root of the characteristic polynomials of the complex matrices `A` and `B` has norm
`1`, then so does every root of the characteristic polynomial of `tensorMat A B`. -/
theorem norm_root_tensorMat {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ)
    (hA : ∀ z, A.charpoly.IsRoot z → ‖z‖ = 1) (hB : ∀ z, B.charpoly.IsRoot z → ‖z‖ = 1) :
    ∀ z, (tensorMat A B).charpoly.IsRoot z → ‖z‖ = 1 := by
  intro z hz
  rw [tensorMat, Matrix.charpoly_reindex] at hz
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_isRoot _ z hz
  set MP : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := Matrix.kroneckerMap (· * ·) A 1 with hMP
  set MQ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := Matrix.kroneckerMap (· * ·) 1 B with hMQ
  have hPQ : MP * MQ = Matrix.kroneckerMap (· * ·) A B := by
    rw [hMP, hMQ, ← Matrix.mul_kronecker_mul]; simp
  have hQP : MQ * MP = Matrix.kroneckerMap (· * ·) A B := by
    rw [hMP, hMQ, ← Matrix.mul_kronecker_mul]; simp
  have hcomm : Commute (Matrix.toLin' MP : Module.End ℂ (Fin a × Fin b → ℂ)) (Matrix.toLin' MQ) := by
    show _ * _ = _ * _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hPQ, hQP]
  have heig : Module.End.HasEigenvalue (Matrix.toLin' MP * Matrix.toLin' MQ : Module.End ℂ (Fin a × Fin b → ℂ)) z := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hPQ]
    simpa using hv
  obtain ⟨l, m, w, hw0, hwP, hwQ, hlm⟩ := exists_joint_eigenvector _ _ hcomm z heig
  rw [Matrix.toLin'_apply] at hwP hwQ
  obtain ⟨⟨i0, j0⟩, hij⟩ : ∃ x, w x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw0 (funext hcon)
  have hl : ‖l‖ = 1 := by
    refine hA l (isRoot_of_exists_eigenvector A l (fun i => w (i, j0)) ?_ ?_)
    · intro h0; exact hij (by simpa using congrFun h0 i0)
    · funext i
      have := congrFun hwP (i, j0)
      simpa [hMP, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply] using this
  have hm : ‖m‖ = 1 := by
    refine hB m (isRoot_of_exists_eigenvector B m (fun j => w (i0, j)) ?_ ?_)
    · intro h0; exact hij (by simpa using congrFun h0 j0)
    · funext j
      have := congrFun hwQ (i0, j)
      simpa [hMQ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply] using this
  rw [← hlm, norm_mul, hl, hm, one_mul]

end RamanujanPeterssonGeneral
