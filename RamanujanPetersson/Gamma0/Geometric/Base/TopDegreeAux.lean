module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RankinTraceFormula

/-!
# Eigenvalues from a fixed row vector

If `τ : Γ → GL_r(K)` fixes a nonzero row vector `v`, then `w ↦ v · w` descends to a nonzero linear
form on the `H`-coinvariants fixed by `coinvariantsFrobenius`; hence any finite-dimensional space
`W ≃ coinvariants` on which `F` corresponds to `c • coinvariantsFrobenius` has `c` as an
eigenvalue.

## Main results

* `hasEigenvalue_of_fixed_rowVec`: `c` is an eigenvalue of `F`.
-/

@[expose] public noncomputable section

open Stacks.EtaleCohomology Matrix

namespace RamanujanPeterssonGeneral

/-- Let `τ : Γ → GL_r(K)` fix a nonzero row vector `v`, let `H ⊴ Γ`, and let `e` identify a
finite-dimensional space `W` with the `H`-coinvariants of `τ`. If `F : W → W` satisfies
`e (F w) = c • coinvariantsFrobenius H τ φ (e w)` for all `w`, then `c` is an eigenvalue of `F`. -/
theorem hasEigenvalue_of_fixed_rowVec {K : Type*} [Field K] {Γ : Type*} [Group Γ] {r : ℕ}
    (τ : Γ →* GL (Fin r) K) (H : Subgroup Γ) [H.Normal] (φ : Γ) (v : Fin r → K) (hv : v ≠ 0)
    (hvτ : ∀ σ, Matrix.vecMul v ((τ σ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) = v)
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : W ≃ₗ[K] Representation.Coinvariants
      ((matrixRepresentation τ).comp H.subtype : Representation K H (Fin r → K)))
    (F : W →ₗ[K] W) (c : K)
    (hF : ∀ w, e (F w) = c • coinvariantsFrobenius H τ φ (e w)) :
    Module.End.HasEigenvalue F c := by
  let ρH : Representation K H (Fin r → K) := (matrixRepresentation τ).comp H.subtype
  let f0 : (Fin r → K) →ₗ[K] K :=
    { toFun := fun w => v ⬝ᵥ w
      map_add' := fun a b => dotProduct_add _ _ _
      map_smul' := fun a b => by simp [dotProduct_smul] }
  have hf0 : ∀ (σ : Γ) w, f0 (matrixRepresentation τ σ w) = f0 w := by
    intro σ w
    change v ⬝ᵥ (((τ σ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) *ᵥ w) = v ⬝ᵥ w
    rw [Matrix.dotProduct_mulVec, hvτ]
  let lc : Representation.Coinvariants ρH →ₗ[K] K :=
    Representation.Coinvariants.lift ρH f0 fun h => LinearMap.ext fun w => hf0 (h : Γ) w
  have hlc : ∀ w, lc (Representation.Coinvariants.mk ρH w) = v ⬝ᵥ w := fun w => rfl
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hne : lc ≠ 0 := by
    intro h
    have := hlc (Pi.single i 1)
    rw [h] at this
    simp at this
    exact hi this.symm
  have hTl : ∀ x, lc (coinvariantsFrobenius H τ φ x) = lc x := by
    intro x
    obtain ⟨w, rfl⟩ := Representation.Coinvariants.mk_surjective ρH x
    change lc (Representation.Coinvariants.mk ρH (matrixRepresentation τ φ w)) = _
    rw [hlc, hlc]
    exact hf0 φ w
  let L : W →ₗ[K] K := (lc : _ →ₗ[K] K) ∘ₗ e.toLinearMap
  have hL : L ≠ 0 := by
    intro h
    apply hne
    refine LinearMap.ext fun x => ?_
    have := LinearMap.congr_fun h (e.symm x)
    simpa [L] using this
  have hLF : ∀ w, L ((F - c • (LinearMap.id : W →ₗ[K] W) : W →ₗ[K] W) w) = 0 := by
    intro w
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hF, hTl, smul_eq_mul]
    simp
  have hns : ¬ Function.Surjective (F - c • (LinearMap.id : W →ₗ[K] W) : W →ₗ[K] W) := by
    intro hs
    apply hL
    ext w
    obtain ⟨u, rfl⟩ := hs w
    simpa using hLF u
  have hni : ¬ Function.Injective (F - c • (LinearMap.id : W →ₗ[K] W) : W →ₗ[K] W) := fun h =>
    hns (LinearMap.injective_iff_surjective.1 h)
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨x, hx, hx0⟩ := hni
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, hx0⟩
  rw [Module.End.mem_eigenspace_iff]
  have : F x - c • x = 0 := by simpa using hx
  exact sub_eq_zero.1 this

end RamanujanPeterssonGeneral
