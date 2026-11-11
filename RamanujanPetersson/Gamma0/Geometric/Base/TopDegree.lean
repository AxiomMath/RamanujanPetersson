module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import RamanujanPetersson.Gamma0.Geometric.Base.TopDegreeAux
public import RamanujanPetersson.Geometric.WeightBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyCoinvariants

/-!
# `H²_c` has the Frobenius eigenvalue `p` when `ρ` fixes a nonzero linear form

`Stacks.EtaleCohomology.curveCoinvariantsInput` identifies `H²_c(U_k̄, ℱ_ρ)` with the coinvariants
of `ρ` under the geometric fundamental group, Frobenius acting as `p • coinvariantsFrobenius`. A
row vector `v ≠ 0` with `v ᵥ* ρ(σ) = v` for all `σ` gives a nonzero linear form on the coinvariants
fixed by `coinvariantsFrobenius`, so `1` is an eigenvalue of `coinvariantsFrobenius` and `p` one of
the Frobenius on `H²_c`. For a permutation representation of a nonempty set, `v` is the all-ones
vector.

## Main results

* `base_isRoot_charpoly_two`: `p` is a root of the characteristic polynomial of the Frobenius on
  `H²_c(U_g ⊗ F̄_p, ℱ_ρ)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]

/-- Let `ρ : π₁(U_g) → GL_r(ℚ_ℓ)`, `ℓ ≠ p`, be continuous and fix a nonzero row vector `v`
(`v ᵥ* ρ(σ) = v` for all `σ`). Then `p` is a root of the image under `ι : ℚ_ℓ → ℂ` of the
characteristic polynomial of the Frobenius on `H²_c(U_g ⊗ F̄_p, ℱ_ρ)`. -/
theorem base_isRoot_charpoly_two (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (j : CompactificationOf (Over.mk (baseHom g))) {r : ℕ}
    (ρ : EtaleFundamentalGroup (base g) (basePoint g) →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ)
    (v : Fin r → ℚ_[ℓ]) (hv : v ≠ 0)
    (hvρ : ∀ σ, Matrix.vecMul v ((ρ σ : GL (Fin r) ℚ_[ℓ]) : Matrix (Fin r) (Fin r) ℚ_[ℓ]) = v)
    [FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (baseSite g)
      (baseObj g) ℓ (baseHom g) j (AlgebraicClosure (ZMod p))
      (LAdicSheaf.representationSheaf (baseSite g) (baseObj g) (basePoint g) ρ hρ) 2)] :
    (LinearMap.charpoly (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (baseSite g)
      (baseObj g) ℓ (baseHom g) j (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p))
      (LAdicSheaf.representationSheaf (baseSite g) (baseObj g) (basePoint g) ρ hρ) 2).hom).map ι
        |>.IsRoot (p : ℂ) := by
  haveI := connectedSpace_base_pullback (p := p) (g := g)
  obtain ⟨φ, hφ⟩ := AlgebraicGeometry.exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv
    p 1 (base_card (p := p)) (baseHom g) (basePoint g) (AlgebraicClosure (ZMod p))
  obtain ⟨e, he⟩ := curveCoinvariantsInput (baseSite g) (baseObj g) ℓ (ZMod p) (baseHom g) j
    (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p)) hℓ (basePoint g) ρ hρ φ hφ
  have hev := hasEigenvalue_of_fixed_rowVec ρ (etaleFundamentalGroupMap (baseHom g)
    (basePoint g)).toMonoidHom.ker φ v hv hvρ e
    (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (baseSite g) (baseObj g) ℓ (baseHom g)
      j (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p))
      (LAdicSheaf.representationSheaf (baseSite g) (baseObj g) (basePoint g) ρ hρ) 2).hom
    ((p ^ 1 : ℕ) : ℚ_[ℓ]) he
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly] at hev
  simpa using hev.map (f := ι)

end RamanujanPeterssonGeneral
