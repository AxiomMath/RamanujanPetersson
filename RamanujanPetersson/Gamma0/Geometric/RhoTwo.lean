module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.Lisse
public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.Stalk
public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.FibreCharpoly
public import RamanujanPetersson.Geometric.RhoTwo.LinearAlgebra
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseRepresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveSheafBound

/-!
# The rank-two representation of an elliptic curve over `U_g`

For an elliptic curve `C` over `F_p[T][1/g]` and a prime `ℓ ≠ p`, the lisse sheaf `R¹π_! ℤ_ℓ` of
the family `π : E → U_g` gives a continuous representation `ρ : π₁(U_g) → GL₂(ℚ_ℓ)`. At
`t ∈ U_g(F_{p^n})` the characteristic polynomial of `ρ(Frob_t)` is `X² - a_t X + pⁿ`, where `a_t`
is the trace of Frobenius of the fibre `C.map (baseEval t)`.

## Main results

* `exists_rhoTwo_of_curve`: a continuous `ρ : π₁(U_g) → GL₂(ℚ_ℓ)` with characteristic polynomial
  `X² - a_t X + pⁿ` at `baseFrob t` for every `t ∈ U_g(F_{p^n})`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]

/-- For an elliptic curve `C` over `baseRing g` and a prime `ℓ ≠ p`, there is a continuous
homomorphism `ρ` from the étale fundamental group of `base g` to `GL (Fin 2) ℚ_[ℓ]` such that, for
every `n ≥ 1` and `t : BPoint g n`, the characteristic polynomial of `ρ (baseFrob t)` is
`X ^ 2 - a X + p ^ n` with `a = traceFrob (C.map (baseEval t))`. -/
theorem exists_rhoTwo_of_curve (C : WeierstrassCurve (baseRing g)) [C.IsElliptic]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    ∃ ρ : EtaleFundamentalGroup (base g) (basePoint g) →* GL (Fin 2) ℚ_[ℓ], Continuous ρ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint g n,
        ((ρ (baseFrob t) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly =
          Polynomial.X ^ 2 - Polynomial.C (traceFrob (C.map (baseEval t)) : ℚ_[ℓ]) * Polynomial.X +
            Polynomial.C ((p : ℚ_[ℓ]) ^ n) := by
  haveI : Fact (ℓ ≠ p) := ⟨hℓ⟩
  by_cases hne : Nonempty (closedPoints (base g))
  swap
  · exact ⟨1, continuous_const, fun n _ t => (hne ⟨baseClosed t⟩).elim⟩
  obtain ⟨y₀⟩ := hne
  obtain ⟨r, ρ, hρ, φ, ψ, M, h₁, h₂⟩ :=
    LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse ℓ (B := baseSite g) (X := baseObj g)
      (x := basePoint g) (F := rFamSheaf C ℓ) (isLisse_rFamSheaf C ℓ)
  have hcp : ∀ y : closedPoints (base g),
      (ρ (geometricFrobeniusFamily (baseHom g) (basePoint g) y)).val.charpoly =
        (rFibFrob C ℓ y).charpoly := fun y =>
    (charpoly_rationalStalkFrobenius_representationSheaf_eq (baseSite g) (baseObj g) (basePoint g)
      (baseHom g) ρ hρ y).symm.trans
      ((LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny (baseSite g) (baseObj g) ℓ φ ψ M h₁ h₂
        (Stacks.Frobenius.frobeniusPointHom (base g) y.1)).symm.trans
        (charpoly_rationalStalkFrobenius_rFamSheaf C ℓ y))
  obtain rfl : r = 2 := by
    have h := congrArg Polynomial.natDegree (hcp y₀)
    rwa [Matrix.charpoly_natDegree_eq_dim, LinearMap.charpoly_natDegree, finrank_rFibH1,
      Fintype.card_fin] at h
  refine ⟨ρ, hρ, fun n hn t => ?_⟩
  rw [baseFrob, map_pow, Units.val_pow_eq_pow_val,
    charpoly_pow_eq_of_charpoly_eq _ _ (hcp (baseClosed t))]
  exact charpoly_rFibFrob_pow C ℓ hn t

end RamanujanPeterssonGeneral
