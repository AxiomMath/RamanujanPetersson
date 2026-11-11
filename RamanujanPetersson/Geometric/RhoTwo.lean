module

public import RamanujanPetersson.Geometric.RhoTwo.Lisse
public import RamanujanPetersson.Geometric.RhoTwo.Stalk
public import RamanujanPetersson.Geometric.RhoTwo.FibreCharpoly
public import RamanujanPetersson.Geometric.RhoTwo.LinearAlgebra
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseRepresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveSheafBound

/-!
# The rank-two representation `R¹π_* ℚ_ℓ` of the `j`-line family

Let `π : E = projOf (jFamCurve p) → U` for the Weierstrass curve
`jFamCurve p = [T - 1728, 0, 0, -36 (T-1728)³, -(T-1728)⁵]` over `jLineRing p`, whose discriminant
`T² (T-1728)⁹` is a unit; `π` is proper and smooth of relative dimension one. The sheaf `R¹π_! ℤ_ℓ`
is lisse (Stacks, Tag 0GLI), so it comes from a continuous representation `ρ : π₁(U) → GL₂(ℚ_ℓ)`.
The stalk Frobenius at a closed point `y` is the Frobenius on `H¹(E_ȳ)`, whose characteristic
polynomial is `X² - aX + q`, where `q = #κ(y)` and `E_y = projOf (ofJ j_y)`: for a curve, `H⁰ = 1`,
`H² = q`, the trace formula holds, `dim H¹ = 2`, and Poincaré duality gives `det = q`.

## Main results

* `exists_rhoTwo`: a continuous `ρ : π₁(U) →* GL₂(ℚ_ℓ)` with
  `charpoly ρ(Frob_t) = X² - a(ofJ t) X + p^N` for every `t ∈ U(F_{p^N})`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- For `p ≥ 5` and a prime `ℓ ≠ p`, there is a continuous homomorphism `ρ : π₁(U) →* GL₂(ℚ_ℓ)`
such that for every `N ≥ 1` and `t ∈ U(F_{p^N})`,
`charpoly ρ(jLineFrob t) = X² - traceFrob (ofJ t) X + p^N`. -/
theorem exists_rhoTwo (hp5 : 5 ≤ p) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    ∃ ρ : EtaleFundamentalGroup (jLine p) (jLineBase p) →* GL (Fin 2) ℚ_[ℓ], Continuous ρ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ t : JPoint (p := p) N,
        ((ρ (jLineFrob t) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly =
          Polynomial.X ^ 2 - C (traceFrob (WeierstrassCurve.ofJ t.1) : ℚ_[ℓ]) * Polynomial.X + C ((p : ℚ_[ℓ]) ^ N) := by
  haveI : Fact (ℓ ≠ p) := ⟨hℓ⟩
  by_cases hne : Nonempty (closedPoints (jLine p))
  swap
  · exact ⟨1, continuous_const, fun N _ t => (hne ⟨jLineClosed t⟩).elim⟩
  obtain ⟨y₀⟩ := hne
  obtain ⟨r, ρ, hρ, φ, ψ, M, h₁, h₂⟩ :=
    LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse ℓ (B := jLineSite p) (X := jLineObj p)
      (x := jLineBase p) (F := jFamSheaf p ℓ) (isLisse_jFamSheaf p ℓ)
  have hcp : ∀ y : closedPoints (jLine p),
      (ρ (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y)).val.charpoly =
        (jFibFrob ℓ y).charpoly := fun y =>
    (charpoly_rationalStalkFrobenius_representationSheaf_eq (jLineSite p) (jLineObj p) (jLineBase p)
      (jLineHom p) ρ hρ y).symm.trans
      ((LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny (jLineSite p) (jLineObj p) ℓ φ ψ M h₁ h₂
        (Stacks.Frobenius.frobeniusPointHom (jLine p) y.1)).symm.trans
        (charpoly_rationalStalkFrobenius_jFamSheaf ℓ y))
  obtain rfl : r = 2 := by
    have h := congrArg Polynomial.natDegree (hcp y₀)
    rwa [Matrix.charpoly_natDegree_eq_dim, LinearMap.charpoly_natDegree, finrank_jFibH1,
      Fintype.card_fin] at h
  refine ⟨ρ, hρ, fun N hN t => ?_⟩
  rw [jLineFrob, map_pow, Units.val_pow_eq_pow_val,
    charpoly_pow_eq_of_charpoly_eq _ _ (hcp (jLineClosed t))]
  exact charpoly_jFibFrob_pow ℓ hN t

end RamanujanPetersson
