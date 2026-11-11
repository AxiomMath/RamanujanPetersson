module

public import RamanujanPetersson.Geometric.Setup
public import RamanujanPetersson.Geometric.WeightBound.Main

/-!
# Weil II on `U` for a unitary representation

Let `ρ : π₁(U) → GL_r(ℚ_ℓ)` be continuous, `ℓ ≠ p`, and `ι : ℚ_ℓ → ℂ` an embedding such that every
eigenvalue of every `ι ρ(Fr_y)` has norm `1`. Then every eigenvalue of the geometric Frobenius on
`H¹_c(U_k̄, ℱ_ρ)`, embedded by `ι`, has norm at most `p^(1/2)`: this is Deligne's bound for curves
(Weil II, 3.2.3) in degree `1` and weight `0`.

## Main results

* `jLine_weightBound_one`: the bound `‖z‖ ≤ p^(1/2)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- For `ℓ ≠ p`, a compactification `j` of `U`, a continuous `ρ : π₁(U) →* GL_r(ℚ_ℓ)` and
`ι : ℚ_ℓ →+* ℂ` such that the roots of `ι(charpoly ρ(Fr_y))` have norm `1` for every closed point
`y`: every root `z` of `ι(charpoly F₁)`, `F₁` the geometric Frobenius on `H¹_c(U_k̄, ℱ_ρ)`,
satisfies `‖z‖ ≤ p^(1/2)`. -/
theorem jLine_weightBound_one (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (j : CompactificationOf (Over.mk (jLineHom p))) {r : ℕ}
    (ρ : EtaleFundamentalGroup (jLine p) (jLineBase p) →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ)
    (hunit : ∀ (y : closedPoints (jLine p)) (z : ℂ),
      (((ρ (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y) : GL (Fin r) ℚ_[ℓ]) :
        Matrix (Fin r) (Fin r) ℚ_[ℓ]).charpoly.map ι).IsRoot z → ‖z‖ = 1)
    [FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jLineObj p) ℓ
          (jLineHom p) j (AlgebraicClosure (ZMod p))
          (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ) 1)] (z : ℂ)
    (hz : (LinearMap.charpoly (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (jLineSite p) (jLineObj p) ℓ
          (jLineHom p) j (AlgebraicClosure (ZMod p)) p 1 (jLine_card p)
          (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ) 1).hom).map ι |>.IsRoot z) :
    ‖z‖ ≤ (p : ℝ) ^ ((1 : ℝ) / 2) :=
  jLine_weightBound_one_aux ℓ hℓ j ρ hρ ι hunit z hz

end RamanujanPetersson
