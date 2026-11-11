module

public import RamanujanPetersson.Nebentypus.ParitySymPow
public import RamanujanPetersson.Gamma0.Geometric.Base.WeightBound

/-!
# The Weil II bound on `H¹_c` of the base curve, in every weight

Let `U_g = Spec F_p[T][1/g]` and let `ρ` be a continuous `ℓ`-adic representation of `π₁(U_g)` that
is `ι`-realizable and pointwise mixed of weights at most `w`. By Weil II, every eigenvalue `z` of
Frobenius on `H¹_c(U_g ⊗ F̄_p, ρ)`, read along `ι`, satisfies `‖z‖ ≤ p^((w+1)/2)`.

## Main results

* `base_weightBound_succ`: the bound above.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
  Stacks.EtaleCohomology

namespace RamanujanPeterssonNebentypus

open RamanujanPeterssonGeneral

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]
  {g : (ZMod p)[X]} [Fact (g ≠ 0)]

/-- If a continuous representation `ρ` of `π₁(U_g)` is `ι`-realizable and pointwise mixed of
weights at most `w`, then every root `z` of the characteristic polynomial of Frobenius on the
compactly supported cohomology `H¹_c(U_g ⊗ F̄_p, ρ)`, mapped by `ι`, has
`‖z‖ ≤ p ^ ((w + 1) / 2)`. -/
theorem base_weightBound_succ
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (j : CompactificationOf (Over.mk (baseHom g)))
    {r : ℕ}
    (ρ : EtaleFundamentalGroup (base g) (basePoint g) →*
      GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ)
    (w : ℕ)
    (hmixed : IsPointwiseMixedOfWeightLE
      (baseHom g) (basePoint g) (p ^ 1) ι (w : ℤ) ρ)
    (hreal : IsIotaRealizable
      (baseHom g) (basePoint g) ι ρ)
    [FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
        (baseSite g) (baseObj g) ℓ (baseHom g) j
        (AlgebraicClosure (ZMod p))
        (LAdicSheaf.representationSheaf
          (baseSite g) (baseObj g) (basePoint g) ρ hρ) 1)]
    (z : ℂ)
    (hz : (LinearMap.charpoly
      (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
        (baseSite g) (baseObj g) ℓ (baseHom g) j
        (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p))
        (LAdicSheaf.representationSheaf
          (baseSite g) (baseObj g) (basePoint g) ρ hρ) 1).hom).map ι
        |>.IsRoot z) :
    ‖z‖ ≤ (p : ℝ) ^ (((w : ℝ) + 1) / 2) := by
  haveI := connectedSpace_base_pullback (g := g)
  obtain ⟨w', hw', hn⟩ :=
    RamanujanPetersson.weilIICurveBound_zero
      (baseSite g) (baseObj g) ℓ (ZMod p) (baseHom g)
      j (AlgebraicClosure (ZMod p)) p 1
      (base_card (p := p)) hℓ (basePoint g)
      ρ hρ ι (w : ℤ) hmixed hreal 1 z hz
  rw [hn]
  have hp : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hexp :
      (w' : ℝ) / 2 ≤ ((w : ℝ) + 1) / 2 := by
    have hw'' : (w' : ℝ) ≤ (w : ℝ) + 1 := by
      exact_mod_cast hw'
    linarith
  simpa only [pow_one] using
    (Real.rpow_le_rpow_of_exponent_le (x := (p : ℝ)) hp hexp)

end RamanujanPeterssonNebentypus
