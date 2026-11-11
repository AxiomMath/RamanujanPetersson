module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import RamanujanPetersson.Geometric.WeightBound.Main

/-!
# Weil II on `U_g` for a unitary representation (weights of `H¹_c` are `≤ 1`)

If every Frobenius eigenvalue of a continuous `ℓ`-adic representation `ρ` of `π₁(U_g)` at every
closed point has absolute value `1` (after `ι : ℚ_ℓ → ℂ`), then every eigenvalue of the Frobenius
on `H¹_c(U_g ⊗ F̄_p, ℱ_ρ)` has absolute value at most `p^(1/2)`. This is Deligne's Weil II bound
(`RamanujanPetersson.weilIICurveBound_zero`) for the geometrically connected curve `U_g`.

## Main results

* `base_weightBound_one`: the bound `‖z‖ ≤ p^(1/2)` for the Frobenius eigenvalues on `H¹_c`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]

/-- Let `ρ : π₁(U_g) → GL_r(ℚ_ℓ)`, `ℓ ≠ p`, be continuous, with all eigenvalues of every `ρ(Fr_y)`
of absolute value `1` under `ι : ℚ_ℓ → ℂ`. Then every root `z` of the image under `ι` of the
characteristic polynomial of the Frobenius on `H¹_c(U_g ⊗ F̄_p, ℱ_ρ)` has `‖z‖ ≤ p^(1/2)`. -/
theorem base_weightBound_one (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (j : CompactificationOf (Over.mk (baseHom g))) {r : ℕ}
    (ρ : EtaleFundamentalGroup (base g) (basePoint g) →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ)
    (hunit : ∀ (y : closedPoints (base g)) (z : ℂ),
      (((ρ (geometricFrobeniusFamily (baseHom g) (basePoint g) y) : GL (Fin r) ℚ_[ℓ]) :
        Matrix (Fin r) (Fin r) ℚ_[ℓ]).charpoly.map ι).IsRoot z → ‖z‖ = 1)
    [FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (baseSite g)
      (baseObj g) ℓ (baseHom g) j (AlgebraicClosure (ZMod p))
      (LAdicSheaf.representationSheaf (baseSite g) (baseObj g) (basePoint g) ρ hρ) 1)] (z : ℂ)
    (hz : (LinearMap.charpoly (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (baseSite g)
      (baseObj g) ℓ (baseHom g) j (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p))
      (LAdicSheaf.representationSheaf (baseSite g) (baseObj g) (basePoint g) ρ hρ) 1).hom).map ι
        |>.IsRoot z) :
    ‖z‖ ≤ (p : ℝ) ^ ((1 : ℝ) / 2) := by
  have hmixed : IsPointwiseMixedOfWeightLE (baseHom g) (basePoint g) (p ^ 1) ι 0 ρ :=
    fun y z hz => ⟨0, le_rfl, by rw [hunit y z hz]; simp⟩
  have hreal : IsIotaRealizable (baseHom g) (basePoint g) ι ρ := by
    refine ⟨r, Stacks.EtaleCohomology.contragredient ρ, continuous_contragredient hρ, fun y n => ?_⟩
    set P := ((ρ (geometricFrobeniusFamily (baseHom g) (basePoint g) y) : GL (Fin r) ℚ_[ℓ]) :
      Matrix (Fin r) (Fin r) ℚ_[ℓ]).charpoly
    rw [charpoly_contragredient, ← Polynomial.coeff_map, Polynomial.map_mul, ← dualCharpoly_map]
    have hmonic : (P.map ι).Monic := (Matrix.charpoly_monic _).map ι
    have hsplit : ((P.map ι).roots.map fun a => Polynomial.X - Polynomial.C a).prod = P.map ι :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
        IsAlgClosed.card_roots_eq_natDegree
    have hconj := map_conj_prod_mul_dualCharpoly (P.map ι).roots fun z hz =>
      hunit y z ((Polynomial.mem_roots hmonic.ne_zero).1 hz)
    rw [hsplit] at hconj
    have hc := congrArg (fun Q => Q.coeff n) hconj
    simp only [Polynomial.coeff_map] at hc
    obtain ⟨c, hc'⟩ := Complex.conj_eq_iff_real.1 hc
    exact ⟨c, hc'.symm⟩
  haveI := connectedSpace_base_pullback (g := g)
  obtain ⟨w', hw', hn⟩ := RamanujanPetersson.weilIICurveBound_zero (baseSite g) (baseObj g) ℓ (ZMod p) (baseHom g)
    j (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p)) hℓ (basePoint g) ρ hρ ι 0 hmixed hreal 1 z hz
  rw [hn]
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have : (w' : ℝ) / 2 ≤ (1 : ℝ) / 2 := by
    have : (w' : ℝ) ≤ 1 := by exact_mod_cast (by omega : w' ≤ 1)
    linarith
  simpa using Real.rpow_le_rpow_of_exponent_le (by simpa using hp) this

end RamanujanPeterssonGeneral
