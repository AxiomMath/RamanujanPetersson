module

public import RamanujanPetersson.Geometric.WeightBound.CurveBound
public import RamanujanPetersson.Geometric.WeightBound.Connected

/-!
# The weight bound on `H¹_c` of the `j`-line

For a continuous `ρ : π₁(U) → GL_r(ℚ_ℓ)`, `ℓ ≠ p`, whose Frobenius eigenvalues all have norm `1`
under `ι : ℚ_ℓ → ℂ`, every eigenvalue of the geometric Frobenius on `H¹_c(U_k̄, ℱ_ρ)` has norm at
most `p^(1/2)` under `ι`. The representation `ρ` is pointwise `ι`-mixed of weight `≤ 0`, and it is
`ι`-realizable with the contragredient representation as witness, so Deligne's bound for curves
applies in degree `1`.

## Main results

* `jLine_weightBound_one_aux`: the bound `‖z‖ ≤ p^(1/2)`.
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
theorem jLine_weightBound_one_aux (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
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
    ‖z‖ ≤ (p : ℝ) ^ ((1 : ℝ) / 2) := by
  have hmixed : IsPointwiseMixedOfWeightLE (jLineHom p) (jLineBase p) (p ^ 1) ι 0 ρ :=
    fun y z hz => ⟨0, le_rfl, by rw [hunit y z hz]; simp⟩
  have hreal : IsIotaRealizable (jLineHom p) (jLineBase p) ι ρ := by
    refine ⟨r, Stacks.EtaleCohomology.contragredient ρ, continuous_contragredient hρ, fun y n => ?_⟩
    set P := ((ρ (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y) : GL (Fin r) ℚ_[ℓ]) :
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
  haveI := connectedSpace_jLine_pullback p
  obtain ⟨w', hw', hn⟩ := weilIICurveBound_zero (jLineSite p) (jLineObj p) ℓ (ZMod p) (jLineHom p)
    j (AlgebraicClosure (ZMod p)) p 1 (jLine_card p) hℓ (jLineBase p) ρ hρ ι 0 hmixed hreal 1 z hz
  rw [hn]
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have : (w' : ℝ) / 2 ≤ (1 : ℝ) / 2 := by
    have : (w' : ℝ) ≤ 1 := by exact_mod_cast (by omega : w' ≤ 1)
    linarith
  simpa using Real.rpow_le_rpow_of_exponent_le (by simpa using hp) this

end RamanujanPetersson
