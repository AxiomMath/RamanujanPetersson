module

public import RamanujanPetersson.Geometric.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicLFunction

/-!
# The trace formula over `F_{p^N}` in closed-point form

For a prime `ℓ ≠ p`, a compactification of `U → Spec F_p` and a continuous representation
`ρ : π₁(U) → GL_r(ℚ_ℓ)`, the Grothendieck–Lefschetz trace formula over `F_{p^N}` states that
`∑_{y closed, deg y ∣ N} deg y · tr(ρ(Fr_y)^(N/deg y))` equals
`∑_{i < 3} (-1)ⁱ tr(Fᵢ^N | Hⁱ_c(U_k̄, ℱ_ρ))`, where `ℱ_ρ` is the lisse sheaf of `ρ` and `Fᵢ` is the
geometric Frobenius.

## Main results

* `jLine_traceFormula_closed`: the trace formula.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- For `ℓ ≠ p`, a compactification `j` of `U → Spec F_p`, a continuous `ρ : π₁(U) →* GL_r(ℚ_ℓ)`
and `N ≥ 1`: `∑_{y closed, deg y ∣ N} deg y · tr(ρ(Fr_y)^(N/deg y))` equals
`∑_{i < 3} (-1)ⁱ tr(Fᵢ^N | Hⁱ_c(U_k̄, ℱ_ρ))`. -/
theorem jLine_traceFormula_closed (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (j : CompactificationOf (Over.mk (jLineHom p))) {r : ℕ}
    (ρ : EtaleFundamentalGroup (jLine p) (jLineBase p) →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ᶠ (y : closedPoints (jLine p)) (_ : residueDegree (jLineHom p) y.1 ∣ N),
        (residueDegree (jLineHom p) y.1 : ℚ_[ℓ]) *
          (((ρ (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y) : GL (Fin r) ℚ_[ℓ]) :
            Matrix (Fin r) (Fin r) ℚ_[ℓ]) ^ (N / residueDegree (jLineHom p) y.1)).trace =
      ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
        LinearMap.trace ℚ_[ℓ] _ ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (jLineSite p) (jLineObj p) ℓ
          (jLineHom p) j (AlgebraicClosure (ZMod p)) p 1 (jLine_card p)
          (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ) (i : ℤ)).hom ^ N) := by
  have : IsAlgClosed (AlgebraicClosure (ZMod p)) := AlgebraicClosure.isAlgClosed _
  have hconn : ConnectedSpace (jLineObj p).1 := connectedSpace_jLine p
  have key := fun (F : SmallEtale.LAdicSheaf (jLineSite p) (jLineObj p) ℓ) htr N hN =>
    LAdicSheaf.finsum_trace_pow_eq_of_traceFormula (jLineSite p) (jLineObj p) ℓ (jLineHom p) j
      (AlgebraicClosure (ZMod p)) p 1 (jLine_card p) (by exact F) htr N hN
  have := key (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ)
    (fun k' _ _ _ _ _ _ _ _ q' hcard' => ?_) N (by omega)
  · have h3 := LAdicSheaf.finsum_trace_pow_eq_sum_range_three (jLineSite p) (jLineObj p) ℓ
      (jLineHom p) j (AlgebraicClosure (ZMod p)) p 1 (jLine_card p)
      (by exact LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ) N
    refine Eq.trans ?_ (this.trans h3)
    refine finsum_congr fun y => finsum_congr fun _ => ?_
    rw [trace_rationalStalkFrobenius_representationSheaf_pow (jLineSite p) (jLineObj p)
      (jLineBase p) (jLineHom p) ρ hρ y]
  · have hac : IsAlgClosure k' (AlgebraicClosure (ZMod p)) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ZMod p) k'⟩
    exact (LAdicSheaf.traceFormula (jLineSite p) (fieldExtensionScheme (jLineSite p) (jLineObj p) (jLineHom p) k') ℓ
      _ _ (AlgebraicClosure (ZMod p)) p q' hcard' hℓ _).2.2

end RamanujanPetersson
