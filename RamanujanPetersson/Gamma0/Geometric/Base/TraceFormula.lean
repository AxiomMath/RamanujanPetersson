module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import RamanujanPetersson.Geometric.TraceFormulaClosed

/-!
# The trace formula on `U_g` over `F_{p^n}`, closed-point form

For a continuous `ℓ`-adic representation `ρ` of `π₁(U_g)` (`ℓ ≠ p`) and `n ≥ 1`, the sum over the
closed points `y` of `U_g` of degree `d ∣ n` of `d · tr ρ(Fr_y)^(n/d)` equals
`∑_{i=0}^{2} (-1)^i tr(Frobⁿ | H^i_c(U_g ⊗ F̄_p, ℱ_ρ))` (the Grothendieck–Lefschetz trace formula).

## Main results

* `base_traceFormula_closed`: the trace formula in closed-point form.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]

/-- The Grothendieck–Lefschetz trace formula on `U_g`: for a continuous `ρ : π₁(U_g) → GL_r(ℚ_ℓ)`,
`ℓ ≠ p`, and `n ≥ 1`, the sum over the closed points `y` of degree `d ∣ n` of
`d · tr (ρ(Fr_y)^(n/d))` is `∑_{i=0}^{2} (-1)^i tr(Frobⁿ | H^i_c(U_g ⊗ F̄_p, ℱ_ρ))`. -/
theorem base_traceFormula_closed (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (j : CompactificationOf (Over.mk (baseHom g))) {r : ℕ}
    (ρ : EtaleFundamentalGroup (base g) (basePoint g) →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
    (n : ℕ) (hn : 1 ≤ n) :
    ∑ᶠ (y : closedPoints (base g)) (_ : residueDegree (baseHom g) y.1 ∣ n),
        (residueDegree (baseHom g) y.1 : ℚ_[ℓ]) *
          (((ρ (geometricFrobeniusFamily (baseHom g) (basePoint g) y) : GL (Fin r) ℚ_[ℓ]) :
            Matrix (Fin r) (Fin r) ℚ_[ℓ]) ^ (n / residueDegree (baseHom g) y.1)).trace =
      ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
        LinearMap.trace ℚ_[ℓ] _ ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
          (baseSite g) (baseObj g) ℓ (baseHom g) j (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p))
          (LAdicSheaf.representationSheaf (baseSite g) (baseObj g) (basePoint g) ρ hρ)
            (i : ℤ)).hom ^ n) := by
  have : IsAlgClosed (AlgebraicClosure (ZMod p)) := AlgebraicClosure.isAlgClosed _
  have hconn : ConnectedSpace (baseObj g).1 := connectedSpace_base g
  have key := fun (F : SmallEtale.LAdicSheaf (baseSite g) (baseObj g) ℓ) htr N hN =>
    LAdicSheaf.finsum_trace_pow_eq_of_traceFormula (baseSite g) (baseObj g) ℓ (baseHom g) j
      (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p)) (by exact F) htr N hN
  have := key (LAdicSheaf.representationSheaf (baseSite g) (baseObj g) (basePoint g) ρ hρ)
    (fun k' _ _ _ _ _ _ _ _ q' hcard' => ?_) n (by omega)
  · have h3 := LAdicSheaf.finsum_trace_pow_eq_sum_range_three (baseSite g) (baseObj g) ℓ
      (baseHom g) j (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p))
      (by exact LAdicSheaf.representationSheaf (baseSite g) (baseObj g) (basePoint g) ρ hρ) n
    refine Eq.trans ?_ (this.trans h3)
    refine finsum_congr fun y => finsum_congr fun _ => ?_
    rw [trace_rationalStalkFrobenius_representationSheaf_pow (baseSite g) (baseObj g)
      (basePoint g) (baseHom g) ρ hρ y]
  · have hac : IsAlgClosure k' (AlgebraicClosure (ZMod p)) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ZMod p) k'⟩
    exact (LAdicSheaf.traceFormula (baseSite g) (fieldExtensionScheme (baseSite g) (baseObj g) (baseHom g) k') ℓ
      _ _ (AlgebraicClosure (ZMod p)) p q' hcard' hℓ _).2.2

end RamanujanPeterssonGeneral
