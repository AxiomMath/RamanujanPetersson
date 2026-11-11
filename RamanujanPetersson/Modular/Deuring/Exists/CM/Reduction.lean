module

public import RamanujanPetersson.EllipticCurve.Reduction.RationalHom
public import RamanujanPetersson.EllipticCurve.Reduction.AlgClosed

/-!
# Reducing a rational endomorphism and its quadratic relation

Let `K` be algebraically closed, `v` a valuation on `K` with valuation ring `A`, and `E / K` a
curve with a model `C • E = E₁ ⊗ K` over `A` whose reduction is nonsingular. A rational
endomorphism `β` of `E(K)` with `β² - aβ + b = 0` on points reduces to a rational endomorphism `ν`
of the reduced curve over the residue field of `A`, with `ν² - aν + b = 0` on points.

## Main results

* `CM.exists_reduced_rationalHom`: the reduction of a rational endomorphism satisfying
  `β² - aβ + b = 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

/-- Let `K` be algebraically closed, `v` a valuation on `K`, and `C • E = E₁ ⊗ K` for a curve `E₁`
over the valuation ring of `v` whose reduction has nonzero discriminant. If a rational endomorphism
`β` of `E(K)` satisfies `β (β P) - a β P + b P = 0` for all `P`, then some elliptic curve `W` over
the residue field has a rational endomorphism `ν` with `ν (ν P) - a ν P + b P = 0` for all `P`. -/
theorem exists_reduced_rationalHom {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)] (E : WeierstrassCurve K)
    (E₁ : WeierstrassCurve v.valuationSubring) (C : VariableChange K)
    (hC : C • E = E₁.map v.valuationSubring.subtype)
    (hΔ : (E₁.map (residue v.valuationSubring)).Δ ≠ 0)
    {β : E.toAffine.Point →+ E.toAffine.Point} (hβ : IsRationalHom β) (a b : ℤ)
    (hrel : ∀ P, β (β P) - a • β P + b • P = 0) :
    ∃ (W : WeierstrassCurve (ResidueField v.valuationSubring)) (_ : W.IsElliptic)
      (ν : W.toAffine.Point →+ W.toAffine.Point),
      IsRationalHom ν ∧ ∀ P, ν (ν P) - a • ν P + b • P = 0 := by
  classical
  have hC' : C • E = E₁⁄K := hC.trans (by ext <;> rfl)
  have hint : WeierstrassCurve.IsIntegral v.valuationSubring (C • E) := ⟨⟨E₁, hC'⟩⟩
  have hmodel : integralModel v.valuationSubring (C • E) = E₁ :=
    WeierstrassCurve.map_injective (Subtype.val_injective)
      ((baseChange_integralModel_eq v.valuationSubring (C • E)).trans hC')
  have : (integralModel v.valuationSubring (C • E)).IsElliptic := by
    rw [hmodel]
    refine ⟨?_⟩
    rw [WeierstrassCurve.map_Δ] at hΔ
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hΔ
  let ι := Point.addEquivVariableChange E C
  let μ : (C • E).toAffine.Point →+ (C • E).toAffine.Point :=
    (ι.symm.toAddMonoidHom.comp β).comp ι.toAddMonoidHom
  have hμ : IsRationalHom μ :=
    (isRationalHom_addEquivVariableChange E C).comp
      (hβ.comp (isRationalHom_addEquivVariableChange_symm E C))
  have hμrel : ∀ P, μ (μ P) - a • μ P + b • P = 0 := by
    intro P
    have h := congrArg ι.symm (hrel (ι P))
    simp only [map_add, map_sub, map_zsmul, map_zero, AddEquiv.symm_apply_apply] at h
    simpa [μ] using h
  have := ValuationSubring.isAlgClosed_residueField' v.valuationSubring
  obtain ⟨ν, hν, hcomm⟩ := hμ.exists_reduction v
  refine ⟨_, inferInstance, ν, hν, fun Q => ?_⟩
  obtain ⟨P, rfl⟩ := Point.reductionHom_surjective v (W := (C • E).toAffine) Q
  have e : ν (ν (Point.reductionHom v P)) - a • ν (Point.reductionHom v P) +
      b • Point.reductionHom v P = Point.reductionHom v (μ (μ P) - a • μ P + b • P) := by
    rw [map_add, map_sub, map_zsmul, map_zsmul, hcomm, hcomm]
  rw [e, hμrel, map_zero]

end RamanujanPetersson.CM
