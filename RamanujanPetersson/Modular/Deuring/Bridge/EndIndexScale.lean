module

public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import RamanujanPetersson.Modular.Deuring.IsoClass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# `endIndex` is invariant under `scaleAB`

A change of variables `φ : W₁ ≅ W₂` over `F` conjugates `End(W₁)` onto `End(W₂)`, carrying
Frobenius to Frobenius (`Hom.frobenius_comp`), hence `ℤ[π₁]` onto `ℤ[π₂]`.

## Main definitions

* `endConj`: for mutually inverse `φ : W₁ → W₂` and `ψ : W₂ → W₁`, the ring isomorphism
  `End(W₁) ≃+* End(W₂)`, `f ↦ φ ∘ f ∘ ψ`.

## Main results

* `endConj_frobenius`: `endConj` carries the Frobenius endomorphism of `W₁` to that of `W₂`.
* `endIndex_scaleAB`: `endIndex (scaleAB u x) = endIndex x` for a nonsingular `x`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

/-- Conjugation by an isomorphism `W₁ ≅ W₂`: for mutually inverse `φ : W₁ → W₂` and `ψ : W₂ → W₁`,
the ring isomorphism `End(W₁) ≃+* End(W₂)`, `f ↦ φ ∘ f ∘ ψ`. -/
def endConj {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Hom W₁ W₂) (ψ : Hom W₂ W₁)
    (h1 : ψ.comp φ = Hom.id W₁) (h2 : φ.comp ψ = Hom.id W₂) : Hom W₁ W₁ ≃+* Hom W₂ W₂ where
  toFun f := φ.comp (f.comp ψ)
  invFun g := ψ.comp (g.comp φ)
  left_inv f := by
    simp only [Hom.comp_assoc]
    rw [← Hom.comp_assoc ψ, h1, Hom.id_comp, Hom.comp_id]
  right_inv g := by
    simp only [Hom.comp_assoc]
    rw [← Hom.comp_assoc φ, h2, Hom.id_comp, Hom.comp_id]
  map_mul' f g := by
    rw [Hom.mul_def, Hom.mul_def]
    simp only [Hom.comp_assoc]
    rw [← Hom.comp_assoc ψ φ, h1, Hom.id_comp]
  map_add' f g := by
    rw [Hom.add_comp, Hom.comp_add]

/-- `endConj φ ψ h1 h2 f = φ ∘ f ∘ ψ`. -/
theorem endConj_apply {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Hom W₁ W₂) (ψ : Hom W₂ W₁)
    (h1 : ψ.comp φ = Hom.id W₁) (h2 : φ.comp ψ = Hom.id W₂) (f : Hom W₁ W₁) :
    endConj φ ψ h1 h2 f = φ.comp (f.comp ψ) := rfl

/-- `endConj φ ψ h1 h2` carries the Frobenius endomorphism of `W₁` to that of `W₂`. -/
theorem endConj_frobenius {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Hom W₁ W₂) (ψ : Hom W₂ W₁)
    (h1 : ψ.comp φ = Hom.id W₁) (h2 : φ.comp ψ = Hom.id W₂) :
    endConj φ ψ h1 h2 (Hom.ofIsogeny (frobeniusIsogeny W₁)) =
      Hom.ofIsogeny (frobeniusIsogeny W₂) := by
  rw [endConj_apply, ← Hom.comp_assoc, ← Hom.frobenius_comp, Hom.comp_assoc, h2, Hom.comp_id]

/-- `endIndex` is invariant under the scaling action: if `2 ≠ 0` and `4a³ + 27b² ≠ 0` for
`x = (a, b)`, then `endIndex (scaleAB u x) = endIndex x`. -/
theorem endIndex_scaleAB {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    (u : Fˣ) (x : F × F) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) :
    endIndex (scaleAB u x) = endIndex x := by
  classical
  have := Fintype.ofFinite F
  have := shortW_isElliptic h2 x.1 x.2 hx
  have := shortW_isElliptic h2 (scaleAB u x).1 (scaleAB u x).2 ((nonsing_scale u x).2 hx)
  set C : WeierstrassCurve.VariableChange F := ⟨u⁻¹, 0, 0, 0⟩ with hC
  have e : C • shortW x.1 x.2 = shortW (scaleAB u x).1 (scaleAB u x).2 := by
    ext <;> simp [hC, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, scaleAB]
  have e' : C⁻¹ • shortW (scaleAB u x).1 (scaleAB u x).2 = shortW x.1 x.2 := by
    rw [← e, inv_smul_smul]
  have hφ1 : (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ e')).comp
      (Hom.ofIsogeny (variableChangeIsogeny C e)) = Hom.id (shortW x.1 x.2).toAffine := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.id_def]
  have hφ2 : (Hom.ofIsogeny (variableChangeIsogeny C e)).comp
      (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ e')) =
        Hom.id (shortW (scaleAB u x).1 (scaleAB u x).2).toAffine := by
    have : (variableChangeIsogeny C e).comp (variableChangeIsogeny C⁻¹ e') =
        TauCeti.Isogeny.id (shortW (scaleAB u x).1 (scaleAB u x).2).toAffine := by
      rw [variableChangeIsogeny_comp]
      convert variableChangeIsogeny_one
        (one_smul _ (shortW (scaleAB u x).1 (scaleAB u x).2).toAffine) using 2
      exact mul_inv_cancel C
    rw [Hom.ofIsogeny_comp_ofIsogeny, this, Hom.id_def]
  have key := index_adjoin_ringEquiv
    (endConj _ _ hφ1 hφ2) (Hom.ofIsogeny (frobeniusIsogeny (shortW x.1 x.2).toAffine))
  rw [endConj_frobenius] at key
  unfold endIndex
  rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic),
    dite_eq_left (inferInstance : (shortW (scaleAB u x).1 (scaleAB u x).2).IsElliptic)]
  exact key

end RamanujanPetersson
