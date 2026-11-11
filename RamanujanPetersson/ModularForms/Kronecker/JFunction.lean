module

public import Mathlib

/-!
# Klein's modular invariant `j = E₄³ / Δ`

`RamanujanPetersson.Kronecker.jFun τ = E₄(τ)³ / Δ(τ)` on the upper half-plane. It is invariant
under `SL(2, ℤ)` (both `E₄³` and `Δ` are modular of weight `12`) and holomorphic (`Δ` has no zeros,
`ModularForm.discriminant_ne_zero`).

## Main definitions

* `jFun`: Klein's modular invariant `j(τ) = E₄(τ)³ / Δ(τ)`.

## Main results

* `jFun_smul`: `j` is `SL(2, ℤ)`-invariant.
* `mdifferentiable_jFun`: `j` is holomorphic on `ℍ`.
-/

@[expose] public noncomputable section

open UpperHalfPlane ModularForm

open scoped Manifold MatrixGroups

namespace RamanujanPetersson.Kronecker

/-- Klein's modular invariant `j(τ) = E₄(τ)³ / Δ(τ)`. -/
def jFun (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

/-- `j` is `SL(2, ℤ)`-invariant. -/
theorem jFun_smul (γ : SL(2, ℤ)) (τ : ℍ) : jFun (γ • τ) = jFun τ := by
  have hγ : (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have e : γ • τ = Matrix.SpecialLinearGroup.mapGL ℝ γ • τ := rfl
  have h4 : E₄ (γ • τ) = (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ) ^ (4 : ℤ) * E₄ τ := by
    rw [e]; exact_mod_cast SlashInvariantForm.slash_action_eqn'' E₄ hγ τ
  have h12 : discriminant (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ) ^ (12 : ℤ) * discriminant τ := by
    rw [e]; exact_mod_cast SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  have hd := denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
  have hΔ := discriminant_ne_zero τ
  unfold jFun
  rw [h4, h12]
  field_simp

/-- `j` is holomorphic on `ℍ`. -/
theorem mdifferentiable_jFun : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jFun := by
  have h4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₄ : ℍ → ℂ) := ModularFormClass.holo E₄
  have h12 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (discriminant : ℍ → ℂ) :=
    CuspFormClass.holo CuspForm.discriminant
  exact (h4.pow 3).div h12 discriminant_ne_zero

end RamanujanPetersson.Kronecker
