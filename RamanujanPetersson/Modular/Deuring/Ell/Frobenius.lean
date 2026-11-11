module

public import RamanujanPetersson.Modular.Deuring.Ell.Defs

/-!
# The Frobenius is rational

For a finite field `F` of odd order `q` and `a, b ∈ F`, the `q`-power Frobenius on the points of
`y² = x³ + ax + b` over an extension `K` of `F` is the rational map
`(x, y) ↦ (x^q, y (x³ + ax + b)^((q-1)/2))`.

## Main results

* `Ell.isRationalHom_frobPt`: the `q`-power Frobenius is a rational homomorphism.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Ell

open Polynomial

section FiniteField

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
  (K : Type*) [Field K] [DecidableEq K] [Algebra F K]

omit [DecidableEq F] in
private lemma some_congr {W : WeierstrassCurve K} [DecidableEq K] {x₁ y₁ x₂ y₂ : K}
    (e1 : x₁ = x₂) (e2 : y₁ = y₂) (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = .some x₂ y₂ h₂ := by
  subst e1 e2; rfl

/-- For `q = #F` odd, the `q`-power Frobenius on `E(K)` is rational: `u = X^q`, `v = z = 1`,
`w = (X³ + aX + b)^((q-1)/2)`. -/
theorem isRationalHom_frobPt (hq : Odd (Fintype.card F)) (a b : F) :
    IsRationalHom (frobPt F K a b) := by
  right
  refine ⟨X ^ Fintype.card F, 1,
    (X ^ 3 + C (algebraMap F K a) * X + C (algebraMap F K b)) ^ ((Fintype.card F - 1) / 2), 1,
    isCoprime_one_right, isCoprime_one_right, one_ne_zero, one_ne_zero, ?_⟩
  intro x y h
  refine ⟨fun h0 => by simp at h0, fun _ => ⟨by simp, ?_⟩⟩
  have hmap := WeierstrassCurve.Affine.Point.map_some (FiniteField.frobeniusAlgHom F K) h
  have hx : FiniteField.frobeniusAlgHom F K x = x ^ Fintype.card F := by
    simp [FiniteField.coe_frobeniusAlgHom]
  have hy : FiniteField.frobeniusAlgHom F K y =
      y * (x ^ 3 + algebraMap F K a * x + algebraMap F K b) ^ ((Fintype.card F - 1) / 2) := by
    have heq := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
    simp [shortW, WeierstrassCurve.baseChange, WeierstrassCurve.map] at heq
    have hqm : Fintype.card F = 2 * ((Fintype.card F - 1) / 2) + 1 := by
      obtain ⟨n, hn⟩ := hq; omega
    simp only [FiniteField.coe_frobeniusAlgHom]
    conv_lhs => rw [hqm, pow_succ, pow_mul, heq]
    ring
  have hmap' := WeierstrassCurve.Affine.Point.map_some (FiniteField.frobeniusAlgHom F K) h
  have key : ∀ x' y' : K, x' = FiniteField.frobeniusAlgHom F K x →
      y' = FiniteField.frobeniusAlgHom F K y →
      ∃ h', frobPt F K a b (.some x y h) = .some x' y' h' := by
    rintro _ _ rfl rfl
    exact ⟨_, hmap'⟩
  refine key _ _ ?_ ?_
  · rw [hx]; simp
  · rw [hy]; simp

end FiniteField

end RamanujanPetersson.Ell
