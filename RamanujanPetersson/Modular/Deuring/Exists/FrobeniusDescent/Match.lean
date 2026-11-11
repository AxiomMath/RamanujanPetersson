module

public import RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange

/-!
# The relative Frobenius of an `F_q`-curve is the base-changed `q`-Frobenius

## Main results

* `match_frobenius`: for `W₁` over `F` with `#F = pⁿ`, the `n`-fold relative Frobenius of `W₁ ⊗ κ`
  is the base change to `κ` of the `#F`-power Frobenius of `W₁`.
-/

@[expose] public section

namespace RamanujanPetersson.PB

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
  WeierstrassCurve.Affine.CoordinateRing

variable {F κ : Type*} [Field F] [Finite F] [Field κ] [Algebra F κ] (p : ℕ) [ExpChar κ p]

/-- For a curve `W₁` over a finite field `F` with `#F = pⁿ`, the `n`-fold relative Frobenius of
`W₁ ⊗ κ`, followed by the identity change of variables, is the base change to `κ` of the `#F`-power
Frobenius of `W₁`. -/
theorem match_frobenius (n : ℕ) (hq : Nat.card F = p ^ n) (W₁ : WeierstrassCurve F)
    (h1 : (1 : VariableChange κ) • (W₁.map (algebraMap F κ)).map (iterateFrobenius κ p n) =
      W₁.map (algebraMap F κ)) :
    (variableChangeIsogeny 1 h1).comp
        (iterateRelativeFrobeniusIsogeny p (W₁.map (algebraMap F κ)) n) =
      baseChangeFrobenius κ W₁ := by
  have hu : (((1 : VariableChange κ).u : κˣ) : κ) = 1 := rfl
  have hr : (1 : VariableChange κ).r = 0 := rfl
  have hs : (1 : VariableChange κ).s = 0 := rfl
  have ht : (1 : VariableChange κ).t = 0 := rfl
  refine Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_)
  · simp [variableChangeEquiv_symm_of_X, hq, hu, hr]
  · simp [variableChangeEquiv_symm_root, hq, hu, hs, ht]

end RamanujanPetersson.PB
