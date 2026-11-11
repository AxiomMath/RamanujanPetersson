module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Modular.ES.ES.FunAct
public import RamanujanPetersson.CuspFormCoeff

/-!
# Eichler integrals of level `N`

For a cusp form `f` of weight `k = w + 2` on `Γ₀(N)`, this file defines the translates `f ∣[k] γ`,
`γ ∈ SL₂(ℤ)`, indexed by the bottom row of `γ` mod `N`, and their Eichler integrals, together with
the weight-`(-w)` action of integer matrices on families of functions indexed by `(ZMod N)²`.

## Main definitions

* `liftSL N x`: a matrix of `SL₂(ℤ)` whose bottom row is `x` mod `N`; one exists when `N ≠ 0` and
  `x` has additive order `N`.
* `famF N k f x`: `f ∣[k] liftSL N x`, as a function on `ℂ` that is `0` off the upper half plane.
* `eich w g`: the Eichler integral
  `eich w g z = ∫_z^{i∞} g(τ) (τ - z)^w dτ = ∫_0^∞ g(z + it) (it)^w i dt`.
* `eichFam N w f x`: `eich w (famF N (w + 2) f x)`.
* `actF N w M`: the weight-`(-w)` right action on families `Ψ : PVec N → ℂ → ℂ`,
  `(Ψ|M)(y)(z) = ∑_{x · M = y} (cz + d)^w Ψ(x)((az + b)/(cz + d))`, where `cz + d = jj M z` and
  `(az + b)/(cz + d) = mob M z` (`RamanujanPetersson.jj`, `RamanujanPetersson.mob`). On families of
  polynomials of degree `≤ w`, evaluated on the upper half plane, it agrees with `actN` when
  `det M > 0`.
* `algActF N w ξ`: the linear extension of `actF` to `ξ ∈ ℚ[M₂(ℤ)]`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset MeasureTheory
open scoped MatrixGroups ModularForm

/-- A matrix of `SL₂(ℤ)` whose bottom row is `x` mod `N`, if one exists (it does when `N ≠ 0` and
`addOrderOf x = N`); otherwise an arbitrary element of `SL₂(ℤ)`. -/
def liftSL (N : ℕ) (x : PVec N) : SL(2, ℤ) :=
  Classical.epsilon fun γ : SL(2, ℤ) => (fun i => ((γ 1 i : ℤ) : ZMod N)) = x

/-- `f ∣[k] liftSL N x`, as a function on `ℂ` (`0` off the upper half plane). -/
def famF (N : ℕ) (k : ℤ) (f : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    (x : PVec N) (z : ℂ) : ℂ :=
  if h : 0 < z.im then (⇑f ∣[k] liftSL N x) (UpperHalfPlane.mk z h) else 0

/-- The Eichler integral `eich w g z = ∫_0^∞ g(z + it) (it)^w i dt`, that is,
`∫_z^{i∞} g(τ) (τ - z)^w dτ`. -/
def eich (w : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), g (z + Complex.I * t) * (Complex.I * t) ^ w * Complex.I

/-- The family `x ↦ eich w (famF N (w + 2) f x)` of Eichler integrals of the translates
`f ∣[w + 2] liftSL N x`. -/
def eichFam (N w : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) : ℂ → ℂ :=
  eich w (famF N ((w : ℤ) + 2) f x)

/-- The weight-`(-w)` right action of `M` on families of functions:
`actF N w M Ψ y z = ∑_{x · M = y} jj M z ^ w * Ψ x (mob M z)`. -/
def actF (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Ψ : PVec N → ℂ → ℂ) : PVec N → ℂ → ℂ :=
  fun y z => ∑ x with rowAct N x M = y, jj M z ^ w * Ψ x (mob M z)

/-- The action of `ξ ∈ ℚ[M₂(ℤ)]` on families of functions, extending `actF` linearly:
`algActF N w ξ Ψ = ∑_M ξ(M) · actF N w M Ψ`. -/
def algActF (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) (Ψ : PVec N → ℂ → ℂ) :
    PVec N → ℂ → ℂ :=
  fun y z => ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * actF N w M Ψ y z

end RamanujanPeterssonGeneral
