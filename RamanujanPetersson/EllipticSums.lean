module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The Ramanujan `τ`-function and sums over elliptic curves over finite fields

## Main definitions

* `tau`: `tau n` is the `n`-th coefficient of the `q`-expansion of the modular discriminant
  `ModularForm.discriminant`.
* `symTrace`: `symTrace k a q` is the trace of the `k`-th symmetric power of a `2 × 2` matrix with
  trace `a` and determinant `q`, i.e. `∑_{i=0}^k αⁱ β^(k-i)` for `α + β = a`, `α β = q`.
* `traceFrob`: the trace of Frobenius `#F + 1 - #W(F)` of a Weierstrass curve `W` over a finite
  field `F`.
* `weierstrassOfCoeffs`: the Weierstrass curve with coefficients `(a₁, a₂, a₃, a₄, a₆)`.
* `ellSum`: `ellSum F g` is the sum of `g W` over all elliptic Weierstrass curves
  `W = [a₁, a₂, a₃, a₄, a₆]` over the finite field `F`.
* `jOf`: the `j`-invariant `c₄³ / Δ` of a Weierstrass curve.
* `variableChangeCard`: `variableChangeCard q = (q - 1) q³`, the number of changes of variables of
  Weierstrass equations over a field with `q` elements.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open ModularForm UpperHalfPlane

/-- The Ramanujan `τ`-function: `tau n` is the `n`-th coefficient of the `q`-expansion of the
modular discriminant `Δ` (`ModularForm.discriminant`). -/
def tau (n : ℕ) : ℂ := (qExpansion 1 discriminant).coeff n

/-- `symTrace k a q = ∑_{i=0}^k αⁱ β^(k-i)` where `α + β = a` and `α β = q`, defined by the
recursion `symTrace 0 a q = 1`, `symTrace 1 a q = a` and
`symTrace (k + 2) a q = a * symTrace (k + 1) a q - q * symTrace k a q`. -/
def symTrace : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 1
  | 1, a, _ => a
  | (k + 2), a, q => a * symTrace (k + 1) a q - q * symTrace k a q

/-- The trace of Frobenius `a_W = #F + 1 - #W(F)` of a Weierstrass curve over a finite field
(`#W(F)` counts the point at infinity). -/
def traceFrob {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) : ℤ :=
  (Fintype.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)

/-- The Weierstrass curve with coefficients `a = (a₁, a₂, a₃, a₄, a₆)`. -/
def weierstrassOfCoeffs {F : Type*} (a : Fin 5 → F) : WeierstrassCurve F :=
  ⟨a 0, a 1, a 2, a 3, a 4⟩

/-- The sum of `g W` over all elliptic Weierstrass curves `W` over the finite field `F` (all
coefficient vectors with `Δ ≠ 0`). -/
def ellSum (F : Type*) [Field F] [Fintype F] [DecidableEq F] {M : Type*} [AddCommMonoid M]
    (g : WeierstrassCurve F → M) : M :=
  ∑ a : Fin 5 → F with (weierstrassOfCoeffs a).Δ ≠ 0, g (weierstrassOfCoeffs a)

/-- The `j`-invariant `c₄³ / Δ` of a Weierstrass curve over a field (`0` if `Δ = 0`); it is `W.j`
when `W` is elliptic. -/
def jOf {F : Type*} [Field F] (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

/-- The `Fintype` structure on `GaloisField p n` obtained from its finiteness. -/
instance (p : ℕ) [Fact p.Prime] (n : ℕ) : Fintype (GaloisField p n) := Fintype.ofFinite _

/-- Classical decidable equality on `GaloisField p n`. -/
instance (p : ℕ) [Fact p.Prime] (n : ℕ) : DecidableEq (GaloisField p n) := Classical.decEq _

/-- The order `(q - 1) q³` of the group of variable changes over a field with `q` elements. -/
def variableChangeCard (q : ℕ) : ℕ := (q - 1) * q ^ 3

end RamanujanPetersson
