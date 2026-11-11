module

public import RamanujanPetersson.Modular.Basic

/-!
# Rational homomorphisms of short Weierstrass curves

Following Washington, *Elliptic curves*, §2.9: over a field `K`, an additive map `φ : W(K) → W'(K)`
is *rational* if it is `0` or of the form `(x, y) ↦ (u(x)/v(x), y · w(x)/z(x))` (`u, v` and `w, z`
coprime, `O` exactly over the zeros of `v`). For `K` algebraically closed and short curves
(`a₁ = a₂ = a₃ = 0`) every isogeny has this form. Over a finite field `F ⊆ K`, `frobPt` is the
`q`-power Frobenius on the points over `K` of a short curve with coefficients in `F`.

## Main definitions

* `Ell.IsRationalHom`: `φ` is `0` or given by `(x, y) ↦ (u(x)/v(x), y · w(x)/z(x))`.
* `Ell.Pt`: the points over `K` of `y² = x³ + ax + b`, `a, b ∈ F`.
* `Ell.frobPt`: the `q`-power Frobenius `(x, y) ↦ (x^q, y^q)` on `E(K)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Ell

open Polynomial

section General

variable {K : Type*} [Field K] [DecidableEq K]

/-- `φ` is `0` or given by `(x, y) ↦ (u(x)/v(x), y w(x)/z(x))` with `u, v` coprime, `w, z` coprime,
`v, z ≠ 0`: `φ(x, y) = O` when `v(x) = 0`, and otherwise `z(x) ≠ 0` and `φ(x, y)` is the point
`(u(x)/v(x), y w(x)/z(x))`. -/
def IsRationalHom {W W' : WeierstrassCurve K} (φ : W.toAffine.Point →+ W'.toAffine.Point) :
    Prop :=
  φ = 0 ∨ ∃ u v w z : K[X], IsCoprime u v ∧ IsCoprime w z ∧ v ≠ 0 ∧ z ≠ 0 ∧
    ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      (v.eval x = 0 → φ (.some x y h) = 0) ∧
      (v.eval x ≠ 0 → z.eval x ≠ 0 ∧
        ∃ h' : W'.toAffine.Nonsingular (u.eval x / v.eval x) (y * (w.eval x / z.eval x)),
          φ (.some x y h) = .some _ _ h')

end General

section FiniteField

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
  (K : Type*) [Field K] [DecidableEq K] [Algebra F K]

/-- The points over `K` of `y² = x³ + ax + b`, `a, b ∈ F`. -/
abbrev Pt (a b : F) := ((shortW a b).baseChange K).toAffine.Point

/-- The `q`-power Frobenius `(x, y) ↦ (x^q, y^q)` on `E(K)`. -/
def frobPt (a b : F) : Pt F K a b →+ Pt F K a b :=
  WeierstrassCurve.Affine.Point.map (FiniteField.frobeniusAlgHom F K)

end FiniteField

end RamanujanPetersson.Ell
