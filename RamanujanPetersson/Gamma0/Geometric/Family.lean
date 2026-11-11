module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import RamanujanPetersson.Gamma0.Defs

/-!
# The Tate normal form families over `Y₁(5)` and `Y₁(7)`

The Tate normal form is `tnf a b : Y² + aXY + bY = X³ + bX²` (TauCeti's
`WeierstrassCurve.tateNormalForm`; the classical `E(b', c) : y² + (1 - c)xy - b'y = x³ - b'x²` with
`a = 1 - c`, `b = -b'`). A `TateFamily` is a pair of polynomials `a(T), b(T) ∈ F_p[T]` together
with a level `N₀`; its base is `U = Spec F_p[T][1/Δ(T)]`, where `Δ = disc` is the discriminant of
`tnf a b`. The two families used are

* `five`: `N₀ = 5`, `(b', c) = (T, T)`, i.e. `a = 1 - T`, `b = -T`;
* `seven`: `N₀ = 7`, `(b', c) = (T³ - T², T² - T)`, i.e. `a = 1 + T - T²`, `b = T² - T³`.

In both, `(0, 0)` has exact order `N₀` on every fibre, and every pair `(E, Q)` over a field with
`Q` of exact order `N₀` is isomorphic to exactly one fibre, with `Q ↦ (0, 0)`.

## Main definitions

* `tnf`: the Tate normal form `Y² + aXY + bY = X³ + bX²`.
* `TateFamily`: polynomials `a, b ∈ F_p[T]` and a level `N₀`.
* `TateFamily.curve`: the curve `tnf a b` over `F_p[T][1/Δ]`.
* `TateFamily.fibre`: its fibre `E_t` at `t ∈ U(F_{p^n})`.
* `TateFamily.levelCount`: `#{P ∈ E_t(F_{p^n}) : ord P = N, (N / N₀) P = (0, 0)}`.
* `five`, `seven`: the families over `Y₁(5)` and `Y₁(7)`.

## Main results

* `TateFamily.disc_ne_zero`: the discriminants of `five` and `seven` are nonzero.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- The Tate normal form `Y² + aXY + bY = X³ + bX²`. -/
def tnf {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R := ⟨a, b, b, 0, 0⟩

/-- The discriminant of `tnf a b` is `b³ (36ab - 8a²b + a³ - a⁴ - 27b - 16b²)`. -/
theorem tnf_Δ {R : Type*} [CommRing R] (a b : R) :
    (tnf a b).Δ = b ^ 3 * (36 * a * b - 8 * a ^ 2 * b + a ^ 3 - a ^ 4 - 27 * b - 16 * b ^ 2) := by
  simp [tnf, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- `(0, 0)` is a nonsingular point of a Tate normal form with nonzero discriminant over a
field. -/
theorem tnf_nonsingular_zero {K : Type*} [Field K] (a b : K) (h : (tnf a b).Δ ≠ 0) :
    (tnf a b).toAffine.Nonsingular 0 0 := by
  have hb : b ≠ 0 := by
    rintro rfl
    apply h
    rw [tnf_Δ]; simp
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨by simp [WeierstrassCurve.Affine.equation_iff, tnf], Or.inr ?_⟩
  simpa [tnf, WeierstrassCurve.Affine.polynomialY] using hb

/-- The point `(0, 0)` of an elliptic Tate normal form. -/
def tnfOrigin {K : Type*} [Field K] (a b : K) (h : (tnf a b).Δ ≠ 0) : (tnf a b).toAffine.Point :=
  .some 0 0 (tnf_nonsingular_zero a b h)

variable {p : ℕ} [Fact p.Prime]

/-- A one-parameter family of Tate normal forms `tnf (a T) (b T)`, with level `N₀`. -/
structure TateFamily (p : ℕ) [Fact p.Prime] where
  N₀ : ℕ
  a : (ZMod p)[X]
  b : (ZMod p)[X]

namespace TateFamily

variable (F : TateFamily p)

/-- `Δ(T) = Δ(tnf (a T) (b T)) ∈ F_p[T]`; the base is `U = Spec F_p[T][1/Δ]`. -/
def disc : (ZMod p)[X] := (tnf F.a F.b).Δ

/-- The family over `F_p[T][1/Δ]`. -/
def curve : WeierstrassCurve (baseRing F.disc) := (tnf F.a F.b).map (algebraMap _ _)

/-- The family `F.curve` is elliptic: its discriminant is the image of `F.disc`, a unit of
`F_p[T][1/Δ]`. -/
instance isElliptic_curve : F.curve.IsElliptic := by
  refine ⟨?_⟩
  have : F.curve.Δ = algebraMap _ (baseRing F.disc) F.disc := by
    rw [curve, WeierstrassCurve.map_Δ]; rfl
  rw [this]
  exact IsLocalization.Away.algebraMap_isUnit F.disc

variable [Fact (F.disc ≠ 0)]

/-- The fibre at `t ∈ U(F_{p^n})`. -/
def fibre {n : ℕ} (t : BPoint F.disc n) : WeierstrassCurve (GaloisField p n) :=
  tnf (F.a.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t.1)
    (F.b.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t.1)

/-- The fibre at `t` is the base change of `tnf F.a F.b` along the evaluation `F_p[T] → F_{p^n}` at
`t`. -/
theorem fibre_eq_map {n : ℕ} (t : BPoint F.disc n) :
    F.fibre t = (tnf F.a F.b).map (Polynomial.eval₂RingHom (algebraMap (ZMod p) (GaloisField p n)) t.1) := by
  simp [fibre, tnf, WeierstrassCurve.map]

/-- The discriminant of the fibre at `t` is the value of `F.disc` at `t`. -/
theorem fibre_Δ {n : ℕ} (t : BPoint F.disc n) :
    (F.fibre t).Δ = F.disc.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t.1 := by
  rw [fibre_eq_map, WeierstrassCurve.map_Δ]
  rfl

/-- The base change of `F.curve` along `baseEval t` is the fibre at `t`. -/
theorem curve_map_baseEval {n : ℕ} (t : BPoint F.disc n) : F.curve.map (baseEval t) = F.fibre t := by
  rw [fibre_eq_map, curve, WeierstrassCurve.map_map]
  congr 1
  refine RingHom.ext fun x => ?_
  simp [baseEval, IsLocalization.Away.lift]

/-- The fibre at `t ∈ U(F_{p^n})` has nonzero discriminant. -/
theorem fibre_Δ_ne_zero {n : ℕ} (t : BPoint F.disc n) : (F.fibre t).Δ ≠ 0 := by
  rw [fibre_Δ]; exact t.2

/-- The fibre at `t ∈ U(F_{p^n})` is an elliptic curve. -/
instance isElliptic_fibre {n : ℕ} (t : BPoint F.disc n) : (F.fibre t).IsElliptic := by
  exact ⟨isUnit_iff_ne_zero.mpr (F.fibre_Δ_ne_zero t)⟩

/-- The point `(0, 0)` of the fibre. -/
def origin {n : ℕ} (t : BPoint F.disc n) : (F.fibre t).toAffine.Point :=
  tnfOrigin _ _ (F.fibre_Δ_ne_zero t)

/-- `#{P ∈ E_t(F_{p^n}) : ord P = N, (N / N₀) P = (0, 0)}`. -/
def levelCount (N : ℕ) {n : ℕ} (t : BPoint F.disc n) : ℕ :=
  Nat.card {P : (F.fibre t).toAffine.Point // addOrderOf P = N ∧ (N / F.N₀) • P = F.origin t}

end TateFamily

/-- The family over `Y₁(5)`: `N₀ = 5`, `a = 1 - T`, `b = -T`, i.e. `(b', c) = (T, T)`. -/
def five : TateFamily p := ⟨5, 1 - Polynomial.X, -Polynomial.X⟩

/-- The family over `Y₁(7)`: `N₀ = 7`, `a = 1 + T - T²`, `b = T² - T³`, i.e.
`(b', c) = (T³ - T², T² - T)`. -/
def seven : TateFamily p := ⟨7, 1 + Polynomial.X - Polynomial.X ^ 2, Polynomial.X ^ 2 - Polynomial.X ^ 3⟩

/-- The discriminants of the families `five` and `seven` are nonzero polynomials. -/
theorem TateFamily.disc_ne_zero {F : TateFamily p} (hF : F = five ∨ F = seven) : F.disc ≠ 0 := by
  have key : ∃ (k : ℕ) (q : (ZMod p)[X]), F.disc = Polynomial.X ^ k * q ∧ q.eval 0 ≠ 0 := by
    rcases hF with rfl | rfl
    · refine ⟨5, -1 - 11 * Polynomial.X + Polynomial.X ^ 2, ?_, by simp⟩
      show (tnf _ _).Δ = _; rw [tnf_Δ]; simp only [five]; ring
    · refine ⟨7, -1 + 2 * Polynomial.X + 22 * Polynomial.X ^ 2 - 127 * Polynomial.X ^ 3 + 315 * Polynomial.X ^ 4 - 455 * Polynomial.X ^ 5 + 413 * Polynomial.X ^ 6
        - 237 * Polynomial.X ^ 7 + 82 * Polynomial.X ^ 8 - 15 * Polynomial.X ^ 9 + Polynomial.X ^ 10, ?_, by simp⟩
      show (tnf _ _).Δ = _; rw [tnf_Δ]; simp only [seven]; ring
  obtain ⟨k, q, h, hq⟩ := key
  rw [h]
  refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) fun h0 => hq ?_
  simp [h0]

end RamanujanPeterssonGeneral
