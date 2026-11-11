module

public import RamanujanPetersson.Gamma0.Geometric.Family
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# Transport of points along a variable change, in coordinates

`OrdAt W N x y`: `(x, y)` is a nonsingular point of `W` of exact order `N`. `MulAt W M x y u v`:
`M • (x, y) = (u, v)` (both nonsingular affine points). Both are transported along `C • W` by the
coordinate change `(x', y') ↦ (vcX C x', vcY C x' y')`.

## Main definitions

* `vcX`, `vcY`: the coordinate change `(x', y') ↦ (u²x' + r, u³y' + u²sx' + t)`.
* `OrdAt`: `(x, y)` is a nonsingular point of exact order `N`.
* `MulAt`: `M • (x, y) = (u, v)`.

## Main results

* `ordAt_smul`: transport of `OrdAt` along a change of variables.
* `mulAt_smul`: transport of `MulAt` along a change of variables.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]

/-- The `x`-coordinate of the image of `(x', y')` under the variable change `C`. -/
def vcX (C : VariableChange K) (x' : K) : K := (C.u : K) ^ 2 * x' + C.r

/-- The `y`-coordinate of the image of `(x', y')` under the variable change `C`. -/
def vcY (C : VariableChange K) (x' y' : K) : K :=
  (C.u : K) ^ 3 * y' + (C.u : K) ^ 2 * C.s * x' + C.t

/-- Inverse of `vcX C`. -/
def vcXInv (C : VariableChange K) (X : K) : K := ((C.u⁻¹ : Kˣ) : K) ^ 2 * (X - C.r)

/-- Inverse of `vcY C` (in the second variable). -/
def vcYInv (C : VariableChange K) (X Y : K) : K :=
  ((C.u⁻¹ : Kˣ) : K) ^ 3 * (Y - C.t - (C.u : K) ^ 2 * C.s * vcXInv C X)

/-- `vcX C (vcXInv C X) = X`. -/
theorem vcX_vcXInv {C : VariableChange K} (X : K) : vcX C (vcXInv C X) = X := by
  have hu : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := C.u.mul_inv
  simp only [vcX, vcXInv]
  linear_combination (((C.u : K) * ((C.u⁻¹ : Kˣ) : K) + 1) * (X - C.r)) * hu

/-- `vcY C (vcXInv C X) (vcYInv C X Y) = Y`. -/
theorem vcY_vcYInv {C : VariableChange K} (X Y : K) :
    vcY C (vcXInv C X) (vcYInv C X Y) = Y := by
  have hu : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := C.u.mul_inv
  simp only [vcY, vcYInv]
  set a := (C.u : K) * ((C.u⁻¹ : Kˣ) : K)
  linear_combination ((a ^ 2 + a + 1) * (Y - C.t - (C.u : K) ^ 2 * C.s * vcXInv C X)) * hu

/-- `(x', y')` is a nonsingular point of `C • W` iff `(vcX C x', vcY C x' y')` is a nonsingular
point of `W`. -/
theorem nonsingular_variableChange_iff {C : VariableChange K} {W : WeierstrassCurve K}
    (x' y' : K) :
    (C • W).toAffine.Nonsingular x' y' ↔ W.toAffine.Nonsingular (vcX C x') (vcY C x' y') :=
  (variableChange_nonsingular W C x' y').symm

/-- The additive equivalence `W(K) ≃+ (C • W)(K)`. -/
noncomputable def vcAddEquiv (C : VariableChange K) (W : WeierstrassCurve K) :
    W.toAffine.Point ≃+ (C • W).toAffine.Point :=
  (Point.addEquivVariableChange W C).symm

/-- The point isomorphism `(C • W)(K) ≃+ W(K)` sends `(x', y')` to `(vcX C x', vcY C x' y')`. -/
theorem addEquivVariableChange_some' (C : VariableChange K) (W : WeierstrassCurve K) (x' y' : K)
    (h : (C • W).toAffine.Nonsingular x' y') :
    Point.addEquivVariableChange W C (Point.some x' y' h) =
      Point.some (vcX C x') (vcY C x' y') ((nonsingular_variableChange_iff x' y').mp h) := by
  rw [Point.coe_addEquivVariableChange, Point.equivVariableChange_some]
  rfl

/-- `(x, y)` is a nonsingular point of `W` of exact order `N`. -/
def OrdAt (W : WeierstrassCurve K) (N : ℕ) (x y : K) : Prop :=
  ∃ h : W.toAffine.Nonsingular x y, addOrderOf (Point.some x y h) = N

/-- `M • (x, y) = (u, v)`, both nonsingular affine points of `W`. -/
def MulAt (W : WeierstrassCurve K) (M : ℕ) (x y u v : K) : Prop :=
  ∃ (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular u v),
    M • Point.some x y h = Point.some u v h'

/-- `(x', y')` has exact order `N` on `C • W` iff `(vcX C x', vcY C x' y')` has exact order `N` on
`W`. -/
theorem ordAt_smul (C : VariableChange K) (W : WeierstrassCurve K) (N : ℕ) (x' y' : K) :
    OrdAt (C • W) N x' y' ↔ OrdAt W N (vcX C x') (vcY C x' y') := by
  constructor
  · rintro ⟨h, ho⟩
    refine ⟨(nonsingular_variableChange_iff x' y').mp h, ?_⟩
    rw [← ho, ← addOrderOf_injective (Point.addEquivVariableChange W C).toAddMonoidHom
      (Point.addEquivVariableChange W C).injective (Point.some x' y' h)]
    exact congrArg addOrderOf (addEquivVariableChange_some' C W x' y' h).symm
  · rintro ⟨h, ho⟩
    have h' := (nonsingular_variableChange_iff x' y').mpr h
    refine ⟨h', ?_⟩
    rw [← ho, ← addOrderOf_injective (Point.addEquivVariableChange W C).toAddMonoidHom
      (Point.addEquivVariableChange W C).injective (Point.some x' y' h')]
    exact congrArg addOrderOf (by show Point.addEquivVariableChange W C _ = _; exact addEquivVariableChange_some' C W x' y' h')

/-- `M • (x', y') = (u, v)` on `C • W` iff `M • (vcX C x', vcY C x' y') = (vcX C u, vcY C u v)` on
`W`. -/
theorem mulAt_smul (C : VariableChange K) (W : WeierstrassCurve K) (M : ℕ) (x' y' u v : K) :
    MulAt (C • W) M x' y' u v ↔
      MulAt W M (vcX C x') (vcY C x' y') (vcX C u) (vcY C u v) := by
  constructor
  · rintro ⟨h, h', hm⟩
    refine ⟨(nonsingular_variableChange_iff x' y').mp h,
      (nonsingular_variableChange_iff u v).mp h', ?_⟩
    have := congrArg (Point.addEquivVariableChange W C) hm
    rw [map_nsmul, addEquivVariableChange_some', addEquivVariableChange_some'] at this
    exact this
  · rintro ⟨h, h', hm⟩
    have g := (nonsingular_variableChange_iff x' y').mpr h
    have g' := (nonsingular_variableChange_iff u v).mpr h'
    refine ⟨g, g', (Point.addEquivVariableChange W C).injective ?_⟩
    rw [map_nsmul, addEquivVariableChange_some', addEquivVariableChange_some']
    exact hm

end RamanujanPeterssonGeneral
