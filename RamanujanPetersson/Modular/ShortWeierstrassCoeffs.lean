module

public import RamanujanPetersson.Modular.Basic

/-!
# Coefficient vectors of all Weierstrass curves as `(a, b, r, s, t)`

In characteristic `≠ 2, 3` the map `(a, b, r, s, t) ↦ coefficients of ⟨1, r, s, t⟩ • shortW a b` is
a bijection `(F × F) × (F × F × F) → (Fin 5 → F)`.

## Main definitions

* `coeffsOf`: the coefficient vector of `⟨1, r, s, t⟩ • shortW a b`.

## Main results

* `coeffsOf_bijective`: `coeffsOf` is a bijection over a finite field of characteristic `≠ 2, 3`.
* `Δ_coeffsOf_ne_zero_iff`: in characteristic `≠ 2`, `⟨1, r, s, t⟩ • shortW a b` is elliptic iff
  `4a³ + 27b² ≠ 0`.
-/

@[expose] public section

namespace RamanujanPetersson

open WeierstrassCurve

variable {F : Type*} [Field F]

/-- The coefficient vector `(a₁, a₂, a₃, a₄, a₆)` of `⟨1, r, s, t⟩ • shortW a b`, as a function of
`((a, b), (r, s, t))`. -/
def coeffsOf (p : (F × F) × (F × F × F)) : Fin 5 → F :=
  ![2 * p.2.2.1, 3 * p.2.1 - p.2.2.1 ^ 2, 2 * p.2.2.2,
    p.1.1 + 3 * p.2.1 ^ 2 - 2 * p.2.2.1 * p.2.2.2,
    p.1.2 + p.2.1 * p.1.1 + p.2.1 ^ 3 - p.2.2.2 ^ 2]

/-- The Weierstrass curve with coefficients `coeffsOf ((a, b), (r, s, t))` is
`⟨1, r, s, t⟩ • shortW a b`. -/
theorem weierstrassOfCoeffs_coeffsOf (p : (F × F) × (F × F × F)) :
    weierstrassOfCoeffs (coeffsOf p) =
      (VariableChange.mk 1 p.2.1 p.2.2.1 p.2.2.2 : VariableChange F) • shortW p.1.1 p.1.2 := by
  obtain ⟨⟨a, b⟩, r, s, t⟩ := p
  ext <;> simp [weierstrassOfCoeffs, coeffsOf, shortW, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆]

/-- In characteristic `≠ 2, 3`, `coeffsOf` is injective. -/
theorem coeffsOf_injective (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Function.Injective (coeffsOf (F := F)) := by
  rintro ⟨⟨a, b⟩, r, s, t⟩ ⟨⟨a', b'⟩, r', s', t'⟩ h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  simp only [coeffsOf, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e0 e1 e2 e3 e4
  have hs : s = s' := mul_left_cancel₀ h2 e0
  subst hs
  have hr : r = r' := mul_left_cancel₀ h3 (by linear_combination e1)
  subst hr
  have ht : t = t' := mul_left_cancel₀ h2 e2
  subst ht
  have ha : a = a' := by linear_combination e3
  subst ha
  have hb : b = b' := by linear_combination e4
  subst hb
  rfl

/-- Over a finite field of characteristic `≠ 2, 3`, `coeffsOf` is a bijection. -/
theorem coeffsOf_bijective [Finite F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Function.Bijective (coeffsOf (F := F)) := by
  have := Fintype.ofFinite F
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨coeffsOf_injective h2 h3, ?_⟩
  simp [Fintype.card_prod, pow_succ]
  ring

/-- The discriminant of `y² = x³ + ax + b` is `-16 (4a³ + 27b²)`. -/
theorem Δ_shortW (a b : F) : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- In characteristic `≠ 2`, the curve with coefficients `coeffsOf ((a, b), (r, s, t))` has `Δ ≠ 0`
iff `4a³ + 27b² ≠ 0`. -/
theorem Δ_coeffsOf_ne_zero_iff (h2 : (2 : F) ≠ 0) (p : (F × F) × (F × F × F)) :
    (weierstrassOfCoeffs (coeffsOf p)).Δ ≠ 0 ↔ 4 * p.1.1 ^ 3 + 27 * p.1.2 ^ 2 ≠ 0 := by
  rw [weierstrassOfCoeffs_coeffsOf, variableChange_Δ, Δ_shortW]
  have hu : ((1 : Fˣ) : F) ≠ 0 := one_ne_zero
  have h16 : (-16 : F) ≠ 0 := by
    have : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [this]; exact neg_ne_zero.2 (pow_ne_zero 4 h2)
  have h16' : (16 : F) ≠ 0 := by simpa using h16
  simp [h16']

end RamanujanPetersson
