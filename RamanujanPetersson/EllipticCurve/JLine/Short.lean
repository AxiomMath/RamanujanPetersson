module

public import RamanujanPetersson.EllipticCurve.JLine.VarChange
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Point counts of short Weierstrass curves and quadratic twists

For a finite field `F` of odd characteristic with quadratic character `χ`, the trace of Frobenius
of `y² = x³ + A x + B` is `-∑_x χ(x³ + A x + B)`; replacing `(A, B)` by `(ν² A, ν³ B)` multiplies
it by `χ(ν)`. In characteristic `≠ 2, 3`, every elliptic Weierstrass curve has the trace of
Frobenius of `y² = x³ - (c₄/48) x - c₆/864`.

## Main definitions

* `shortTrace`: `shortTrace A B = -∑_x χ(x³ + A x + B)`.

## Main results

* `traceFrob_of_short`: `traceFrob W = shortTrace a₄ a₆` when `a₁ = a₂ = a₃ = 0`.
* `shortTrace_twist`: `shortTrace (ν² A) (ν³ B) = χ(ν) shortTrace A B` for `ν ≠ 0`.
* `traceFrob_eq_shortTrace`: `traceFrob W = shortTrace (-c₄/48) (-c₆/864)`.
-/

@[expose] public section

namespace RamanujanPetersson

open WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `-∑_x χ(x³ + A x + B)`, where `χ` is the quadratic character of `F`: the trace of Frobenius of
`y² = x³ + A x + B`. -/
noncomputable def shortTrace (A B : F) : ℤ := -∑ x : F, quadraticChar F (x ^ 3 + A * x + B)

/-- In odd characteristic, a Weierstrass curve with `Δ ≠ 0` and `a₁ = a₂ = a₃ = 0` has
`traceFrob W = shortTrace a₄ a₆`. -/
lemma traceFrob_of_short (W : WeierstrassCurve F) (h2 : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0)
    (h1 : W.a₁ = 0) (h2' : W.a₂ = 0) (h3 : W.a₃ = 0) :
    traceFrob W = shortTrace W.a₄ W.a₆ := by
  have hF : ringChar F ≠ 2 := by
    intro h
    apply h2
    have := ringChar.spec F
    rw [h] at this
    simpa using (this 2).mpr dvd_rfl
  have hcard : (Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} : ℤ) =
      ∑ x : F, (quadraticChar F (x ^ 3 + W.a₄ * x + W.a₆) + 1) := by
    have hset : ∀ p : F × F, W.toAffine.Equation p.1 p.2 ↔
        p.2 ^ 2 = p.1 ^ 3 + W.a₄ * p.1 + W.a₆ := by
      intro p
      simp [Affine.equation_iff, h1, h2', h3]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hset), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
    push_cast
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← quadraticChar_card_sqrts hF, Set.toFinset_card, Fintype.card_subtype, Finset.card_filter]
    simp
  unfold traceFrob shortTrace
  rw [natCard_point W hΔ]
  push_cast
  rw [hcard, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- For `ν ≠ 0`, `shortTrace (ν² A) (ν³ B) = χ(ν) · shortTrace A B`, where `χ` is the quadratic
character of `F`. -/
lemma shortTrace_twist (A B ν : F) (hν : ν ≠ 0) :
    shortTrace (ν ^ 2 * A) (ν ^ 3 * B) = quadraticChar F ν * shortTrace A B := by
  unfold shortTrace
  have hsq : quadraticChar F ν * quadraticChar F ν = 1 := by
    rw [← sq]; exact quadraticChar_sq_one hν
  have h : ∑ x : F, quadraticChar F (x ^ 3 + ν ^ 2 * A * x + ν ^ 3 * B) =
      quadraticChar F ν * ∑ x : F, quadraticChar F (x ^ 3 + A * x + B) := by
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft₀ ν hν) _ _ fun x => ?_
    change _ = quadraticChar F ((ν * x) ^ 3 + ν ^ 2 * A * (ν * x) + ν ^ 3 * B)
    rw [show (ν * x) ^ 3 + ν ^ 2 * A * (ν * x) + ν ^ 3 * B = ν ^ 3 * (x ^ 3 + A * x + B) by ring,
      map_mul, map_pow]
    linear_combination (-1 : ℤ) * (quadraticChar F (x ^ 3 + A * x + B)) * (quadraticChar F ν) * hsq
  rw [h]; ring

/-- In characteristic `≠ 2, 3`, a Weierstrass curve with `Δ ≠ 0` has
`traceFrob W = shortTrace (-c₄ / 48) (-c₆ / 864)`. -/
lemma traceFrob_eq_shortTrace (W : WeierstrassCurve F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : W.Δ ≠ 0) : traceFrob W = shortTrace (-W.c₄ / 48) (-W.c₆ / 864) := by
  let : Invertible (2 : F) := invertibleOfNonzero h2
  let : Invertible (3 : F) := invertibleOfNonzero h3
  set C := W.toShortNF with hC
  have hu : C.u = 1 := by simp [hC, toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  have hS : (C • W).IsShortNF := W.toShortNF_spec
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (by simp)) hΔ
  have e1 : traceFrob (C • W) = traceFrob W := by
    unfold traceFrob; rw [natCard_point_variableChange C W hΔ]
  have e4 : (C • W).c₄ = W.c₄ := by rw [variableChange_c₄, hu]; simp
  have e6 : (C • W).c₆ = W.c₆ := by rw [variableChange_c₆, hu]; simp
  have h4 : (C • W).a₄ = -W.c₄ / 48 := by
    have := c₄_of_isShortNF (C • W)
    rw [e4] at this
    have h48 : (48 : F) ≠ 0 := by
      have : (48 : F) = 2 ^ 4 * 3 := by norm_num
      rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) h3
    field_simp; linear_combination this
  have h6 : (C • W).a₆ = -W.c₆ / 864 := by
    have := c₆_of_isShortNF (C • W)
    rw [e6] at this
    have h : (864 : F) ≠ 0 := by
      have : (864 : F) = 2 ^ 5 * 3 ^ 3 := by norm_num
      rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
    field_simp; linear_combination this
  rw [← e1, traceFrob_of_short _ h2 hΔ' (a₁_of_isShortNF _) (a₂_of_isShortNF _) (a₃_of_isShortNF _),
    h4, h6]

end RamanujanPetersson
