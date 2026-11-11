module

public import RamanujanPetersson.EllipticCurve.Hasse.ShortGroupLaw
public import RamanujanPetersson.EllipticCurve.Hasse.FrobSub
public import RamanujanPetersson.EllipticCurve.Hasse.ShortNF
public import RamanujanPetersson.EllipticCurve.JLine.VarChange
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Counting points on `y² = x³ + a x + b` (odd characteristic)

`#W(F) = 1 + ∑_c #{y : y² = f(c)} = 1 + 2 R + Z`, where `f = x³ + a x + b`,
`R = #{c | f c ≠ 0 ∧ IsSquare (f c)}` and `Z = #{c | f c = 0}`.

## Main results

* `natCard_point_short`: `#W(F) = 1 + 2 R + Z`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F)

/-- For `#F` odd, the elliptic curve `y² = x³ + a x + b` has `1 + 2R + Z` points over `F` (the
point at infinity included), where `R` is the number of `c ∈ F` with `f(c)` a nonzero square and
`Z` the number of `c ∈ F` with `f(c) = 0`. -/
theorem natCard_point_short [(shortCurve a b).IsElliptic] (hq : Odd (Fintype.card F)) :
    Nat.card (shortCurve a b).toAffine.Point =
      1 + 2 * Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ IsSquare ((fPoly a b).eval c)} +
        Fintype.card {c : F // (fPoly a b).eval c = 0} := by
  have hF : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_iff_char_two.mp h
    have h2 := Nat.odd_iff.mp hq
    omega
  have hΔ : (shortCurve a b).Δ ≠ 0 := (shortCurve a b).isUnit_Δ.ne_zero
  have hset : ∀ p : F × F, (shortCurve a b).toAffine.Equation p.1 p.2 ↔
      p.2 ^ 2 = (fPoly a b).eval p.1 := by
    intro p
    simp [Affine.equation_iff, shortCurve, fPoly]
  have hcard : (Nat.card {p : F × F // (shortCurve a b).toAffine.Equation p.1 p.2} : ℤ) =
      ∑ x : F, (quadraticChar F ((fPoly a b).eval x) + 1) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hset), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
    push_cast
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← quadraticChar_card_sqrts hF, Set.toFinset_card, Fintype.card_subtype, Finset.card_filter]
    simp
  have hterm : ∀ x : F, quadraticChar F ((fPoly a b).eval x) + 1 =
      (if (fPoly a b).eval x = 0 then 1 else 0) +
        2 * (if (fPoly a b).eval x ≠ 0 ∧ IsSquare ((fPoly a b).eval x) then 1 else 0) := by
    intro x
    set v := (fPoly a b).eval x
    by_cases h0 : v = 0
    · simp [h0]
    · by_cases hs : IsSquare v
      · simp [h0, hs, quadraticChar_one_iff_isSquare h0 |>.mpr hs]
      · simp [h0, hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  have : (Nat.card (shortCurve a b).toAffine.Point : ℤ) = 1 +
      2 * (Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ IsSquare ((fPoly a b).eval c)} : ℤ) +
        (Fintype.card {c : F // (fPoly a b).eval c = 0} : ℤ) := by
    rw [natCard_point _ hΔ]
    push_cast
    rw [hcard, Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, ← Finset.mul_sum,
      Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    push_cast
    ring
  exact_mod_cast this

end RamanujanPetersson.Hasse
