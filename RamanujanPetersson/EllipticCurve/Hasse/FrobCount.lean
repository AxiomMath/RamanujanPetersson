module

public import RamanujanPetersson.EllipticCurve.Hasse.FrobGcd
public import RamanujanPetersson.EllipticCurve.Hasse.PointCount

/-!
# `ht (Ψ - P₀) = #W(F)`

Let `W : y² = f(x)`, `f = x³ + a x + b`, over `F` with `q = #F` odd, and let `M`, `R` and `Z` be
the numbers of `c ∈ F` for which `f(c)` is a non-square, a nonzero square, and zero. Then
`ht (Ψ - P₀) = (2q + 1) - (2M + Z)` and `M + R + Z = q`, so `ht (Ψ - P₀) = 1 + 2R + Z = #W(F)`.

## Main results

* `card_partition`: `M + R + Z = q`.
* `ht_Psi_sub_eq_natCard`: `ht (Ψ - P₀) = #W(F)`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (RatFunc F)]
  (a b : F) [(twist a b).IsElliptic] [(shortCurve a b).IsElliptic]

omit [DecidableEq (RatFunc F)] [(twist a b).IsElliptic] [(shortCurve a b).IsElliptic] in
/-- The number of `c ∈ F` with `f(c)` nonzero and not a square, plus the number with `f(c)` a
nonzero square, plus the number with `f(c) = 0`, is `#F` (here `f = X³ + a X + b`). -/
theorem card_partition (_hq : Odd (Fintype.card F)) :
    Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ ¬ IsSquare ((fPoly a b).eval c)} +
      Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ IsSquare ((fPoly a b).eval c)} +
      Fintype.card {c : F // (fPoly a b).eval c = 0} = Fintype.card F := by
  have e : ∀ c : F, (1 : ℕ) =
      (if (fPoly a b).eval c ≠ 0 ∧ ¬ IsSquare ((fPoly a b).eval c) then 1 else 0) +
      (if (fPoly a b).eval c ≠ 0 ∧ IsSquare ((fPoly a b).eval c) then 1 else 0) +
      (if (fPoly a b).eval c = 0 then 1 else 0) := by
    intro c
    by_cases h0 : (fPoly a b).eval c = 0 <;> by_cases hs : IsSquare ((fPoly a b).eval c) <;>
      simp [h0, hs]
  simp_rw [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
  calc _ = ∑ c : F, 1 := Finset.sum_congr rfl fun c _ => (e c).symm
    _ = _ := by simp

omit [DecidableEq F] in
/-- In characteristic `≠ 2, 3`, with `4a³ + 27b² ≠ 0` and `q = #F` odd and `q ≥ 3`, the height of
`Ψ - P₀` on the twist is the number of points of `y² = x³ + a x + b` over `F`. -/
theorem ht_Psi_sub_eq_natCard (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hq : Odd (Fintype.card F)) (hq3 : 3 ≤ Fintype.card F) :
    ht a b (Psi a b hq - P0 a b) = Nat.card (shortCurve a b).toAffine.Point := by
  classical
  rw [ht_Psi_sub a b hq hq3, natCard_point_short a b hq]
  have hN := natDegree_nPoly a b hq3 hq
  have hD : ((X ^ Fintype.card F - X : F[X]) ^ 2).natDegree = 2 * Fintype.card F := by
    rw [natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  have hne : ¬(nPoly a b = 0 ∧ (X ^ Fintype.card F - X : F[X]) ^ 2 = 0) := by
    rintro ⟨h, -⟩
    rw [h] at hN; simp at hN
  rw [projHeight_pair _ _ hne, hN, hD, natDegree_gcd_nPoly a b h2 h3 hΔ hq]
  have := card_partition a b hq
  omega

end RamanujanPetersson.Hasse
