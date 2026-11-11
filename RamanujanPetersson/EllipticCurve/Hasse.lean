module

public import RamanujanPetersson.EllipticSums
public import RamanujanPetersson.EllipticCurve.Hasse.Sequence
public import RamanujanPetersson.EllipticCurve.Hasse.FrobCount
public import RamanujanPetersson.EllipticCurve.Hasse.ShortNF

/-!
# Hasse's theorem

For an elliptic curve `W` over a finite field `F` of characteristic `≠ 2, 3`, the trace of
Frobenius satisfies `a_W² ≤ 4 #F`.

The proof is Manin's elementary one (cf. Chahal–Soomro–Top, Husemoller). Write
`W : y² = x³ + a x + b` over `F` with `q = #F`, `d = T³ + aT + b`, let `E_d` be the twist of `W` by
`d` over `F(T)`, `P₀ = (T, √d)` its generic point, `Ψ` the Frobenius image of `P₀`, and `ht` the
degree of the `x`-coordinate. Then `ht (m Ψ - n P₀)` is the quadratic form `q m² - a_W m n + n²`
(by the parallelogram law), which is nonnegative, hence `a_W² ≤ 4q`.

## Main results

* `traceFrob_sq_le`: `a_W² ≤ 4 #F` for an elliptic curve over a finite field of characteristic
  `≠ 2, 3`.
-/

@[expose] public section

namespace RamanujanPetersson

open Hasse

/-- Hasse's theorem: for an elliptic curve `W` over a finite field `F` of characteristic `≠ 2, 3`,
`traceFrob W ^ 2 ≤ 4 * #F`. -/
theorem traceFrob_sq_le {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] : traceFrob W ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  classical
  obtain ⟨a, b, hΔ, hN⟩ := exists_short h2 h3 W
  have hq : Odd (Fintype.card F) :=
    Nat.odd_iff.mpr <| FiniteField.odd_card_of_char_ne_two fun h => h2 (by
      have : CharP F 2 := ringChar.of_eq h
      simpa using CharP.cast_eq_zero F 2)
  have hq3 : 3 ≤ Fintype.card F := by
    have := Fintype.one_lt_card (α := F)
    obtain ⟨k, hk⟩ := hq
    omega
  have : (shortCurve a b).IsElliptic := shortCurve_isElliptic a b h2 hΔ
  have : (twist a b).IsElliptic := twist_isElliptic a b h2 hΔ
  have key := sq_le_of_ht_Psi_sub a b h2 hΔ hq _
    (ht_Psi_sub_eq_natCard a b h2 h3 hΔ hq hq3)
  have : traceFrob W =
      (Fintype.card F : ℤ) + 1 - (Nat.card (shortCurve a b).toAffine.Point : ℤ) := by
    rw [traceFrob, hN]
  rw [this]
  exact key

end RamanujanPetersson
