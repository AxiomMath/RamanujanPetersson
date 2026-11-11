module

public import RamanujanPetersson.EllipticSums
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

/-!
# The Hasse bound over every finite field

For an elliptic curve `W` over a finite field `F` of any characteristic, `a_W² ≤ 4 #F`, where
`a_W = traceFrob W`. This is TauCeti's `WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card`,
restated for `traceFrob`.

## Main results

* `traceFrob_sq_le_card`: `traceFrob W ^ 2 ≤ 4 #F`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- **Hasse's bound.** For an elliptic curve `W` over a finite field `F`,
`traceFrob W ^ 2 ≤ 4 #F`. -/
theorem traceFrob_sq_le_card {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] : traceFrob W ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  have := W.frobeniusTrace_sq_le_four_mul_card
  rw [WeierstrassCurve.frobeniusTrace_eq_card_point] at this
  simpa [traceFrob, Nat.card_eq_fintype_card] using this

end RamanujanPeterssonGeneral
