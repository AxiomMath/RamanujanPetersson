module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Bridge
public import RamanujanPetersson.Modular.Deuring.Tate.LocalTate
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Torsion.Main

/-!
# Rational `N`-torsion of an ordinary curve

Let `W` be an ordinary elliptic curve over `F_q`, `t = a_W`, `f = endIndexW W` and `p ∤ N`. Then
`W(F̄)[N]` is cyclic over `O = End_F(W)` and has `N²` elements, so `W(F̄)[N] ≅ O/N` as `O`-modules.
In a `ℤ`-basis `1, ω` of `O`, multiplication by `π` has a matrix `A ≡ sI + fΘ` with `Θ` non-scalar
modulo every prime, of trace `t` and determinant `q`; hence `A` is conjugate modulo `N` to
`ordMat t q f`. The `F_q`-points of order `N` are the Frobenius-fixed points of `W(F̄)[N]`, the `u`
with `u A = u`.

## Main results

* `levelPointCount_eq_fixPlus`: `levelPointCount W N = fixPlus N (ordMat t q f)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset WeierstrassCurve

/-- For an elliptic curve `W` over `F_{pⁿ}`, `n ≥ 1`, with `p ∤ traceFrob W`, and `p ∤ N`, the
number of points of `W` of exact order `N` is
`fixPlus N (ordMat (traceFrob W) (p ^ n) (endIndexW W))`. -/
theorem levelPointCount_eq_fixPlus (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (N : ℕ) [NeZero N]
    (hpN : ¬ p ∣ N) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hpt : ¬ (p : ℤ) ∣ traceFrob W) :
    levelPointCount W N = fixPlus N (ordMat (traceFrob W) (p ^ n) (endIndexW W)) := by
  exact levelPointCount_eq_fixPlus_tors p n hn N hpN W hpt

end RamanujanPeterssonGeneral
