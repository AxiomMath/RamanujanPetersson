module

public import RamanujanPetersson.Gamma0.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# `#{P ∈ W(F) : ord P = N} ≤ N²`

For an elliptic curve `W` over a field `F` of characteristic `p ∤ N`, the points of order `N` of
`W(F)` inject into `W(F̄)[N]`, which has `N²` elements.

## Main results

* `levelPointCount_le`: `levelPointCount W N ≤ N²`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open WeierstrassCurve

/-- For an elliptic curve `W` over a field of characteristic `p` with `p ∤ N`, the number of points
of `W` of exact order `N` is at most `N²`. -/
theorem levelPointCount_le {F : Type*} [Field F] [DecidableEq F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (N : ℕ) [NeZero N] (hpN : ¬ p ∣ N) (W : WeierstrassCurve F) [W.IsElliptic] :
    levelPointCount W N ≤ N ^ 2 := by
  classical
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have hchar : ((N : ℤ) : K) ≠ 0 := by
    have : CharP K p := charP_of_injective_algebraMap f.injective p
    rw [Int.cast_natCast]
    intro h
    exact hpN ((CharP.cast_eq_zero_iff K p N).mp h)
  have hcard := (W.map f).toAffine.natCard_setOf_zsmul_eq_zero hchar
  rw [Int.natAbs_natCast] at hcard
  have hfin : Finite {R : (W.map f).toAffine.Point | (N : ℤ) • R = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 (NeZero.ne N))
  unfold levelPointCount
  rw [← hcard]
  refine Nat.card_le_card_of_injective
    (fun P => ⟨Affine.Point.mapAlong f f.injective P.1, ?_⟩) ?_
  · have h0 : (N : ℤ) • P.1 = 0 := by
      rw [natCast_zsmul]; nth_rewrite 1 [← P.2]; exact addOrderOf_nsmul_eq_zero _
    rw [Set.mem_ofPred_eq, ← Affine.Point.mapAlong_zsmul f f.injective, h0]
    exact Affine.Point.mapAlong_zero f f.injective
  · intro P Q h
    exact Subtype.ext (Affine.Point.mapAlong_injective f f.injective (congrArg Subtype.val h))

end RamanujanPeterssonGeneral
