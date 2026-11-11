module

public import RamanujanPetersson.Nebentypus.ParityTraceClass

/-!
# The non-elliptic terms of the trace on `VModParity`

This file defines the non-elliptic part `nonEllParity N w s m` of the trace of `[sI] ξ` on
`VModParity N w`, for `ξ` supported on determinant `m` and satisfying properties (A), (B) and (C)
of Popa–Zagier, and the combination `bdryComboParity N w p n` of these terms in the trace of
`heckeSeq`. They are `nonEll` and `bdryCombo` with the fixed-point count `fixN` replaced by the
signed count `fixNParity`.

## Main definitions

* `nonEllParity N w s m`: `s^w (hypNParity N w s m + scalNParity N w s m) - bdryTrParity N w s m`,
  plus `σ₁(m) - epsN m` when `w = 0`.
* `bdryComboParity N w p n`: `nonEllParity N w 1 pⁿ - p nonEllParity N w p p^(n-2)`, the second
  term only for `n ≥ 2`.

## Main results

* `trace_opVParity`: the trace of `opVParity N w ([sI] ξ)` on `VModParity N w` is
  `-s^w ∑_{|t| ≤ 2m} symTrace w t m HNsParity N w s t m + nonEllParity N w s m`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson
open RamanujanPeterssonGeneral

/-- `s^w (hypNParity N w s m + scalNParity N w s m) - bdryTrParity N w s m`, plus `σ₁(m) - epsN m`
when `w = 0`: the non-elliptic part of the trace of `[sI] T̃_m` on `VModParity N w`. -/
def nonEllParity (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  (s : ℂ) ^ w *
      (hypNParity N w s m + scalNParity N w s m) -
    bdryTrParity N w s m +
    if w = 0 then
      (ArithmeticFunction.sigma 1 m : ℂ) - (epsN m : ℂ)
    else 0

/-- `nonEllParity N w 1 pⁿ - p · nonEllParity N w p p^(n-2)` (the second term only for `n ≥ 2`):
the non-elliptic part of the trace of
`heckeSeq (opVParity N w (pzT p)) (opVParity N w (Dalg p w)) p (w + 2) n` on `VModParity N w`. -/
def bdryComboParity (N : ℕ) [NeZero N]
    (w p n : ℕ) : ℂ :=
  nonEllParity N w 1 (p ^ n) -
    if 2 ≤ n then
      (p : ℂ) * nonEllParity N w p (p ^ (n - 2))
    else 0

/-- Let `N ≥ 3`, let `m ≥ 1` and `s ≥ 1` be coprime to `N`, and let `ξ` be supported on matrices of
determinant `m` and satisfy properties (A), (B) and (C) of Popa–Zagier. Then the trace of
`opVParity N w (hk (pScal s) * ξ)` on `VModParity N w` is
`-s^w ∑_{|t| ≤ 2m} symTrace w t m HNsParity N w s t m + nonEllParity N w s m`. -/
theorem trace_opVParity
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N)
    (ξ : HeckeAlg)
    (hS : SupportedDet m ξ)
    (hA : PropA m ξ)
    (hB : PropB ξ)
    (hC : PropC m ξ) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * ξ)) =
      (s : ℂ) ^ w *
        -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) *
            HNsParity N w s t m +
        nonEllParity N w s m := by
  rw [trace_opVParity_class N hN w m hm1 hm
    s hs1 hs ξ hS hA hB hC]
  simp only [nonEllParity]
  ring

end RamanujanPeterssonNebentypus
