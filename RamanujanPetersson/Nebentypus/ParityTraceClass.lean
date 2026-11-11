module

public import RamanujanPetersson.Nebentypus.ParityClassSum
public import RamanujanPetersson.Nebentypus.ParityClassKernel
public import RamanujanPetersson.Gamma0.Modular.Level.Eps

/-!
# The trace formula on `VModParity`, by conjugacy classes

Let `N ≥ 3`, let `m ≥ 1` and `s ≥ 1` be coprime to `N`, and let `ξ` be supported on matrices of
determinant `m` and satisfy properties (A), (B) and (C) of Popa–Zagier. The trace of
`opVParity N w ([sI] ξ)` on `VModParity N w` is
`s^w (-∑_{|t| ≤ 2m} symTrace w t m HNsParity N w s t m + hypNParity N w s m + scalNParity N w s m)`
minus `bdryTrParity N w s m`, plus `σ₁(m) - epsN m` when `w = 0`.

## Main results

* `trace_opVParity_class`: the trace formula above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

/-- Let `N ≥ 3`, let `m ≥ 1` and `s ≥ 1` be coprime to `N`, and let `ξ` be supported on matrices of
determinant `m` and satisfy properties (A), (B) and (C) of Popa–Zagier. Then the trace of
`opVParity N w (hk (pScal s) * ξ)` on `VModParity N w` is
`s^w (-∑_{|t| ≤ 2m} symTrace w t m HNsParity N w s t m + hypNParity N w s m + scalNParity N w s m)`
minus `bdryTrParity N w s m`, plus `σ₁(m) - epsN m` when `w = 0`. -/
theorem trace_opVParity_class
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
        (-∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
            (symTrace w t m : ℂ) *
              HNsParity N w s t m +
          hypNParity N w s m +
          scalNParity N w s m) -
        bdryTrParity N w s m +
        if w = 0 then
          (ArithmeticFunction.sigma 1 m : ℂ) -
            (epsN m : ℂ)
        else 0 := by
  rw [trace_opVParity_class_raw N w m hm1 hm
    s hs1 hs ξ hS hA hB]
  have hclass :
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) *
          gfunParity N w m s M =
        -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
            (symTrace w t m : ℂ) * HNsParity N w s t m +
          hypNParity N w s m + scalNParity N w s m := by
    simpa only [gfunParity, mul_assoc] using
      sum_coeff_fixNParity N hN w m hm1 s ξ hS hC
  rw [hclass]
  have he :
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) =
        (epsN m : ℂ) := by
    rw [← sum_coeff_eq_epsN m hm1 ξ hS hC]
    push_cast
    rfl
  rw [he]

end RamanujanPeterssonNebentypus
