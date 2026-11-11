module

public import RamanujanPetersson.Nebentypus.ParityTraceW
public import RamanujanPetersson.Nebentypus.ParityTraceVN
public import RamanujanPetersson.Gamma0.Modular.Level.TraceAux

/-!
# The trace of `[sI] ξ` on `VModParity`, in terms of the signed kernel

Let `m ≥ 1` and `s ≥ 1` be coprime to `N`, and let `ξ ∈ ℚ[M₂(ℤ)]` be supported on matrices of
determinant `m` and satisfy properties (A) and (B) of Popa–Zagier. The trace of
`opVParity N w ([sI] ξ)` on `VModParity N w` is the sum over `M` of
`ξ(M) (∑_y KfullParity N w (s M) y y) symTrace w (tr (s M)) (det (s M))`, minus
`bdryTrParity N w s m`, plus `σ₁(m) - ∑_M ξ(M)` when `w = 0`.

## Main results

* `trace_opVParity_raw`: the trace formula above.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
open ParityTrVN

/-- Let `m ≥ 1` and `s ≥ 1` be coprime to `N`, and let `ξ` be supported on matrices of determinant
`m` and satisfy properties (A) and (B) of Popa–Zagier. Then the trace of
`opVParity N w (hk (pScal s) * ξ)` on `VModParity N w` is the sum over `M` of
`ξ(M) (∑_y KfullParity N w (s M) y y) symTrace w (tr (s M)) (det (s M))`, minus
`bdryTrParity N w s m`, plus `σ₁(m) - ∑_M ξ(M)` when `w = 0`. -/
theorem trace_opVParity_raw
    (N : ℕ) [NeZero N] (w m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N)
    (ξ : HeckeAlg)
    (hS : SupportedDet m ξ)
    (hA : PropA m ξ)
    (hB : PropB ξ) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * ξ)) =
      (∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) *
          ((∑ y, KfullParity N w ((s : ℤ) • M) y y) *
            (symTrace w ((s : ℤ) • M).trace
              ((s : ℤ) • M).det : ℂ))) -
        bdryTrParity N w s m +
        if w = 0 then
          (ArithmeticFunction.sigma 1 m : ℂ) -
            ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ)
        else 0 := by
  have hsm : (s ^ 2 * m).Coprime N :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 hs) hm
  have hS' :=
    supportedDet_hk_pScal_mul s m hs1 ξ hS
  rw [trace_opVParity_eq N w m hm1 hm s hs ξ hS hA hB,
    trace_restrict_VNParity N w (s ^ 2 * m) hsm _ hS',
    sum_support_hk_pScal_mul s hs1 ξ
      (fun M' c =>
        (c : ℂ) *
          ((∑ y, KfullParity N w M' y y) *
            (symTrace w M'.trace M'.det : ℂ)))]

end RamanujanPeterssonNebentypus
