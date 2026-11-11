module

public import RamanujanPetersson.Gamma0.Modular.Level.TraceW
public import RamanujanPetersson.Gamma0.Modular.Level.TraceVN
public import RamanujanPetersson.Gamma0.Modular.Level.ClassSum
public import RamanujanPetersson.Gamma0.Modular.Level.Eps
public import RamanujanPetersson.Modular.SymTraceHomog
public import RamanujanPetersson.Gamma0.Modular.Level.TraceAux

/-!
# The trace formula on `VMod`

For `N ≥ 3`, `w` even, `m, s ≥ 1` prime to `N`, and `ξ` supported on determinant `m` with
properties (A), (B) and (C) of Popa–Zagier, the trace of `[sI] ξ` on `VMod N w` is
`s^w · (-∑_{|t| ≤ 2m} symTrace w t m · HNs N s t m) + nonEll N w s m`.

## Main results

* `trace_opV`: the trace formula.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `N ≥ 3`, `w` even, `m, s ≥ 1` prime to `N`, and `ξ` supported on determinant `m` with
properties (A), (B) and (C): `tr([sI] ξ | VMod N w)` equals
`s^w · (-∑_{|t| ≤ 2m} symTrace w t m · HNs N s t m) + nonEll N w s m`. -/
theorem trace_opV (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ) (hB : PropB ξ) (hC : PropC m ξ) :
    LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * ξ)) =
      (s : ℂ) ^ w * -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) * (HNs N s t m : ℂ) + nonEll N w s m := by
  have hsm : (s ^ 2 * m).Coprime N := Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 hs) hm
  have hS' := supportedDet_hk_pScal_mul s m hs1 ξ hS
  rw [trace_opV_eq N hN w hw m hm1 hm s hs1 hs ξ hS hA hB,
    trace_restrict_VN N hN w hw (s ^ 2 * m) hsm _ hS',
    sum_support_hk_pScal_mul s hs1 ξ
      (fun M' c => (c : ℂ) * (symTrace w M'.trace M'.det : ℂ) * (fixN N M' : ℂ))]
  have key : ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) *
        (symTrace w ((s : ℤ) • M).trace ((s : ℤ) • M).det : ℂ) * (fixN N ((s : ℤ) • M) : ℂ) =
      (s : ℂ) ^ w * ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) *
        (symTrace w M.trace m : ℂ) * (fixN N ((s : ℤ) • M) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hd : ((s : ℤ) • M).det = ((s : ℤ) ^ 2 * m : ℤ) := by
      rw [Matrix.det_smul, hS M hM]; simp
    have ht : ((s : ℤ) • M).trace = (s : ℤ) * M.trace := by rw [Matrix.trace_smul, smul_eq_mul]
    rw [hd, ht, symTrace_mul_sq]
    push_cast
    ring
  have e' : ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) = (epsN m : ℂ) := by
    rw [← sum_coeff_eq_epsN m hm1 ξ hS hC]; push_cast; rfl
  rw [key, sum_coeff_fixN N hN w hw m hm1 s ξ hS hC, e']
  simp only [nonEll]
  split_ifs <;> ring

end RamanujanPeterssonGeneral
