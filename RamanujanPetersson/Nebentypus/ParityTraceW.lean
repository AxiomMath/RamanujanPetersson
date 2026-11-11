module

public import RamanujanPetersson.Nebentypus.ParityTraceWCN
public import RamanujanPetersson.Gamma0.Modular.Level.TraceW

/-!
# The trace of `[sI] ξ` on `VModParity`

Let `m ≥ 1` and `s` be coprime to `N`, and let `ξ` be supported on matrices of determinant `m` and
satisfy properties (A) and (B) of Popa–Zagier. The trace of `opVParity N w ([sI] ξ)` on
`VModParity N w = WNParity N w ⧸ CNWParity N w` is its trace on `VNParity N w`, minus
`bdryTrParity N w s m`, plus `σ₁(m) - ∑_M ξ(M)` when `w = 0`.

## Main results

* `trace_opVParity_eq`: the trace formula above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

/-- Let `m ≥ 1` and `s` be coprime to `N`, and let `ξ` be supported on matrices of determinant `m`
and satisfy properties (A) and (B) of Popa–Zagier. Then the trace of
`opVParity N w (hk (pScal s) * ξ)` on `VModParity N w` is the trace of
`algActN N w (hk (pScal s) * ξ)` on `VNParity N w`, minus `bdryTrParity N w s m`, plus
`σ₁(m) - ∑_M ξ(M)` when `w = 0`. -/
theorem trace_opVParity_eq (N : ℕ) [NeZero N] (w m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ)
    (hB : PropB ξ) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * ξ)) =
      LinearMap.trace ℂ (VNParity N w)
          (restrictOp (VNParity N w)
            (algActN N w (hk (pScal s) * ξ))) -
        bdryTrParity N w s m +
        if w = 0 then
          (ArithmeticFunction.sigma 1 m : ℂ) -
            ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ)
        else 0 := by
  haveI := finiteDimensional_VNParity N w
  haveI : FiniteDimensional ℂ (WNParity N w) :=
    Submodule.finiteDimensional_of_le (WNParity_le_VNParity N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hW : ∀ Φ ∈ WNParity N w, f Φ ∈ WNParity N w :=
    scal_mem_WNParity N w m hm s hs ξ hS hB
  have hC : ∀ Φ ∈ CNParity N w, f Φ ∈ CNParity N w :=
    scal_mem_CNParity N w m hm1 hm s hs ξ hS hA
  have hr := restrictOp_eq_trw (WNParity N w) f hW
  have hle : CNWParity N w ≤
      (CNWParity N w).comap
        (restrictOp (WNParity N w) f) := by
    rw [hr]
    exact fun x hx => hC x.1 hx
  have hle' : CNWParity N w ≤
      (CNWParity N w).comap (f.restrict hW) :=
    fun x hx => hC x.1 hx
  have hop :
      LinearMap.trace ℂ (VModParity N w)
          (opVParity N w (hk (pScal s) * ξ)) =
        LinearMap.trace ℂ (WNParity N w ⧸ CNWParity N w)
          ((CNWParity N w).mapQ (CNWParity N w)
            (f.restrict hW) hle') := by
    unfold opVParity
    rw [dite_eq_left hle]
    exact trace_mapQ_congr_trw _ _ _ hr _ _
  have hsplit :=
    trace_eq_restrict_add_mapQ (CNWParity N w) (f.restrict hW) hle'
  have hCNW := trace_comap_eq_trw (CNParity_le_WNParity N w) f hW hC
  have hWN := trace_WNParity_eq N w m hm s hs ξ hS hB
  have hCN := trace_CNParity_eq N w m hm1 hm s hs ξ hS hA
  rw [restrictOp_eq_trw _ f hW] at hWN
  rw [restrictOp_eq_trw _ f hC] at hCN
  rw [hop]
  have he :
      LinearMap.trace ℂ (WNParity N w ⧸ CNWParity N w)
          ((CNWParity N w).mapQ (CNWParity N w)
            (f.restrict hW) hle') =
        LinearMap.trace ℂ (WNParity N w) (f.restrict hW) -
          LinearMap.trace ℂ (CNWParity N w)
            ((f.restrict hW).restrict hle') := by
    rw [hsplit]
    ring
  rw [he]
  have he2 :
      LinearMap.trace ℂ (CNWParity N w)
          ((f.restrict hW).restrict hle') =
        LinearMap.trace ℂ (CNParity N w) (f.restrict hC) := hCNW
  rw [he2, hWN, hCN]
  have hcs : ((coeffSum_trw ξ : ℚ) : ℂ) =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) := by
    simp [coeffSum_trw]
  by_cases hw0 : w = 0
  · rw [ite_eq_left hw0, ite_eq_left hw0, ite_eq_left hw0, hcs]
    ring
  · rw [ite_eq_right hw0, ite_eq_right hw0, ite_eq_right hw0]
    ring

end RamanujanPeterssonNebentypus
