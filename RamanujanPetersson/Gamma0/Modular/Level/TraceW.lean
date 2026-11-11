module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWCN

/-!
# The trace on `VMod = WN / CN`

For `N ≥ 3`, `w` even, `m, s ≥ 1` prime to `N`, and `ξ` supported on determinant `m` with
properties (A) and (B) of Popa–Zagier, the trace of `ξ' = [sI] ξ` on `VMod N w = WN / CN` is
`tr(ξ' | VN) - bdryTr N w s m`, plus `σ₁(m) - ∑_M ξ(M)` when `w = 0`. It is
`tr(ξ' | WN) - tr(ξ' | CN)`, where `tr(ξ' | WN) = tr(ξ' | VN) - [w = 0] ∑_M ξ(M)`
(`trace_WN_eq_trw`) and `tr(ξ' | CN) = bdryTr N w s m - [w = 0] σ₁(m)` (`trace_CN_eq_trw`).

## Main results

* `trace_opV_eq`: the trace formula on `VMod N w`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- Equal endomorphisms preserving `p` induce maps on `M ⧸ p` with equal traces. -/
theorem trace_mapQ_congr_trw {M : Type*} [AddCommGroup M] [Module ℂ M] (p : Submodule ℂ M)
    (F F' : M →ₗ[ℂ] M) (h : F = F') (hF : p ≤ p.comap F) (hF' : p ≤ p.comap F') :
    LinearMap.trace ℂ (M ⧸ p) (p.mapQ p F hF) = LinearMap.trace ℂ (M ⧸ p) (p.mapQ p F' hF') := by
  subst h; rfl

/-- For `N ≥ 3`, `w` even, `m, s ≥ 1` prime to `N`, and `ξ` supported on determinant `m` with
properties (A) and (B): `tr([sI] ξ | VMod N w)` equals
`tr([sI] ξ | VN) - bdryTr N w s m + [w = 0] (σ₁(m) - ∑_M ξ(M))`. -/
theorem trace_opV_eq (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ) (hB : PropB ξ) :
    LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * ξ)) =
      LinearMap.trace ℂ (VN N w) (restrictOp (VN N w) (algActN N w (hk (pScal s) * ξ))) -
        bdryTr N w s m +
        if w = 0 then (ArithmeticFunction.sigma 1 m : ℂ) - ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ)
        else 0 := by
  haveI := finiteDimensional_VN_trw N w
  haveI : FiniteDimensional ℂ (WN N w) := Submodule.finiteDimensional_of_le (WN_le_VN_trw N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hW : ∀ Φ ∈ WN N w, f Φ ∈ WN N w := scal_mem_WN_trw N w hw m hm s hs ξ hS hB
  have hC : ∀ Φ ∈ CN N w, f Φ ∈ CN N w := scal_mem_CN_trw N w hw m hm1 hm s hs ξ hS hA
  have hr := restrictOp_eq_trw (WN N w) f hW
  have hle : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) f) := by
    rw [hr]; exact fun x hx => hC x.1 hx
  have hle' : CNW N w ≤ (CNW N w).comap (f.restrict hW) := fun x hx => hC x.1 hx
  have hop : LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * ξ)) =
      LinearMap.trace ℂ (WN N w ⧸ CNW N w) ((CNW N w).mapQ (CNW N w) (f.restrict hW) hle') := by
    unfold opV
    rw [dite_eq_left hle]
    exact trace_mapQ_congr_trw _ _ _ hr _ _
  have hsplit := trace_eq_restrict_add_mapQ (CNW N w) (f.restrict hW) hle'
  have hCNW := trace_comap_eq_trw (CN_le_WN N w hw) f hW hC
  have hWN := trace_WN_eq_trw N w hw m hm s hs ξ hS hB
  have hCN := trace_CN_eq_trw N w hw m hm1 hm s hs ξ hS hA
  rw [restrictOp_eq_trw _ f hW] at hWN
  rw [restrictOp_eq_trw _ f hC] at hCN
  rw [hop]
  have e : LinearMap.trace ℂ (WN N w ⧸ CNW N w) ((CNW N w).mapQ (CNW N w) (f.restrict hW) hle') =
      LinearMap.trace ℂ (WN N w) (f.restrict hW) -
        LinearMap.trace ℂ (CNW N w) ((f.restrict hW).restrict hle') := by
    rw [hsplit]; ring
  rw [e]
  have e2 : LinearMap.trace ℂ (CNW N w) ((f.restrict hW).restrict hle') =
      LinearMap.trace ℂ (CN N w) (f.restrict hC) := hCNW
  rw [e2, hWN, hCN]
  have hcs : ((coeffSum_trw ξ : ℚ) : ℂ) = ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) := by
    simp [coeffSum_trw]
  by_cases hw0 : w = 0
  · rw [ite_eq_left hw0, ite_eq_left hw0, ite_eq_left hw0, hcs]; ring
  · rw [ite_eq_right hw0, ite_eq_right hw0, ite_eq_right hw0]; ring

end RamanujanPeterssonGeneral
