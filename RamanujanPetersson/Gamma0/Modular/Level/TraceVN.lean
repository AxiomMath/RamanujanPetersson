module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.TraceVNAux

/-!
# The trace on `VN`

For `N ≥ 3`, `w` even and `ξ` supported on a determinant prime to `N`, the trace of `ξ` on `VN N w`
is `∑_M ξ(M) · symTrace w (tr M) (det M) · fixN N M`. The space `VN` has the basis
`Xⁱ ⊗ (δ_x + δ_{-x})` over the pairs `{x, -x}` of primitive vectors; `M` permutes the pairs, and a
fixed pair contributes `tr(M | ℂ[X]_{≤ w}) = symTrace w (tr M) (det M)`.

## Main results

* `trace_restrict_VN`: the trace formula on `VN`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset RamanujanPeterssonGeneral.TrVN

/-- For `N ≥ 3`, `w` even and `ξ` supported on a determinant `m` prime to `N`, the trace of `ξ` on
`VN N w` is `∑_{M ∈ supp ξ} ξ(M) · symTrace w (tr M) (det M) · fixN N M`. -/
theorem trace_restrict_VN (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) :
    LinearMap.trace ℂ (VN N w) (restrictOp (VN N w) (algActN N w ξ)) =
      ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) * (symTrace w M.trace M.det : ℂ) * (fixN N M : ℂ) := by
  have hunit : ∀ M ∈ ξ.coeff.support, IsUnit ((M.det : ℤ) : ZMod N) := by
    intro M hM
    rw [hS M hM, Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime m N).2 hm
  have hM : ∀ M ∈ ξ.coeff.support, ∀ x ∈ VN N w, actN N w M x ∈ VN N w :=
    fun M hM x hx => actN_mem_VN N w hw M (hunit M hM) x hx
  have hξ : ∀ x ∈ VN N w, algActN N w ξ x ∈ VN N w := by
    intro x hx
    simp only [algActN, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun M hMs => Submodule.smul_mem _ _ (hM M hMs x hx)
  have happ : ∀ (f : FunN N →ₗ[ℂ] FunN N) (h : ∀ x ∈ VN N w, f x ∈ VN N w) (x : VN N w),
      ((restrictOp (VN N w) f x : VN N w) : FunN N) = f x := by
    intro f h x
    simp [restrictOp, dite_eq_left h]
  have hres : restrictOp (VN N w) (algActN N w ξ) =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) • restrictOp (VN N w) (actN N w M) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [happ _ hξ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
      algActN]
    refine Finset.sum_congr rfl fun M hMs => ?_
    rw [happ _ (hM M hMs)]
  rw [hres, map_sum]
  refine Finset.sum_congr rfl fun M hMs => ?_
  rw [map_smul, restrictOp, dite_eq_left (hM M hMs), trace_restrict_actN N w hw M (hunit M hMs) _,
    sum_Kfull N hN M, smul_eq_mul]
  ring

end RamanujanPeterssonGeneral
