module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux8

/-!
# The diagonal sum of `pushB_bdtr N M ∘ projB_bdtr N` as an average of `fixN`

For `M ∈ M₂(ℤ)`, `k ∈ ZMod N` and `ε = ±1`, a primitive `x` satisfies `x · M = ε (x · T^k)` if and
only if `x · (M T^(-k)) = ε x`. For `N ≥ 3`, the diagonal sum
`∑_z pushB_bdtr N M (projB_bdtr N δ_z) z` over `z ∈ (ZMod N)²`, with `δ_z = Pi.single z 1`, is
`(1/N) ∑_{k ∈ ZMod N} fixN N (M T^(-k))`.

## Main results

* `count_k_bdtr`: for fixed `k`, the primitive solutions `x` of `x · M = ±(x · T^k)` are counted by
  the primitive solutions `v` of `v · (M · TnB_bdtr k.val) = ±v`.
* `sum_proj_push_bdtr`: the diagonal sum equals `(1/N) ∑_{k ∈ ZMod N} fixN N (M · TnB_bdtr k.val)`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

open Classical in
/-- For `k ∈ ZMod N`, the number of primitive `x` with `x · T^k = x · M` plus the number with
`-(x · T^k) = x · M` equals the number of primitive `v` with `v · (M · TnB_bdtr k.val) = v` plus
the number with `v · (M · TnB_bdtr k.val) = -v`. -/
theorem count_k_bdtr (N : ℕ) [NeZero N] (M : Mat2) (k : ZMod N) :
    (∑ x : PVec N, if addOrderOf x = N then
        ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
          (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0)) else 0) =
      (#{v : PVec N | addOrderOf v = N ∧ rowAct N v (M * TnB_bdtr k.val) = v} : ℂ) +
      (#{v : PVec N | addOrderOf v = N ∧ rowAct N v (M * TnB_bdtr k.val) = -v} : ℂ) := by
  have e1 : ∀ x : PVec N, (sigB_bdtr N k x = rowAct N x M) ↔
      rowAct N x (M * TnB_bdtr k.val) = x := by
    intro x
    rw [rowAct_mul, eq_comm, eq_sig_iff_bdtr]
  have e2 : ∀ x : PVec N, (-sigB_bdtr N k x = rowAct N x M) ↔
      rowAct N x (M * TnB_bdtr k.val) = -x := by
    intro x
    rw [rowAct_mul, eq_comm, ← sigB_neg_bdtr, eq_sig_iff_bdtr]
  simp only [e1, e2]
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : addOrderOf x = N <;> simp [h]

open Classical in
/-- For `N ≥ 3`, `∑_z pushB_bdtr N M (projB_bdtr N (Pi.single z 1)) z` equals
`(1/N) ∑_{k ∈ ZMod N} fixN N (M · TnB_bdtr k.val)`. -/
theorem sum_proj_push_bdtr (N : ℕ) [NeZero N] (hN : 3 ≤ N) (M : Mat2) :
    ∑ z : PVec N, pushB_bdtr N M (projB_bdtr N (Pi.single z 1)) z =
      (1 / (N : ℂ)) * ∑ k : ZMod N, (fixN N (M * TnB_bdtr k.val) : ℂ) := by
  simp only [pushB_bdtr, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ F : PVec N → PVec N → ℂ,
      ∑ z : PVec N, ∑ x ∈ Finset.univ.filter (fun x => rowAct N x M = z), F z x =
        ∑ x : PVec N, F (rowAct N x M) x := by
    intro F
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  rw [h1 (fun z x => projB_bdtr N (Pi.single z 1) x)]
  simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  have h2 : ∀ x : PVec N, (if addOrderOf x = N then (1 / (2 * (N : ℂ))) * ∑ k : ZMod N,
      ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
        (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0)) else 0) =
      ∑ k : ZMod N, (1 / (2 * (N : ℂ))) * (if addOrderOf x = N then
        ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
          (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0)) else 0) := by
    intro x
    by_cases h : addOrderOf x = N
    · simp [h, Finset.mul_sum]
    · simp [h]
  simp only [h2]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, count_k_bdtr]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hk : ∀ k : ZMod N, (#{v : PVec N | addOrderOf v = N ∧ rowAct N v (M * TnB_bdtr k.val) = v} : ℂ) +
      (#{v : PVec N | addOrderOf v = N ∧ rowAct N v (M * TnB_bdtr k.val) = -v} : ℂ) =
      2 * (fixN N (M * TnB_bdtr k.val) : ℂ) := by
    intro k
    have h := two_fixN_bdtr N hN (M * TnB_bdtr k.val)
    exact_mod_cast h.symm
  simp_rw [hk]
  rw [← Finset.mul_sum]
  field_simp

end RamanujanPeterssonGeneral
