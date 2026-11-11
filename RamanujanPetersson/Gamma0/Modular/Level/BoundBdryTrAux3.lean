module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux2

/-!
# `IndT` is isomorphic to the invariant functions `KB_bdtr`

`iotaB_bdtr N` maps `KB_bdtr N`, the functions on primitive vectors invariant under `T` and `-1`,
injectively into the `T`-invariant families `IndT N w`, and `rhoB_bdtr N` maps `IndT N w` into
`KB_bdtr N` with `iotaB_bdtr N (rhoB_bdtr N Q) = Q`. Hence `iotaB_bdtr N` restricts to a linear
isomorphism from `KB_bdtr N` onto `IndT N w`, with inverse `rhoB_bdtr N`.

## Main results

* `iotaB_mem_bdtr`: `iotaB_bdtr N` maps `KB_bdtr N` into `IndT N w`.
* `iotaB_inj_bdtr`: `iotaB_bdtr N` is injective on `KB_bdtr N`.
* `rhoB_mem_bdtr`: `rhoB_bdtr N` maps `IndT N w` into `KB_bdtr N`.
* `iotaB_rhoB_bdtr`: `iotaB_bdtr N (rhoB_bdtr N Q) = Q` for `Q ∈ IndT N w`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `c ∈ KB_bdtr N`, `iotaB_bdtr N c ∈ IndT N w`. -/
theorem iotaB_mem_bdtr (N : ℕ) [NeZero N] (w : ℕ) {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    iotaB_bdtr N c ∈ IndT N w := by
  classical
  have hV : iotaB_bdtr N c ∈ VN N w := by
    intro v
    refine ⟨?_, fun h => by simp [iotaB_apply_bdtr, h], ?_⟩
    · rw [iotaB_apply_bdtr]
      split_ifs
      · exact mem_degreeLT.2 ((degree_C_le).trans_lt (by exact_mod_cast Nat.succ_pos w))
      · exact zero_mem _
    · simp [iotaB_apply_bdtr, hc.2.2 v]
  refine ⟨hV, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  ext1 y
  obtain ⟨x, rfl⟩ : ∃ x, y = sigB_bdtr N 1 x := ⟨sigB_bdtr N (-1) y, by
    rw [sigB_sigB_bdtr]; simp [sigB_zero_bdtr]⟩
  rw [actN_matT_sig_bdtr, polyActW_shift_bdtr w matT (by simp [matT]) (by simp [matT])
    (by simp [matT]) _ (hV x).1]
  simp only [LinearMap.id_apply, iotaB_apply_bdtr, addOrderOf_sigB_bdtr, hc.2.1]
  split_ifs <;> simp

/-- `iotaB_bdtr N` is injective on `KB_bdtr N`. -/
theorem iotaB_inj_bdtr (N : ℕ) [NeZero N] {c c' : FnB_bdtr N} (hc : c ∈ KB_bdtr N)
    (hc' : c' ∈ KB_bdtr N) (h : iotaB_bdtr N c = iotaB_bdtr N c') : c = c' := by
  classical
  ext y
  by_cases hy : addOrderOf y = N
  · have := congrFun h y
    simpa [iotaB_apply_bdtr, hy] using this
  · rw [hc.1 y hy, hc'.1 y hy]

/-- For `Q ∈ IndT N w`, `rhoB_bdtr N Q ∈ KB_bdtr N`. -/
theorem rhoB_mem_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w) :
    rhoB_bdtr N Q ∈ KB_bdtr N := by
  refine ⟨fun y h => by simp [rhoB_apply_bdtr, (hQ.1 y).2.1 h], fun y => ?_, fun y => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, Q y = C a := ⟨_, IndT_const_bdtr N w hQ y⟩
    simp [rhoB_apply_bdtr, IndT_sig_bdtr N w hQ y, ha]
  · simp [rhoB_apply_bdtr, (hQ.1 y).2.2]

/-- For `Q ∈ IndT N w`, `iotaB_bdtr N (rhoB_bdtr N Q) = Q`. -/
theorem iotaB_rhoB_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w) :
    iotaB_bdtr N (rhoB_bdtr N Q) = Q := by
  classical
  ext1 y
  by_cases hy : addOrderOf y = N
  · simp only [iotaB_apply_bdtr, hy, ite_true, rhoB_apply_bdtr]
    exact (IndT_const_bdtr N w hQ y).symm
  · simp [iotaB_apply_bdtr, hy, (hQ.1 y).2.1 hy]

end RamanujanPeterssonGeneral
