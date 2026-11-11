module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux7

/-!
# `2 · fixN N M` as the number of primitive solutions of `v · M = ±v`

For `N ≥ 3`, `2 · fixN N M` is the number of primitive `v ∈ (ZMod N)²` with `v · M = v` plus the
number with `v · M = -v`.

## Main results

* `two_fixN_bdtr`: `2 · fixN N M = #{v : v · M = v} + #{v : v · M = -v}` over primitive `v`, for
  `N ≥ 3`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

open Classical in
/-- For `N ≥ 3`, `2 · fixN N M` is the number of primitive `v` with `v · M = v` plus the number of
primitive `v` with `v · M = -v`. -/
theorem two_fixN_bdtr (N : ℕ) [NeZero N] (hN : 3 ≤ N) (M : Mat2) :
    2 * fixN N M = #{v : PVec N | addOrderOf v = N ∧ rowAct N v M = v} +
      #{v : PVec N | addOrderOf v = N ∧ rowAct N v M = -v} := by
  have hS : Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)) =
      Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ rowAct N v M = v) ∪
      Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ rowAct N v M = -v) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  have hdisj : Disjoint (Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ rowAct N v M = v))
      (Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ rowAct N v M = -v)) := by
    rw [Finset.disjoint_filter]
    rintro v _ ⟨h0, h1⟩ ⟨_, h2⟩
    exact neg_ne_self_bdtr N hN h0 (h2.symm.trans h1)
  have hev : 2 ∣ (Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v))).card := by
    apply even_card_neg_bdtr
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨h0, h1 | h1⟩ := hv
    · refine ⟨⟨by rw [addOrderOf_neg]; exact h0, Or.inl ?_⟩, neg_ne_self_bdtr N hN h0⟩
      rw [rowAct_neg_vec, h1]
    · refine ⟨⟨by rw [addOrderOf_neg]; exact h0, Or.inr ?_⟩, neg_ne_self_bdtr N hN h0⟩
      rw [rowAct_neg_vec, h1]
  unfold fixN
  rw [Nat.mul_div_cancel' hev, hS, Finset.card_union_of_disjoint hdisj]

end RamanujanPeterssonGeneral
