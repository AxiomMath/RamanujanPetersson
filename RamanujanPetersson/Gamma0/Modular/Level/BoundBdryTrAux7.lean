module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux6

/-!
# Inverse shears and the sign involution on `(ZMod N)²`

`TnB_bdtr j = [[1, -j], [0, 1]]` is `T^(-j)`, so `u = v · T^k` if and only if
`u · TnB_bdtr k.val = v`. For `N ≥ 3` no vector `v` of additive order `N` satisfies `-v = v`, and a
finite set of vectors closed under `v ↦ -v` without fixed points has even cardinality.

## Main definitions

* `TnB_bdtr`: the matrix `[[1, -j], [0, 1]]`.

## Main results

* `eq_sig_iff_bdtr`: `u = v · T^k ↔ u · TnB_bdtr k.val = v`.
* `neg_ne_self_bdtr`: `-v ≠ v` when `addOrderOf v = N ≥ 3`.
* `even_card_neg_bdtr`: a finite set closed under a fixed-point-free negation has even cardinality.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- The matrix `[[1, -j], [0, 1]] = T^(-j)`. -/
def TnB_bdtr (j : ℕ) : Mat2 := !![1, -(j : ℤ); 0, 1]

/-- `u · [[1, -j], [0, 1]] = (u 0, u 1 - j u 0)` (mod `N`). -/
theorem rowAct_TnB_bdtr (N : ℕ) (u : PVec N) (j : ℕ) :
    rowAct N u (TnB_bdtr j) = ![u 0, u 1 - j * u 0] := by
  ext i; fin_cases i <;> simp [rowAct, matN, TnB_bdtr, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] <;> ring

/-- `u = v · T^k` if and only if `u · TnB_bdtr k.val = v`, that is, `u · T^(-k) = v`. -/
theorem eq_sig_iff_bdtr (N : ℕ) [NeZero N] (k : ZMod N) (u v : PVec N) :
    u = sigB_bdtr N k v ↔ rowAct N u (TnB_bdtr k.val) = v := by
  rw [rowAct_TnB_bdtr]
  constructor
  · rintro rfl
    ext i; fin_cases i <;> simp [sigB_bdtr, ZMod.natCast_zmod_val]
  · rintro rfl
    ext i; fin_cases i <;> simp [sigB_bdtr, ZMod.natCast_zmod_val]

/-- For `N ≥ 3`, a vector `v ∈ (ZMod N)²` of additive order `N` satisfies `-v ≠ v`. -/
theorem neg_ne_self_bdtr (N : ℕ) (hN : 3 ≤ N) {v : PVec N} (hv : addOrderOf v = N) : -v ≠ v := by
  intro h
  have h2 : (2 : ℕ) • v = 0 := by rw [two_nsmul]; exact neg_eq_iff_add_eq_zero.1 h
  have := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hv] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- If a finite set `S ⊆ (ZMod N)²` satisfies `-v ∈ S` and `-v ≠ v` for every `v ∈ S`, then `S` has
even cardinality. -/
theorem even_card_neg_bdtr (N : ℕ) (S : Finset (PVec N)) (hS : ∀ v ∈ S, -v ∈ S ∧ -v ≠ v) :
    2 ∣ S.card := by
  classical
  have h : ((S.card : ℕ) : ZMod 2) = 0 := by
    have e : ((S.card : ℕ) : ZMod 2) = ∑ _v ∈ S, (1 : ZMod 2) := by simp
    rw [e]
    refine Finset.sum_involution (fun v _ => -v) ?_ ?_ ?_ ?_
    · intro v _; decide
    · intro v hv _; exact (hS v hv).2
    · intro v hv; exact (hS v hv).1
    · intro v _; simp
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

end RamanujanPeterssonGeneral
