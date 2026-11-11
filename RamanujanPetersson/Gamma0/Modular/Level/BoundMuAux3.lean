module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundMuAux2

/-!
# Symmetry of the summed fixed-point counts of upper triangular matrices

For `N ≥ 3`, `∑_{b < N} fixN N [[A, b], [0, D]] = ∑_{b < N} fixN N [[D, b], [0, A]]`. For `N ≥ 3`,
`2 fixN N M` is the number of primitive `v` with `v · M = v` plus the number with `v · M = -v`; and
for `c ∈ ZMod N`, the number of pairs `(v, b)` with `v` primitive, `b < N` and
`v · [[A, b], [0, D]] = c v` is `Tcnt_bdmu N (A - c) (D - c)`.

## Main definitions

* `Ecnt_bdmu N M c`: the number of primitive `v ∈ (ZMod N)²` with `v · M = c v` (mod `N`).

## Main results

* `two_fixN_bdmu`: `2 fixN N M = Ecnt_bdmu N M 1 + Ecnt_bdmu N M (-1)` for `N ≥ 3`.
* `sum_range_Ecnt_bdmu`: `∑_{b < N} Ecnt_bdmu N [[A, b], [0, D]] c = Tcnt_bdmu N (A - c) (D - c)`.
* `sum_fixN_upper_symm_bdmu`: for `N ≥ 3`, the sums `∑_{b < N} fixN N [[A, b], [0, D]]` and
  `∑_{b < N} fixN N [[D, b], [0, A]]` are equal.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open Finset RamanujanPetersson

section

variable {N : ℕ} [NeZero N]


/-- `v · [[A, B], [0, D]] = c v` (mod `N`) if and only if `(A - c) v₀ = 0` and
`B v₀ + (D - c) v₁ = 0`, where `v = (v₀, v₁)`. -/
theorem rowAct_upper_iff_bdmu (A B D : ℤ) (v : PVec N) (c : ZMod N) :
    rowAct N v !![A, B; 0, D] = c • v ↔
      ((A : ZMod N) - c) * v 0 = 0 ∧ (B : ZMod N) * v 0 + ((D : ZMod N) - c) * v 1 = 0 := by
  unfold rowAct
  rw [matN_upper_bdmu]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    exact ⟨by linear_combination h0, by linear_combination h1⟩
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; linear_combination h0
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; linear_combination h1

/-- The number of primitive `v ∈ (ZMod N)²` (`addOrderOf v = N`) with `v · M = c v` (mod `N`), as
an element of `ℚ`. -/
def Ecnt_bdmu (N : ℕ) [NeZero N] (M : Mat2) (c : ZMod N) : ℚ :=
  ∑ v : PVec N, if addOrderOf v = N ∧ rowAct N v M = c • v then (1 : ℚ) else 0

/-- For `N ≥ 3`, a primitive `v ∈ (ZMod N)²` satisfies `v ≠ -v`. -/
theorem ne_neg_bdmu (hN : 3 ≤ N) (v : PVec N) (hv : addOrderOf v = N) : v ≠ -v := by
  intro h
  have h2 : 2 • v = 0 := by rw [two_nsmul]; nth_rewrite 1 [h]; simp
  have := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hv] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- For `N ≥ 3`, `2 fixN N M = Ecnt_bdmu N M 1 + Ecnt_bdmu N M (-1)`. -/
theorem two_fixN_bdmu (hN : 3 ≤ N) (M : Mat2) :
    2 * (fixN N M : ℚ) = Ecnt_bdmu N M 1 + Ecnt_bdmu N M (-1) := by
  classical
  set S : Finset (PVec N) := univ.filter
    (fun v => addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)) with hS
  have hfix : fixN N M = S.card / 2 := by
    unfold fixN; rw [hS]
  have hsum : Ecnt_bdmu N M 1 + Ecnt_bdmu N M (-1) = (S.card : ℚ) := by
    unfold Ecnt_bdmu
    rw [← Finset.sum_add_distrib, hS, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : addOrderOf v = N
    · by_cases h1 : rowAct N v M = v
      · have h2 : ¬ rowAct N v M = -v := fun h2 => ne_neg_bdmu hN v hv (h1.symm.trans h2)
        simp [hv, h1, h2, ne_neg_bdmu hN v hv]
      · by_cases h2 : rowAct N v M = -v <;> simp [hv, h1, h2, ne_neg_bdmu hN v hv, (ne_neg_bdmu hN v hv).symm]
    · simp [hv]
  have heven : Even S.card := by
    rw [← ZMod.natCast_eq_zero_iff_even]
    have : ∑ v ∈ S, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun v _ => -v) (fun v _ => by decide) ?_ ?_ ?_
      · intro v hv _
        have := ne_neg_bdmu hN v (mem_filter.1 hv).2.1
        exact fun h => this h.symm
      · intro v hv
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
        refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
        · rw [addOrderOf_neg]; exact h1
        · unfold rowAct at h2 ⊢
          rcases h2 with h | h
          · left; rw [Matrix.neg_vecMul, h]
          · right; rw [Matrix.neg_vecMul, h]
      · intro v _; simp
    simpa using this
  rw [hfix, hsum]
  have := Nat.two_mul_div_two_of_even heven
  exact_mod_cast this

/-- `∑_{v ∈ (ZMod N)²} F v = ∑_{x₀ ∈ ZMod N} ∑_{x₁ ∈ ZMod N} F ![x₀, x₁]`. -/
theorem sum_pvec_bdmu (F : PVec N → ℚ) : ∑ v : PVec N, F v = ∑ x0 : ZMod N, ∑ x1 : ZMod N, F ![x0, x1] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 => ZMod N) _ _ fun v => ?_
  congr 1
  ext i; fin_cases i <;> simp [piFinTwoEquiv]

/-- The number of pairs `(β, v) ∈ ZMod N × (ZMod N)²` with `v = (v₀, v₁)` primitive, `a v₀ = 0` and
`β v₀ + d v₁ = 0` is `Tcnt_bdmu N a d`. -/
theorem Pcnt_eq_bdmu (a d : ZMod N) :
    ∑ β : ZMod N, ∑ v : PVec N,
      (if addOrderOf v = N ∧ a * v 0 = 0 ∧ β * v 0 + d * v 1 = 0 then (1 : ℚ) else 0) =
    Tcnt_bdmu N a d := by
  rw [Finset.sum_comm, sum_pvec_bdmu]
  unfold Tcnt_bdmu
  refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => ?_
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun β => ?_
  simp only [Equiv.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, prim_iff_bdmu]
  have : (-β) * x0 = d * x1 ↔ β * x0 + d * x1 = 0 := by
    constructor <;> intro h <;> linear_combination (-1 : ZMod N) * h
  simp only [this]

/-- `∑_{b < N} Ecnt_bdmu N [[A, b], [0, D]] c = Tcnt_bdmu N (A - c) (D - c)`. -/
theorem sum_range_Ecnt_bdmu (A D : ℤ) (c : ZMod N) :
    ∑ b ∈ Finset.range N, Ecnt_bdmu N !![A, (b : ℤ); 0, D] c =
      Tcnt_bdmu N ((A : ZMod N) - c) ((D : ZMod N) - c) := by
  rw [← Pcnt_eq_bdmu, ← sum_range_zmod_bdmu N (fun β => ∑ v : PVec N,
    if addOrderOf v = N ∧ ((A : ZMod N) - c) * v 0 = 0 ∧ β * v 0 + ((D : ZMod N) - c) * v 1 = 0
      then (1 : ℚ) else 0)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold Ecnt_bdmu
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [rowAct_upper_iff_bdmu]
  simp

/-- For `N ≥ 3`, `∑_{b < N} fixN N [[A, b], [0, D]] = ∑_{b < N} fixN N [[D, b], [0, A]]`. -/
theorem sum_fixN_upper_symm_bdmu (hN : 3 ≤ N) (A D : ℤ) :
    ∑ b ∈ Finset.range N, (fixN N !![A, (b : ℤ); 0, D] : ℚ) =
      ∑ b ∈ Finset.range N, (fixN N !![D, (b : ℤ); 0, A] : ℚ) := by
  have key : ∀ A D : ℤ, 2 * ∑ b ∈ Finset.range N, (fixN N !![A, (b : ℤ); 0, D] : ℚ) =
      Tcnt_bdmu N ((A : ZMod N) - 1) ((D : ZMod N) - 1) +
        Tcnt_bdmu N ((A : ZMod N) - (-1)) ((D : ZMod N) - (-1)) := by
    intro A D
    rw [Finset.mul_sum]
    simp only [two_fixN_bdmu hN, Finset.sum_add_distrib, sum_range_Ecnt_bdmu]
  have h := key A D
  have h' := key D A
  rw [Tcnt_symm_bdmu, Tcnt_symm_bdmu (a := ((A : ZMod N) - (-1)))] at h
  linarith

end

end RamanujanPeterssonGeneral
