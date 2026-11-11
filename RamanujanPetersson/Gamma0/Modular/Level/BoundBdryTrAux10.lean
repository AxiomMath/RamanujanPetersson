module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux9
public import RamanujanPetersson.Gamma0.Modular.Level.BoundMu

/-!
# The sum of `fixN` over the shears of an upper triangular matrix

If `A` is a unit mod `N`, the sum of `fixN N ([[A, B], [0, D]] T^(-k))` over `k ∈ ZMod N` is
`N · muN N A D`, where `muN N A D = (1/N) ∑_{b < N} fixN N [[A, b], [0, D]]`.

## Main results

* `sum_zmod_range_bdtr`: `∑_{r : ZMod N} F r.val = ∑_{b < N} F b`.
* `sum_fixN_shift_bdtr`: for `A` a unit mod `N`,
  `∑_{k : ZMod N} fixN N ([[A, B], [0, D]] · TnB_bdtr k.val) = N · muN N A D`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- `∑_{r : ZMod N} F r.val = ∑_{b < N} F b` for `F : ℕ → ℚ`. -/
theorem sum_zmod_range_bdtr (N : ℕ) [NeZero N] (F : ℕ → ℚ) (hF : ∀ r : ZMod N, F r.val = F (r.val)) :
    ∑ r : ZMod N, F r.val = ∑ b ∈ Finset.range N, F b := by
  refine Finset.sum_nbij' (fun r : ZMod N => r.val) (fun b : ℕ => (b : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_range.2 (ZMod.val_lt r)
  · intro b _; exact Finset.mem_univ _
  · intro r _; simp
  · intro b hb; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hb)
  · intro r _; rfl

/-- If `A` is a unit mod `N`, then
`∑_{k : ZMod N} fixN N ([[A, B], [0, D]] · TnB_bdtr k.val) = N · muN N A D`. -/
theorem sum_fixN_shift_bdtr (N : ℕ) [NeZero N] (A B D : ℕ) (hA : IsUnit (A : ZMod N)) :
    ∑ k : ZMod N, (fixN N (!![(A : ℤ), (B : ℤ); 0, (D : ℤ)] * TnB_bdtr k.val) : ℚ) =
      N * muN N (A : ℤ) (D : ℤ) := by
  have step1 : ∀ k : ZMod N, (fixN N (!![(A : ℤ), (B : ℤ); 0, (D : ℤ)] * TnB_bdtr k.val) : ℚ) =
      (fixN N !![(A : ℤ), ((((B : ZMod N) - k * A).val : ℕ) : ℤ); 0, (D : ℤ)] : ℚ) := by
    intro k
    congr 1
    apply fixN_congr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matN, TnB_bdtr, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_zmod_val] <;> ring
  simp_rw [step1]
  have hbij : Function.Bijective (fun k : ZMod N => (B : ZMod N) - k * A) := by
    apply Finite.injective_iff_bijective.1
    intro k k' h
    simp only [sub_right_inj] at h
    exact (hA.mul_left_inj).1 h
  rw [Fintype.sum_bijective _ hbij (fun k => (fixN N !![(A : ℤ), ((((B : ZMod N) - k * A).val : ℕ) : ℤ); 0, (D : ℤ)] : ℚ)) (fun r : ZMod N => (fixN N !![(A : ℤ), ((r.val : ℕ) : ℤ); 0, (D : ℤ)] : ℚ)) (fun k => rfl)]
  rw [sum_zmod_range_bdtr N (fun b => (fixN N !![(A : ℤ), ((b : ℕ) : ℤ); 0, (D : ℤ)] : ℚ)) (fun _ => rfl)]
  unfold muN
  have : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

end RamanujanPeterssonGeneral
