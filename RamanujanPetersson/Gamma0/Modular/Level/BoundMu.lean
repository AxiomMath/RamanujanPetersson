module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.BoundMuAux3

/-!
# The mean fixed-point count `muN`

`muN N A D = (1/N) ∑_{0 ≤ b < N} fixN N [[A, b], [0, D]]`. The count `fixN` of an upper triangular
matrix is unchanged by `b ↦ b + j (A - D)` (conjugation by `[[1, j], [0, 1]]`) and by `b ↦ b + N`;
for `N ≥ 3`, `s` a unit mod `N` and `d ≤ a`,
`∑_{b < a - d} fixN N (s [[a, b], [0, d]]) = (a - d) muN N (s a) (s d)`. For `N ≥ 3`,
`muN N A D = muN N D A`.

## Main definitions

* `muN N A D`: the mean `(1/N) ∑_{0 ≤ b < N} fixN N [[A, b], [0, D]]`.

## Main results

* `fixN_congr`: `fixN N M` depends only on `M` mod `N`.
* `fixN_shift`: `fixN N [[A, B + j (A - D)], [0, D]] = fixN N [[A, B], [0, D]]`.
* `sum_fixN_range`: `∑_{b < a - d} fixN N (s [[a, b], [0, d]]) = (a - d) muN N (s a) (s d)` for
  `N ≥ 3`, `s` a unit mod `N` and `d ≤ a`.
* `muN_nonneg_le`: `0 ≤ muN N A D ≤ N²`.
* `muN_symm`: `muN N A D = muN N D A` for `N ≥ 3`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- The mean `(1/N) ∑_{0 ≤ b < N} fixN N [[A, b], [0, D]]` of the fixed-point counts of the upper
triangular matrices `[[A, b], [0, D]]`. -/
def muN (N : ℕ) [NeZero N] (A D : ℤ) : ℚ :=
  (∑ b ∈ Finset.range N, (fixN N !![A, (b : ℤ); 0, D] : ℚ)) / N

/-- The count `fixN N M` depends only on `M` mod `N`. -/
theorem fixN_congr (N : ℕ) [NeZero N] {M M' : Mat2} (h : matN N M = matN N M') :
    fixN N M = fixN N M' := fixN_congr_bdmu N h

/-- `fixN N [[A, B + j (A - D)], [0, D]] = fixN N [[A, B], [0, D]]`: the two matrices are conjugate
by `[[1, j], [0, 1]]`. -/
theorem fixN_shift (N : ℕ) [NeZero N] (A B D j : ℤ) :
    fixN N !![A, B + j * (A - D); 0, D] = fixN N !![A, B; 0, D] := fixN_shift_bdmu N A B D j

/-- For `N ≥ 3`, `s` a unit mod `N` and `d ≤ a`,
`∑_{b < a - d} fixN N (s [[a, b], [0, d]]) = (a - d) muN N (s a) (s d)`. -/
theorem sum_fixN_range (N : ℕ) [NeZero N] (hN : 3 ≤ N) (s a d : ℕ) (hs : IsUnit ((s : ℕ) : ZMod N))
    (hda : d ≤ a) :
    ∑ b ∈ Finset.range (a - d), (fixN N ((s : ℤ) • !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℚ) =
      ((a : ℚ) - d) * muN N ((s : ℤ) * a) ((s : ℤ) * d) := by
  set A : ℤ := (s : ℤ) * a
  set D : ℤ := (s : ℤ) * d
  let F : ℤ → ℚ := fun B => (fixN N !![A, B; 0, D] : ℚ)
  have hF : ∀ b b' : ℤ, (b : ZMod N) = (b' : ZMod N) → F b = F b' := by
    intro b b' h
    simp only [F]
    rw [fixN_congr_bdmu N (M' := !![A, b'; 0, D])]
    rw [matN_upper_bdmu, matN_upper_bdmu, h]
  have e : ∀ b : ℕ, (fixN N ((s : ℤ) • !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℚ) = F ((s : ℤ) * b) := by
    intro b; simp only [F, fixN_upper_smul_bdmu]; rfl
  simp only [e]
  have hN : ∀ n : ℕ, F ((s : ℤ) * ((n + N : ℕ) : ℤ)) = F ((s : ℤ) * n) := by
    intro n; apply hF; push_cast; simp
  have hL : ∀ n : ℕ, F ((s : ℤ) * ((n + (a - d) : ℕ) : ℤ)) = F ((s : ℤ) * n) := by
    intro n
    have : (s : ℤ) * ((n + (a - d) : ℕ) : ℤ) = (s : ℤ) * n + 1 * (A - D) := by
      push_cast [Nat.cast_sub hda]; simp only [A, D]; ring
    simp only [F]; rw [this]
    exact_mod_cast fixN_shift_bdmu N A ((s : ℤ) * n) D 1
  have hp := sum_range_periodic_bdmu (fun n : ℕ => F ((s : ℤ) * n)) (a - d) N hL hN
  have hNpos : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold muN
  rw [← sum_scaled_bdmu N s hs F hF] at *
  simp only [F] at *
  rw [Nat.cast_sub hda] at hp
  field_simp
  linarith

/-- `0 ≤ muN N A D ≤ N²`. -/
theorem muN_nonneg_le (N : ℕ) [NeZero N] (A D : ℤ) : 0 ≤ muN N A D ∧ muN N A D ≤ (N : ℚ) ^ 2 := by
  unfold muN
  have hN : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  constructor
  · positivity
  · rw [div_le_iff₀ hN]
    calc _ ≤ ∑ b ∈ Finset.range N, ((N : ℚ) ^ 2) :=
          Finset.sum_le_sum fun b _ => by exact_mod_cast fixN_le_bdmu N _
      _ = _ := by simp; ring

/-- For `N ≥ 3`, `muN N A D = muN N D A`. -/
theorem muN_symm (N : ℕ) [NeZero N] (hN : 3 ≤ N) (A D : ℤ) : muN N A D = muN N D A := by
  unfold muN
  rw [sum_fixN_upper_symm_bdmu hN]

end RamanujanPeterssonGeneral
