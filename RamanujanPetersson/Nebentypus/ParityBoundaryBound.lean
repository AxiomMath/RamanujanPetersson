module

public import RamanujanPetersson.Nebentypus.ParityClassKernel
public import RamanujanPetersson.Gamma0.Modular.Level.BoundNonEll

/-!
# Size bounds for the signed fixed-point counts

For `N ≥ 3`, the signed fixed-point count `fixNParity N w M` is bounded in norm by the unsigned
count `fixN N M`, hence by `N²`. The same bound `N²` holds for the mean `muNParity N w A D` of
these counts over the upper triangular matrices `[[A, b], [0, D]]`, `0 ≤ b < N`.

## Main definitions

* `muNParity N w A D`: the mean `(1/N) ∑_{0 ≤ b < N} fixNParity N w [[A, b], [0, D]]`.

## Main results

* `norm_fixNParity_le_fixN`: `‖fixNParity N w M‖ ≤ fixN N M`.
* `norm_fixNParity_le`: `‖fixNParity N w M‖ ≤ N²`.
* `norm_muNParity_le`: `‖muNParity N w A D‖ ≤ N²`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Finset
open RamanujanPeterssonGeneral

/-- `‖centralScalar w‖ = 1`. -/
lemma norm_centralScalar (w : ℕ) :
    ‖centralScalar w‖ = 1 := by
  simp [centralScalar]

/-- For `N ≥ 3`, `‖fixNParity N w M‖ ≤ fixN N M`. -/
theorem norm_fixNParity_le_fixN
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (M : Mat2) :
    ‖fixNParity N w M‖ ≤ (fixN N M : ℝ) := by
  have htwo := two_fixN_bdtr N hN M
  have hcast :
      2 * (fixN N M : ℝ) =
        (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
    exact_mod_cast htwo
  rw [fixNParity, norm_div]
  have hnum :
      ‖(fixNPos N M : ℂ) +
          centralScalar w * (fixNNeg N M : ℂ)‖ ≤
        (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
    calc
      ‖(fixNPos N M : ℂ) +
          centralScalar w * (fixNNeg N M : ℂ)‖
          ≤ ‖(fixNPos N M : ℂ)‖ +
              ‖centralScalar w * (fixNNeg N M : ℂ)‖ :=
        norm_add_le _ _
      _ = (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
        rw [norm_mul, norm_centralScalar]
        simp
  have htwoNorm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwoNorm]
  nlinarith

/-- For `N ≥ 3`, `‖fixNParity N w M‖ ≤ N ^ 2`. -/
theorem norm_fixNParity_le
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (M : Mat2) :
    ‖fixNParity N w M‖ ≤ (N : ℝ) ^ 2 := by
  refine (norm_fixNParity_le_fixN N hN w M).trans ?_
  have hfix : fixN N M ≤ N ^ 2 := by
    unfold fixN
    calc
      _ ≤ _ := Nat.div_le_self _ _
      _ ≤ Fintype.card (PVec N) := Finset.card_le_univ _
      _ = N ^ 2 := by simp [PVec, ZMod.card]
  exact_mod_cast hfix

/-- The mean `(1/N) ∑_{0 ≤ b < N} fixNParity N w [[A, b], [0, D]]` of the signed fixed-point counts
of the upper triangular matrices `[[A, b], [0, D]]`. -/
def muNParity
    (N : ℕ) [NeZero N] (w : ℕ) (A D : ℤ) : ℂ :=
  (∑ b ∈ Finset.range N,
      fixNParity N w !![A, (b : ℤ); 0, D]) / N

/-- For `N ≥ 3`, `‖muNParity N w A D‖ ≤ N ^ 2`. -/
theorem norm_muNParity_le
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (A D : ℤ) :
    ‖muNParity N w A D‖ ≤ (N : ℝ) ^ 2 := by
  unfold muNParity
  rw [norm_div]
  have hsum :=
    norm_sum_le (Finset.range N)
      (fun b => fixNParity N w !![A, (b : ℤ); 0, D])
  have hsum' :
      ∑ b ∈ Finset.range N,
          ‖fixNParity N w !![A, (b : ℤ); 0, D]‖ ≤
        (N : ℝ) * (N : ℝ) ^ 2 := by
    calc
      ∑ b ∈ Finset.range N,
          ‖fixNParity N w !![A, (b : ℤ); 0, D]‖
          ≤ ∑ _b ∈ Finset.range N, (N : ℝ) ^ 2 :=
        Finset.sum_le_sum fun b _ =>
          norm_fixNParity_le N hN w
            !![A, (b : ℤ); 0, D]
      _ = (N : ℝ) * (N : ℝ) ^ 2 := by
        simp
  have hNnorm : ‖(N : ℂ)‖ = (N : ℝ) := by
    simp
  rw [hNnorm]
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  calc
    ‖∑ b ∈ Finset.range N,
        fixNParity N w !![A, (b : ℤ); 0, D]‖ / (N : ℝ)
        ≤ ((N : ℝ) * (N : ℝ) ^ 2) / N := by
      gcongr
      exact hsum.trans hsum'
    _ = (N : ℝ) ^ 2 := by
      field_simp [ne_of_gt hNpos]

end RamanujanPeterssonNebentypus
