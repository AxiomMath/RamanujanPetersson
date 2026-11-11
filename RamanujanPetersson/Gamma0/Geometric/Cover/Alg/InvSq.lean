module

public import Mathlib

/-!
# A bound on sums of inverse squares of primes dividing `M`

## Main results

* `sum_inv_sq_Icc_le`: `∑_{n=2}^{M} 1/n² ≤ 1 - 1/M` for `M ≥ 1`.
* `sum_sq_div_lt`: `∑_{ℓ ∈ S} (M/ℓ)² < M²` for a set `S` of primes dividing `M ≥ 1`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

/-- `∑_{n=2}^{M} 1/n² ≤ 1 - 1/M` for `M ≥ 1`. -/
theorem sum_inv_sq_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 2 M, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 - 1 / (M : ℚ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hM' : (1 : ℚ) ≤ M := by exact_mod_cast hM
    push_cast
    have : (1 : ℚ) / ((M : ℚ) + 1) ^ 2 ≤ 1 / (M : ℚ) - 1 / ((M : ℚ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- If `S` is a set of distinct primes dividing `M ≥ 1`, then `∑ (M/ℓ)² < M²`. -/
theorem sum_sq_div_lt (M : ℕ) (hM : 1 ≤ M) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime ∧ ℓ ∣ M) :
    ∑ ℓ ∈ S, (M / ℓ) ^ 2 < M ^ 2 := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have h1 : ∑ ℓ ∈ S, (((M / ℓ : ℕ) : ℚ)) ^ 2 = (M : ℚ) ^ 2 * ∑ ℓ ∈ S, (1 : ℚ) / (ℓ : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    obtain ⟨hp, hd⟩ := hS ℓ hℓ
    have : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Nat.cast_div hd this]
    field_simp
  have h2 : ∑ ℓ ∈ S, (1 : ℚ) / (ℓ : ℚ) ^ 2 ≤ ∑ n ∈ Finset.Icc 2 M, (1 : ℚ) / (n : ℚ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => by
      obtain ⟨hp, hd⟩ := hS ℓ hℓ
      exact Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_of_dvd hM hd⟩) (fun _ _ _ => by positivity)
  have h3 := sum_inv_sq_Icc_le M hM
  have h4 : (0 : ℚ) < 1 / (M : ℚ) := by positivity
  have : (∑ ℓ ∈ S, (((M / ℓ : ℕ) : ℚ)) ^ 2) < (M : ℚ) ^ 2 := by
    rw [h1]
    have : ∑ ℓ ∈ S, (1 : ℚ) / (ℓ : ℚ) ^ 2 < 1 := by linarith
    nlinarith [pow_pos hM' 2]
  exact_mod_cast this

end RamanujanPeterssonGeneral
