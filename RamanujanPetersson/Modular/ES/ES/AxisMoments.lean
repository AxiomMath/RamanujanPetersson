module

public import RamanujanPetersson.Modular.ES.ES.AxisMain

/-!
# Moments of `Δ(is)` and the period function on the imaginary axis

The moments `∫_0^∞ Δ(is) sʲ ds` are positive for `j ≤ 10` (as `Δ(is) > 0`), and
`∫_0^∞ Δ(is) (s - t)¹⁰ ds` is the polynomial `∑_{j ≤ 10} (10 choose j) (-t)^{10-j} Mom j` in `t`.

## Main definitions

* `Mom`: the moment `∫_0^∞ Δ(is) sʲ ds`.

## Main results

* `Mom_pos`: `Mom j > 0` for `j ≤ 10`.
* `integral_Dr_expand`: the binomial expansion of `∫_0^∞ Δ(is) (s - t)¹⁰ ds`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open MeasureTheory Set

/-- The moments `∫_0^∞ Δ(is) sʲ ds`. -/
def Mom (j : ℕ) : ℝ := ∫ s in Ioi 0, s ^ j * Dr s

/-- `Mom j > 0` for `j ≤ 10`. -/
theorem Mom_pos (j : ℕ) (hj : j ≤ 10) : 0 < Mom j := by
  unfold Mom
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Function.support (fun s : ℝ => s ^ j * Dr s) ∩ Ioi 0 = Ioi 0 := by
      ext s
      constructor
      · exact fun h => h.2
      · intro hs
        refine ⟨?_, hs⟩
        have hs' : 0 < s := hs
        exact (mul_pos (pow_pos hs' j) (Dr_pos s hs')).ne'
    rw [this]
    simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    have hs' : 0 < s := hs
    exact (mul_pos (pow_pos hs' j) (Dr_pos s hs')).le
  · exact integrableOn_Ioi_zero j hj

/-- `∫_0^∞ Δ(is) (s - t)¹⁰ ds = ∑_{j ≤ 10} (10 choose j) (-t)^{10-j} Mom j`. -/
theorem integral_Dr_expand (t : ℝ) :
    ∫ s in Ioi 0, Dr s * (s - t) ^ 10 =
      ∑ j ∈ Finset.range 11, (Nat.choose 10 j : ℝ) * (-t) ^ (10 - j) * Mom j := by
  have hexp : ∀ s : ℝ, Dr s * (s - t) ^ 10 =
      ∑ j ∈ Finset.range 11, (Nat.choose 10 j : ℝ) * (-t) ^ (10 - j) * (s ^ j * Dr s) := by
    intro s
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul]
    rfl
  · intro j hj
    exact (integrableOn_Ioi_zero j (by have := Finset.mem_range.mp hj; omega)).const_mul _

end RamanujanPetersson
