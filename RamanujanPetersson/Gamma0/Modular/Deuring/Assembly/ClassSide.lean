module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.HNsSum
public import RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.PartsAux
public import RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.IccSum

/-!
# The class-number side at traces prime to `p`

For `N ≥ 3`, a prime `p`, `q = pⁿ` and a trace `t` with `p ∤ t`, writing `D = 4q - t²` and
`H' = hurwitzPrim`:
`ellN N p n t = ½ ∑_{f² ∣ D} H'(D/f²) (fixPlus N (ordMat t q f) + fixPlus N (ordMat (-t) q f))`.

## Main results

* `ellN_eq_half_sum`: the formula above.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- For `N ≥ 3`, a prime `p` and `p ∤ t`, with `D = 4pⁿ - t²`: `ellN N p n t` is `½` times the sum
over the natural numbers `1 ≤ f ≤ D` with `f² ∣ D` of
`hurwitzPrim (D / f²) * (fixPlus N (ordMat t (p ^ n) f) + fixPlus N (ordMat (-t) (p ^ n) f))`. -/
theorem ellN_eq_half_sum (N : ℕ) [NeZero N] (hN : 3 ≤ N) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    (ellN N p n t : ℚ) = (1 / 2) *
      ∑ f ∈ (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
          (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2),
        hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          ((fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
  rw [ellN_eq_HNs_of_not_dvd N p n t ht]
  by_cases hD : 0 < 4 * (p : ℤ) ^ n - t ^ 2
  · have e : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ n := by push_cast; rfl
    have h1 := HNs_one_eq_sum N t (p ^ n) (by rw [e]; exact hD)
    rw [e] at h1
    rw [h1, sum_Icc_int_eq_nat (4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => f ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / f ^ 2) * (fixN N (ordMat t (p ^ n) f) : ℚ)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    simp only [mem_filter, mem_Icc] at hf
    rw [fixN_eq_half N hN]
    by_cases hm : ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) % 4 = 0 ∨
        ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) % 4 = 3
    · rw [fixPlus_neg_ordMat N t (p ^ n) ((f : ℕ) : ℤ) (by exact_mod_cast hf.1.1) (by rw [e]; exact hD)
        hf.2 hm]
      ring
    · rw [hurwitzPrim_eq_zero_of_mod _ (by omega)]; simp
  · rw [HNs_eq_zero_of_nonpos N 1 t (p ^ n) (by push_cast; omega)]
    have : (4 * (p : ℤ) ^ n - t ^ 2).toNat = 0 := by omega
    rw [this]
    simp

end RamanujanPeterssonGeneral
