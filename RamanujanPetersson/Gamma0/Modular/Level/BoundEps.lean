module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz
public import RamanujanPetersson.Gamma0.Modular.Level.BoundEpsHyp

/-!
# `epsN m = -σ₁(m)`

For `m ≥ 1`, `∑_{|t| ≤ 2m} H_ext(4m - t²) = σ₁(m)`, where `H_ext = hurwitzExt` is the Hurwitz class
number extended to negative discriminants; hence `epsN m = -σ₁(m)`. Given the values of `H_ext` at
negative discriminants, this is equivalent to the Kronecker–Hurwitz class number relation
`∑_t H(4m - t²) = ∑_{d ∣ m} max(d, m/d)` (`RamanujanPetersson.sum_hurwitz_eq`).

## Main results

* `sum_hurwitzExt_eq`: `∑_{t = -2m}^{2m} hurwitzExt (4m - t²) = σ₁(m)` for `m ≥ 1`.
* `epsN_eq`: `epsN m = -σ₁(m)` for `m ≥ 1`.
* `sigma_prime_pow_combo`: `σ₁(pⁿ) - p σ₁(p^(n-2)) = pⁿ + 1` for `p` prime and `n ≥ 1`, the second
  term present only for `n ≥ 2`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `m ≥ 1`, `∑_{t = -2m}^{2m} hurwitzExt (4m - t²) = σ₁(m)`. -/
theorem sum_hurwitzExt_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m), hurwitzExt (4 * m - t ^ 2) =
      (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h1 := sum_hurwitz_eq m hm
  have h2 := sum_hurwitzExt_sub_w0_bdry m hm
  have h3 : ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m), hurwitzExt (4 * m - t ^ 2) =
      ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m), hurwitz (4 * m - t ^ 2) +
      ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m),
        (symTrace 0 t m : ℚ) * (hurwitzExt (4 * m - t ^ 2) - hurwitz (4 * m - t ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [symTrace]
  rw [h3, h1, h2]
  have h4 : ∑ d ∈ m.divisors, ((max d (m / d) : ℕ) : ℚ) + ∑ d ∈ m.divisors, ((min d (m / d) : ℕ) : ℚ) =
      2 * (ArithmeticFunction.sigma 1 m : ℚ) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ d ∈ m.divisors, ((max d (m / d) : ℕ) : ℚ) + ((min d (m / d) : ℕ) : ℚ) =
        (d : ℚ) + ((m / d : ℕ) : ℚ) := by
      intro d _; rw [← Nat.cast_add, max_add_min]; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Nat.sum_div_divisors m (fun d => (d : ℚ)),
      ArithmeticFunction.sigma_apply]
    push_cast; ring
  have h5 : ∑ d ∈ m.divisors, (max (d : ℚ) ((m : ℚ) / d)) = ∑ d ∈ m.divisors, ((max d (m / d) : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Nat.dvd_of_mem_divisors hd
    push_cast
    rw [Nat.cast_div hd' (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
  simp only [minDivSum] at *
  push_cast at *
  rw [h5]
  simp only [pow_one] at *
  linarith

/-- For `m ≥ 1`, `epsN m = -σ₁(m)`. -/
theorem epsN_eq (m : ℕ) (hm : 1 ≤ m) : epsN m = -(ArithmeticFunction.sigma 1 m : ℚ) := by
  unfold epsN
  rw [sum_hurwitzExt_eq m hm]

/-- For `p` prime and `n ≥ 1`, `σ₁(pⁿ) - p σ₁(p^(n-2)) = pⁿ + 1` in `ℂ`, the second term present
only for `n ≥ 2`. -/
theorem sigma_prime_pow_combo (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 (p ^ n) : ℂ) -
        (if 2 ≤ n then (p : ℂ) * (ArithmeticFunction.sigma 1 (p ^ (n - 2)) : ℂ) else 0) =
      (p : ℂ) ^ n + 1 := by
  have hs : ∀ k : ℕ, (ArithmeticFunction.sigma 1 (p ^ k) : ℂ) = ∑ j ∈ Finset.range (k + 1), (p : ℂ) ^ j := by
    intro k
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    push_cast
    simp
  by_cases h2 : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2, Nat.add_sub_cancel, hs, hs, Finset.sum_range_succ' _ (k + 2),
      Finset.mul_sum, Finset.sum_range_succ _ (k + 1)]
    simp only [pow_succ, pow_zero]
    ring_nf
  · have : n = 1 := by omega
    subst this
    rw [ite_eq_right h2, hs]
    simp [Finset.sum_range_succ]
    ring

end RamanujanPeterssonGeneral
