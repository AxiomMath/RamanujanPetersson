module

public import RamanujanPetersson.EllipticSums

/-!
# Elementary properties of `symTrace`

`symTrace k a q` is the complete homogeneous sum `∑_{i=0}^k αⁱ β^(k-i)` for `α + β = a`, `α β = q`;
for even `k` it is invariant under `a ↦ -a`, and under the Hasse bound `a² ≤ 4q` it is at most
`(k + 1) q^(k/2)` in absolute value.

## Main results

* `symTrace_eq_sum`: `symTrace k a q = ∑_{i=0}^k αⁱ β^(k-i)` for `α + β = a`, `α β = q`.
* `symTrace_neg_of_even`: `symTrace k (-a) q = symTrace k a q` for even `k`.
* `abs_symTrace_le`: `|symTrace k a q| ≤ (k + 1) q^(k/2)` when `0 ≤ q` and `a² ≤ 4q`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- `symTrace k a q = ∑_{i=0}^k αⁱ β^(k-i)` whenever `α + β = a` and `α β = q` in `ℂ`. -/
theorem symTrace_eq_sum (k : ℕ) (a q : ℤ) (α β : ℂ) (hs : α + β = a) (hp : α * β = q) :
    (symTrace k a q : ℂ) = ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i) := by
  have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 2), α ^ i * β ^ (k + 1 - i)
      = β * ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i) + α ^ (k + 1) := by
    intro k
    rw [Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have : k + 1 - i = (k - i) + 1 := by have := Finset.mem_range.1 hi; omega
      rw [this]; ring
    · simp
  have key : ∀ k : ℕ, (symTrace k a q : ℂ) = ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i) ∧
      (symTrace (k + 1) a q : ℂ) = ∑ i ∈ Finset.range (k + 2), α ^ i * β ^ (k + 1 - i) := by
    intro k
    induction k with
    | zero => simp [symTrace, Finset.sum_range_succ, ← hs, add_comm]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : (symTrace (k + 2) a q : ℂ) = a * symTrace (k + 1) a q - q * symTrace k a q := by
        simp [symTrace]
      rw [e, ih.1, ih.2, ← hs, ← hp, h1 (k + 1), h1 k]
      ring
  exact (key k).1

/-- For even `k`, `symTrace k (-a) q = symTrace k a q`. -/
theorem symTrace_neg_of_even (k : ℕ) (hk : Even k) (a q : ℤ) :
    symTrace k (-a) q = symTrace k a q := by
  obtain ⟨m, rfl⟩ := hk
  have key : ∀ n : ℕ, symTrace n (-a) q = (-1) ^ n * symTrace n a q := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [symTrace]
    | one => simp [symTrace]
    | more n ih1 ih2 =>
      simp only [symTrace]
      rw [ih1, ih2]; ring
  rw [key]; simp [← two_mul, pow_mul]

/-- If `0 ≤ q` and `a² ≤ 4q`, then `|symTrace k a q| ≤ (k + 1) q^(k/2)`. -/
theorem abs_symTrace_le (k : ℕ) (a q : ℤ) (hq : 0 ≤ q) (ha : a ^ 2 ≤ 4 * q) :
    |(symTrace k a q : ℝ)| ≤ (k + 1) * (q : ℝ) ^ ((k : ℝ) / 2) := by
  set s : ℝ := Real.sqrt (4 * q - a ^ 2) with hsdef
  have hs2 : s ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := by
    rw [hsdef, Real.sq_sqrt]
    have : ((a : ℝ)) ^ 2 ≤ 4 * q := by exact_mod_cast ha
    linarith
  set α : ℂ := ((a : ℂ) + s * Complex.I) / 2
  set β : ℂ := ((a : ℂ) - s * Complex.I) / 2
  have hsum : α + β = (a : ℂ) := by simp only [α, β]; ring
  have hprod : α * β = (q : ℂ) := by
    have h : (s : ℂ) ^ 2 = 4 * (q : ℂ) - (a : ℂ) ^ 2 := by exact_mod_cast hs2
    simp only [α, β]
    linear_combination (1 / 4 : ℂ) * h + (-(s : ℂ) ^ 2 / 4) * Complex.I_sq
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hαn : ‖α‖ = Real.sqrt q := by
    rw [← Real.sqrt_sq (norm_nonneg α), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [α, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im]
    norm_num
    nlinarith [hs2]
  have hβn : ‖β‖ = Real.sqrt q := by
    rw [← Real.sqrt_sq (norm_nonneg β), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [β, Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im]
    norm_num
    nlinarith [hs2]
  have h := symTrace_eq_sum k a q α β hsum hprod
  have hb : |(symTrace k a q : ℝ)| = ‖(symTrace k a q : ℂ)‖ := by
    rw [← Complex.ofReal_intCast]; simp []
  rw [hb, h]
  calc ‖∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)‖
      ≤ ∑ i ∈ Finset.range (k + 1), ‖α ^ i * β ^ (k - i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (k + 1), Real.sqrt q ^ k := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [norm_mul, norm_pow, norm_pow, hαn, hβn, ← pow_add]
        congr 1; have := Finset.mem_range.1 hi; omega
    _ = (k + 1) * (q : ℝ) ^ ((k : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul hq']
        push_cast; ring_nf

end RamanujanPetersson
