module

public import RamanujanPetersson.Geometric.CoreLemmas.Frob

/-!
# Frobenius traces and eigenvalues of `Sym^{2m} ⊗ det^{-m}`

Let `G` be a `2 × 2` matrix with characteristic polynomial `X² - aX + q`, with roots `α`, `β` in
`ℂ`, and let `S` be a matrix whose characteristic polynomial has the roots `αⁱ β^(2m-i) / (αβ)^m`,
`0 ≤ i ≤ 2m` (the eigenvalues of `Sym^{2m} ⊗ det^{-m}` at `G`). Then
`tr S · q^m = symTrace (2m) a q`, and under the Hasse bound `a² ≤ 4q` every eigenvalue of `S` has
absolute value `1`.

## Main results

* `trace_mul_pow_eq_symTrace_gen`: `tr S · q^m = symTrace (2m) a q`.
* `norm_eq_one_of_root_gen`: the eigenvalues of `S` have absolute value `1`.
* `map_alternating_sum_eq`: an alternating sum of three power sums as a difference of power sums.
-/

@[expose] public section

open Polynomial

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

variable {K : Type*} [Field K]

/-- Let `G` have characteristic polynomial `X² - aX + q` with `q > 0`, and suppose that whenever
its image under `φ` is `(X - α)(X - β)`, the image of the characteristic polynomial of `S` is
`∏_{i ≤ 2m} (X - αⁱ β^(2m-i) / (αβ)^m)`. Then `φ (tr S) · q^m = symTrace (2m) a q`. -/
theorem trace_mul_pow_eq_symTrace_gen (φ : K →+* ℂ) (m : ℕ) (G : Matrix (Fin 2) (Fin 2) K)
    (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hG : G.charpoly = Polynomial.X ^ 2 - C (a : K) * Polynomial.X + C (q : K))
    (hS : ∀ α β : ℂ, G.charpoly.map φ = (Polynomial.X - C α) * (Polynomial.X - C β) →
      S.charpoly.map φ =
        ∏ i ∈ Finset.range (2 * m + 1),
          (Polynomial.X - C (α ^ i * β ^ (2 * m - i) / (α * β) ^ m))) :
    φ S.trace * (q : ℂ) ^ m = (symTrace (2 * m) a q : ℂ) := by
  obtain ⟨α, β, h1, h2, h⟩ := exists_roots_of_charpoly φ G a q (by simpa using hG)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have := map_trace_eq_sum_of_charpoly φ S _ (hS α β h)
  rw [this, symTrace_eq_sum (2 * m) a q α β (by simpa using h1) (by simpa using h2), h2,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  field_simp

/-- Under the hypotheses of `trace_mul_pow_eq_symTrace_gen` and the Hasse bound `a² ≤ 4q`, every
root of the image under `φ` of the characteristic polynomial of `S` has absolute value `1`. -/
theorem norm_eq_one_of_root_gen (φ : K →+* ℂ) (m : ℕ) (G : Matrix (Fin 2) (Fin 2) K)
    (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hHasse : a ^ 2 ≤ 4 * (q : ℤ))
    (hG : G.charpoly = Polynomial.X ^ 2 - C (a : K) * Polynomial.X + C (q : K))
    (hS : ∀ α β : ℂ, G.charpoly.map φ = (Polynomial.X - C α) * (Polynomial.X - C β) →
      S.charpoly.map φ =
        ∏ i ∈ Finset.range (2 * m + 1),
          (Polynomial.X - C (α ^ i * β ^ (2 * m - i) / (α * β) ^ m)))
    (z : ℂ) (hz : (S.charpoly.map φ).IsRoot z) : ‖z‖ = 1 := by
  obtain ⟨α, β, h1, h2, h⟩ := exists_roots_of_charpoly φ G a q (by simpa using hG)
  rw [hS α β h, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, hi, hz⟩ := hz
  have hz : z = α ^ i * β ^ (2 * m - i) / (α * β) ^ m := by simpa [sub_eq_zero] using hz
  have hR : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast hHasse
  have hα : ‖α‖ ^ 2 = q :=
    norm_sq_eq_of_hasse α β a q (by simpa using h1) (by simpa using h2) hR
  have hβ : ‖β‖ ^ 2 = q :=
    norm_sq_eq_of_hasse β α a q (by rw [add_comm]; simpa using h1)
      (by rw [mul_comm]; simpa using h2) hR
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have heq : ‖α‖ = ‖β‖ := by
    have := hα.trans hβ.symm
    nlinarith [norm_nonneg α, norm_nonneg β]
  have hαpos : 0 < ‖α‖ := by
    rcases (norm_nonneg α).eq_or_lt with h0 | h0
    · rw [← h0] at hα; nlinarith
    · exact h0
  have hi' : i ≤ 2 * m := by simpa [Nat.lt_succ_iff] using hi
  rw [hz, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, norm_mul, ← heq]
  rw [← pow_add, Nat.add_sub_cancel' hi']
  have : (‖α‖ * ‖α‖) ^ m = ‖α‖ ^ (2 * m) := by rw [← sq, ← pow_mul]
  rw [this, div_self (by positivity)]

/-- `∑_{x ∈ S} (c x)ⁿ = cⁿ ∑_{x ∈ S} xⁿ` for a multiset `S` of complex numbers. -/
theorem sum_map_pow_map_mul_left (c : ℂ) (S : Multiset ℂ) (n : ℕ) :
    (((S.map (c * ·)).map (· ^ n)).sum) = c ^ n * (S.map (· ^ n)).sum := by
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
  simp [mul_pow]

/-- If `S = ∑_{i=0}^{2} (-1)ⁱ T i` and `φ (T i) = ∑_{γ ∈ R i} γⁿ` for all `i`, then
`φ S = ∑_{γ ∈ R 0 + R 2} γⁿ - ∑_{γ ∈ R 1} γⁿ`. -/
theorem map_alternating_sum_eq (φ : K →+* ℂ) (n : ℕ) (T : ℕ → K) (S : K) (R : ℕ → Multiset ℂ)
    (hS : S = ∑ i ∈ Finset.range 3, (-1 : K) ^ i * T i)
    (hT : ∀ i, φ (T i) = ((R i).map (· ^ n)).sum) :
    φ S = (((R 0 + R 2).map (· ^ n)).sum) - ((R 1).map (· ^ n)).sum := by
  rw [hS]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul, map_neg, map_one,
    map_pow, zero_add, hT, Multiset.map_add, Multiset.sum_add]
  ring

end RamanujanPeterssonGeneral
