module

public import RamanujanPetersson.Geometric.CoreLemmas.Algebra
public import RamanujanPetersson.EllipticCurve.SymTrace

/-!
# Traces and eigenvalues of `Sym¹⁰ ⊗ det⁻⁵`

Let `G ∈ M₂(K)` have characteristic polynomial `X² - aX + q`, and let `S ∈ M₁₁(K)` have
characteristic polynomial `∏_{i ≤ 10} (X - αⁱ β^(10-i) / (αβ)⁵)` in `ℂ`, where `α`, `β` are the
complex roots of that of `G`. Then `tr S · q⁵ = symTrace 10 a q`, and under the Hasse bound
`a² ≤ 4q` every complex eigenvalue of `S` has norm `1`.

## Main results

* `trace_mul_pow_eq_symTrace`: `φ(tr S) · q⁵ = symTrace 10 a q`.
* `norm_eq_one_of_root`: under `a² ≤ 4q`, every root of `φ(charpoly S)` has norm `1`.
-/

@[expose] public section

open Polynomial

namespace RamanujanPetersson

variable {K : Type*} [Field K]

/-- If `charpoly G = X² - aX + q`, then `φ(charpoly G) = (X - α)(X - β)` with `α + β = a` and
`αβ = q`. -/
theorem exists_roots_of_charpoly (φ : K →+* ℂ) (G : Matrix (Fin 2) (Fin 2) K) (a q : ℤ)
    (hG : G.charpoly = Polynomial.X ^ 2 - C (a : K) * Polynomial.X + C (q : K)) :
    ∃ α β : ℂ, α + β = a ∧ α * β = q ∧
      G.charpoly.map φ = (Polynomial.X - C α) * (Polynomial.X - C β) := by
  obtain ⟨α, β, h1, h2, h⟩ := exists_factor_quadratic (a : ℂ) (q : ℂ)
  have hmap : G.charpoly.map φ = Polynomial.X ^ 2 - C (a : ℂ) * Polynomial.X + C (q : ℂ) := by
    rw [hG]; simp
  exact ⟨α, β, h1, h2, hmap.trans h⟩

/-- If `charpoly G = X² - aX + q` with `q > 0`, and
`φ(charpoly S) = ∏_{i ≤ 10} (X - αⁱ β^(10-i) / (αβ)⁵)` whenever `φ(charpoly G) = (X - α)(X - β)`,
then `φ(tr S) · q⁵ = symTrace 10 a q`. -/
theorem trace_mul_pow_eq_symTrace (φ : K →+* ℂ) (G : Matrix (Fin 2) (Fin 2) K)
    (S : Matrix (Fin 11) (Fin 11) K) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hG : G.charpoly = Polynomial.X ^ 2 - C (a : K) * Polynomial.X + C (q : K))
    (hS : ∀ α β : ℂ, G.charpoly.map φ = (Polynomial.X - C α) * (Polynomial.X - C β) →
      S.charpoly.map φ =
        ∏ i ∈ Finset.range 11, (Polynomial.X - C (α ^ i * β ^ (10 - i) / (α * β) ^ 5))) :
    φ S.trace * (q : ℂ) ^ 5 = (symTrace 10 a q : ℂ) := by
  obtain ⟨α, β, h1, h2, h⟩ := exists_roots_of_charpoly φ G a q (by simpa using hG)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have := map_trace_eq_sum_of_charpoly φ S _ (hS α β h)
  rw [this, symTrace_eq_sum 10 a q α β (by simpa using h1) (by simpa using h2), h2,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  field_simp

/-- Under the hypotheses of `trace_mul_pow_eq_symTrace` and the Hasse bound `a² ≤ 4q`, every root
of `φ(charpoly S)` has norm `1`. -/
theorem norm_eq_one_of_root (φ : K →+* ℂ) (G : Matrix (Fin 2) (Fin 2) K)
    (S : Matrix (Fin 11) (Fin 11) K) (a : ℤ) (q : ℕ) (hq : 0 < q) (hHasse : a ^ 2 ≤ 4 * (q : ℤ))
    (hG : G.charpoly = Polynomial.X ^ 2 - C (a : K) * Polynomial.X + C (q : K))
    (hS : ∀ α β : ℂ, G.charpoly.map φ = (Polynomial.X - C α) * (Polynomial.X - C β) →
      S.charpoly.map φ =
        ∏ i ∈ Finset.range 11, (Polynomial.X - C (α ^ i * β ^ (10 - i) / (α * β) ^ 5)))
    (z : ℂ) (hz : (S.charpoly.map φ).IsRoot z) : ‖z‖ = 1 := by
  obtain ⟨α, β, h1, h2, h⟩ := exists_roots_of_charpoly φ G a q (by simpa using hG)
  rw [hS α β h, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, hi, hz⟩ := hz
  have hz : z = α ^ i * β ^ (10 - i) / (α * β) ^ 5 := by simpa [sub_eq_zero] using hz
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
  have hi' : i ≤ 10 := by simpa [Nat.lt_succ_iff] using hi
  rw [hz, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, norm_mul, ← heq]
  rw [← pow_add, Nat.add_sub_cancel' hi']
  have : (‖α‖ * ‖α‖) ^ 5 = ‖α‖ ^ 10 := by ring
  rw [this, div_self (by positivity)]

end RamanujanPetersson
