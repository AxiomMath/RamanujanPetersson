module

public import RamanujanPetersson.Geometric.SymPow
public import RamanujanPetersson.EllipticCurve.SymTrace
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Eigenvalues of `σ = Sym¹⁰ ⊗ det⁻⁵`

For a monoid homomorphism `σ : GL₂(K) →* GL₁₁(K)` such that the characteristic polynomial of `σ g`
is `∏_{i ≤ 10} (X - αⁱ β^(10-i) / (αβ)⁵)` whenever that of `g` is `(X - α)(X - β)` (as for the
representation of `exists_symTenRep`): if `ι(charpoly g) = X² - aX + q` with `q ≠ 0`, then
`ι(tr σ(g)) = symTrace 10 a q / q⁵`, and if moreover `q > 0` and `a² ≤ 4q`, every root of
`ι(charpoly σ(g))` has norm `1`.

## Main results

* `map_trace_symTen`: `ι(tr σ(g)) = symTrace 10 a q / q⁵`.
* `norm_eq_one_of_isRoot_symTen`: the roots of `ι(charpoly σ(g))` have norm `1`.
-/

@[expose] public section

open Polynomial Matrix

namespace RamanujanPetersson

/-- If `α + β = a` and `αβ = q`, then `X² - aX + q = (X - α)(X - β)`. -/
theorem quad_factor_aux (α β a q : ℂ) (h1 : α + β = a) (h2 : α * β = q) :
    (Polynomial.X ^ 2 - C a * Polynomial.X + C q : ℂ[X]) =
      (Polynomial.X - C α) * (Polynomial.X - C β) := by
  subst h1 h2
  simp only [C_add, C_mul]
  ring

/-- Every pair `a`, `q` of complex numbers is `(α + β, αβ)` for some `α`, `β`. -/
theorem exists_quad_roots (a q : ℂ) : ∃ α β : ℂ, α + β = a ∧ α * β = q := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (a ^ 2 - 4 * q)
  refine ⟨(a + s) / 2, (a - s) / 2, by ring, ?_⟩
  linear_combination ((1 : ℂ) / 4) * hs

/-- If `ι(charpoly M) = ∏_{i ≤ 10} (X - cᵢ)` for an `11 × 11` matrix `M`, then
`ι(tr M) = ∑_{i ≤ 10} cᵢ`. -/
theorem trace_eq_sum_of_charpoly {K : Type*} [Field K] (M : Matrix (Fin 11) (Fin 11) K)
    (ι : K →+* ℂ) (c : ℕ → ℂ)
    (h : M.charpoly.map ι = ∏ i ∈ Finset.range 11, (Polynomial.X - C (c i))) :
    ι M.trace = ∑ i ∈ Finset.range 11, c i := by
  have h1 : M.trace = -M.charpoly.coeff 10 := by
    simpa using Matrix.trace_eq_neg_charpoly_coeff M
  have hnat : (∏ i ∈ Finset.range 11, (Polynomial.X - C (c i))).natDegree = 11 := by
    rw [Polynomial.natDegree_finset_prod_X_sub_C_eq_card]; simp
  have h2 := Polynomial.prod_X_sub_C_nextCoeff (s := Finset.range 11) c
  rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hnat] at h2
  rw [h1, map_neg, ← Polynomial.coeff_map, h]
  have h3 : (∏ i ∈ Finset.range 11, (Polynomial.X - C (c i))).coeff 10 = -∑ i ∈ Finset.range 11, c i := h2
  rw [h3, neg_neg]

/-- Let `σ : GL₂(K) →* GL₁₁(K)` be such that
`φ(charpoly σ(g)) = ∏_{i ≤ 10} (X - αⁱ β^(10-i) / (αβ)⁵)` whenever
`φ(charpoly g) = (X - α)(X - β)`. If `ι(charpoly g) = X² - aX + q` with `q ≠ 0`, then
`ι(tr σ(g)) = symTrace 10 a q / q⁵`. -/
theorem map_trace_symTen {K : Type*} [Field K] (σ : GL (Fin 2) K →* GL (Fin 11) K)
    (hσ : ∀ (g : GL (Fin 2) K) (φ : K →+* ℂ) (α β : ℂ),
        (g : Matrix (Fin 2) (Fin 2) K).charpoly.map φ = (Polynomial.X - C α) * (Polynomial.X - C β) →
        ((σ g : GL (Fin 11) K) : Matrix (Fin 11) (Fin 11) K).charpoly.map φ =
          ∏ i ∈ Finset.range 11, (Polynomial.X - C (α ^ i * β ^ (10 - i) / (α * β) ^ 5)))
    (g : GL (Fin 2) K) (ι : K →+* ℂ) (a q : ℤ) (hq : q ≠ 0)
    (hg : (g : Matrix (Fin 2) (Fin 2) K).charpoly.map ι =
      Polynomial.X ^ 2 - C (a : ℂ) * Polynomial.X + C (q : ℂ)) :
    ι ((σ g : GL (Fin 11) K) : Matrix (Fin 11) (Fin 11) K).trace =
      (symTrace 10 a q : ℂ) / (q : ℂ) ^ 5 := by
  obtain ⟨α, β, h1, h2⟩ := exists_quad_roots (a : ℂ) (q : ℂ)
  rw [quad_factor_aux α β _ _ h1 h2] at hg
  rw [trace_eq_sum_of_charpoly _ ι _ (hσ g ι α β hg), h2,
    symTrace_eq_sum 10 a q α β h1 h2, Finset.sum_div]


/-- Let `σ : GL₂(K) →* GL₁₁(K)` be such that
`φ(charpoly σ(g)) = ∏_{i ≤ 10} (X - αⁱ β^(10-i) / (αβ)⁵)` whenever
`φ(charpoly g) = (X - α)(X - β)`. If `ι(charpoly g) = X² - aX + q` with `q > 0` and `a² ≤ 4q`, then
every root of `ι(charpoly σ(g))` has norm `1`. -/
theorem norm_eq_one_of_isRoot_symTen {K : Type*} [Field K] (σ : GL (Fin 2) K →* GL (Fin 11) K)
    (hσ : ∀ (g : GL (Fin 2) K) (φ : K →+* ℂ) (α β : ℂ),
        (g : Matrix (Fin 2) (Fin 2) K).charpoly.map φ = (Polynomial.X - C α) * (Polynomial.X - C β) →
        ((σ g : GL (Fin 11) K) : Matrix (Fin 11) (Fin 11) K).charpoly.map φ =
          ∏ i ∈ Finset.range 11, (Polynomial.X - C (α ^ i * β ^ (10 - i) / (α * β) ^ 5)))
    (g : GL (Fin 2) K) (ι : K →+* ℂ) (a q : ℤ) (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q)
    (hg : (g : Matrix (Fin 2) (Fin 2) K).charpoly.map ι =
      Polynomial.X ^ 2 - C (a : ℂ) * Polynomial.X + C (q : ℂ))
    (z : ℂ) (hz : (((σ g : GL (Fin 11) K) : Matrix (Fin 11) (Fin 11) K).charpoly.map ι).IsRoot z) :
    ‖z‖ = 1 := by
  set t : ℝ := Real.sqrt (4 * q - a ^ 2) with ht
  have ht2 : t ^ 2 = 4 * q - a ^ 2 := by
    rw [ht, Real.sq_sqrt]
    have : (a : ℝ) ^ 2 ≤ 4 * q := by exact_mod_cast ha
    linarith
  set α : ℂ := ⟨a / 2, t / 2⟩ with hα
  set β : ℂ := starRingEnd ℂ α with hβ
  have h1 : α + β = a := by
    apply Complex.ext <;> simp [hα, hβ]
  have hnorm : ‖α‖ ^ 2 = q := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [hα]
    nlinarith
  have h2 : α * β = q := by
    rw [hβ, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hβn : ‖β‖ = ‖α‖ := by rw [hβ]; exact RCLike.norm_conj α
  rw [quad_factor_aux α β _ _ h1 h2] at hg
  have := hσ g ι α β hg
  rw [this, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, hi, hzi⟩ := hz
  have hzi' : z = α ^ i * β ^ (10 - i) / (α * β) ^ 5 := by
    simpa [sub_eq_zero] using hzi
  have hr : 0 < ‖α‖ := by
    have : 0 < ‖α‖ ^ 2 := by rw [hnorm]; exact_mod_cast hq
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; simp at this)
  have hi' : i ≤ 10 := by simpa [Nat.lt_succ_iff] using hi
  have e1 : ‖α ^ i * β ^ (10 - i)‖ = ‖α‖ ^ 10 := by
    rw [norm_mul, norm_pow, norm_pow, hβn, ← pow_add, Nat.add_sub_cancel' hi']
  have e2 : ‖(α * β) ^ 5‖ = ‖α‖ ^ 10 := by
    rw [norm_pow, norm_mul, hβn, ← sq, ← pow_mul]
  rw [hzi', norm_div, e1, e2]
  exact div_self (pow_ne_zero _ hr.ne')

end RamanujanPetersson
