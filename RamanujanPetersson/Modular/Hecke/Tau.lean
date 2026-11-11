module

public import RamanujanPetersson.Modular.Hecke.Operator
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Hecke relations for `τ`

`S₁₂` is one-dimensional (`CuspForm.rank_eq_one_of_weight_eq_twelve`), so `T_m Δ = τ(m) Δ` (compare
the first `q`-coefficients, `ModularForm.discriminant_qExpansion_coeff_one`), whence
`τ(m) τ(n) = ∑_{d ∣ (m, n)} d¹¹ τ(mn/d²)`.

## Main results

* `tau_mul_tau`: the Hecke relations `τ(m) τ(n) = ∑_{d ∣ (m, n)} d¹¹ τ(mn/d²)`.
* `tau_prime_pow_add_two`: `τ(p^{k+2}) = τ(p) τ(p^{k+1}) - p¹¹ τ(p^k)`.
* `pow_add_pow_eq_tau`: `αⁿ + βⁿ` in terms of `τ`, for the roots `α`, `β` of `X² - τ(p) X + p¹¹`.
-/

@[expose] public section

namespace RamanujanPetersson

open scoped MatrixGroups

open ModularForm UpperHalfPlane in
/-- Every weight 12 cusp form of level one is a multiple of `Δ`. -/
theorem exists_smul_discriminant (f : CuspForm 𝒮ℒ 12) : ∃ c : ℂ, c • CuspForm.discriminant = f :=
  (finrank_eq_one_iff_of_nonzero' _
      (DFunLike.ne_iff.mpr ⟨UpperHalfPlane.I, discriminant_ne_zero _⟩)).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp CuspForm.rank_eq_one_of_weight_eq_twelve) f

open ModularForm UpperHalfPlane in
/-- The Hecke relations `τ(m) τ(n) = ∑_{d ∣ (m, n)} d¹¹ τ(mn/d²)` for `m, n ≥ 1`. -/
theorem tau_mul_tau (m n : ℕ) (hm : 1 ≤ m) (_hn : 1 ≤ n) :
    tau m * tau n = ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ 11 * tau (m * n / d ^ 2) := by
  obtain ⟨g, hg⟩ := exists_cuspForm_heckeFun m hm CuspForm.discriminant
  obtain ⟨c, hc⟩ := exists_smul_discriminant g
  have hcoeff : ∀ k, (qExpansion 1 g).coeff k = c * tau k := by
    intro k
    rw [← hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul, tau, CuspForm.coe_discriminant]
  have h1 := qExpansion_coeff_heckeFun m hm CuspForm.discriminant g hg 1
  have h1' : c = tau m := by
    have := hcoeff 1
    rw [h1] at this
    simpa [tau, CuspForm.coe_discriminant, discriminant_qExpansion_coeff_one] using this.symm
  have h2 := qExpansion_coeff_heckeFun m hm CuspForm.discriminant g hg n
  rw [hcoeff n, h1'] at h2
  rw [h2]
  simp [tau, CuspForm.coe_discriminant]

/-- `τ(p^{k+2}) = τ(p) τ(p^{k+1}) - p¹¹ τ(p^k)` for a prime `p`. -/
theorem tau_prime_pow_add_two (p : ℕ) (hp : p.Prime) (k : ℕ) :
    tau (p ^ (k + 2)) = tau p * tau (p ^ (k + 1)) - (p : ℂ) ^ 11 * tau (p ^ k) := by
  have h := tau_mul_tau p (p ^ (k + 1)) hp.one_le (Nat.one_le_pow _ _ hp.pos)
  have hg : p.gcd (p ^ (k + 1)) = p := Nat.gcd_eq_left (dvd_pow_self p (Nat.succ_ne_zero k))
  rw [hg, Nat.Prime.divisors hp, Finset.sum_insert (by simpa using hp.one_lt.ne),
    Finset.sum_singleton] at h
  have e1 : p * p ^ (k + 1) / 1 ^ 2 = p ^ (k + 2) := by
    rw [one_pow, Nat.div_one]; ring
  have e2 : p * p ^ (k + 1) / p ^ 2 = p ^ k := by
    rw [show p * p ^ (k + 1) = p ^ 2 * p ^ k by ring]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
  rw [e1, e2] at h
  simp only [Nat.cast_one, one_pow, one_mul] at h
  linear_combination -h

/-- For a prime `p` and `α + β = τ(p)`, `α β = p¹¹`: `αⁿ + βⁿ = τ(pⁿ) - p¹¹ τ(p^{n-2})` for `n ≥ 1`
(the second term only for `n ≥ 2`). -/
theorem pow_add_pow_eq_tau (p : ℕ) (hp : p.Prime) (α β : ℂ) (hs : α + β = tau p)
    (hprod : α * β = (p : ℂ) ^ 11) (n : ℕ) (hn : 1 ≤ n) :
    α ^ n + β ^ n = tau (p ^ n) - if 2 ≤ n then (p : ℂ) ^ 11 * tau (p ^ (n - 2)) else 0 := by
  have tau1 : tau 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
  have main : ∀ n : ℕ,
      α ^ (n + 2) + β ^ (n + 2) = tau (p ^ (n + 2)) - (p : ℂ) ^ 11 * tau (p ^ n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · have h3 := tau_prime_pow_add_two p hp 0
        simp only [zero_add, pow_zero, pow_one, tau1, mul_one] at h3 ⊢
        have : α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by ring
        rw [this, hs, hprod]
        linear_combination -h3
      · have h0 := ih 0 (by omega)
        have h3 := tau_prime_pow_add_two p hp 1
        have e : α ^ 3 + β ^ 3 = (α + β) * (α ^ 2 + β ^ 2) - α * β * (α + β) := by ring
        rw [show 0 + 2 = 2 from rfl] at h0
        simp only [zero_add, pow_zero, pow_one, tau1, mul_one] at h0 ⊢
        simp only [Nat.reduceAdd, pow_one] at h3 ⊢
        rw [e, hs, hprod, h0]
        linear_combination -h3
      · have h1 := ih (n + 1) (by omega)
        have h0 := ih n (by omega)
        have h3 := tau_prime_pow_add_two p hp (n + 2)
        have h4 := tau_prime_pow_add_two p hp n
        have e : α ^ (n + 1 + 1 + 2) + β ^ (n + 1 + 1 + 2) =
            (α + β) * (α ^ (n + 1 + 2) + β ^ (n + 1 + 2)) -
              α * β * (α ^ (n + 2) + β ^ (n + 2)) := by ring
        rw [e, hs, hprod, h1, h0]
        have h5 : n + 1 + 1 + 2 = n + 4 := by ring
        have h6 : n + 1 + 2 = n + 3 := by ring
        rw [h5, h6]
        rw [h5] at *
        linear_combination -h3 + (p : ℂ) ^ 11 * h4
  rcases n with _ | _ | n
  · omega
  · simp [hs]
  · simp only [show 2 ≤ n + 1 + 1 by omega, ite_true]
    exact main n

end RamanujanPetersson
