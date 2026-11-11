module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeInftyAux

/-!
# Relations for `T_n^∞` modulo `(1 - T) ℚ[M₂(ℤ)]`

Left multiplication by `T^j` changes `[[a, b], [0, d]]` into `[[a, b + jd], [0, d]]`, so modulo
`(1 - T) R` (on the left) the upper right entry only matters mod `d`. The classical Hecke
multiplication then gives the prime-power relation.

## Main results

* `heckeInfty_mul_one_sub_T`: `T_n^∞ (1 - T) ∈ (1 - T) R` modulo `±1`.
* `heckeInfty_prime_pow_mul`: `T_{p^(m+1)}^∞ T_p^∞ ≡ T_{p^(m+2)}^∞ + p [pI] T_{p^m}^∞` modulo
  `(1 - T) R` and `±1`.
* `heckeInfty_one`: `T_1^∞ = 1`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `n ≥ 1`, `T_n^∞ (1 - T) = (1 - T) η` modulo `±1` (`PMEq`) for some `η`. -/
theorem heckeInfty_mul_one_sub_T (n : ℕ) (hn : 1 ≤ n) :
    ∃ η : HeckeAlg, PMEq (heckeInfty n * (1 - hk matT)) ((1 - hk matT) * η) := by
  have h : heckeInfty n * (1 - hk matT) ∈ Lleft := by
    have := heckeInfty_mul_T_class n hn
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this
    rw [mul_sub, mul_one]
    simpa using neg_mem this
  obtain ⟨η, hη⟩ := h
  exact ⟨η, by
    have : heckeInfty n * (1 - hk matT) - (1 - hk matT) * η = 0 := by
      simp only [LinearMap.mulLeft_apply] at hη; rw [hη, sub_self]
    unfold PMEq; rw [this]; exact zero_mem _⟩

/-- For `p` prime, `T_{p^(m+1)}^∞ T_p^∞ = T_{p^(m+2)}^∞ + p [pI] T_{p^m}^∞ + (1 - T) η` modulo `±1`
(`PMEq`) for some `η`. -/
theorem heckeInfty_prime_pow_mul (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ η : HeckeAlg, PMEq (heckeInfty (p ^ (m + 1)) * heckeInfty p)
      (heckeInfty (p ^ (m + 2)) + (p : ℚ) • (hk (pScal p) * heckeInfty (p ^ m)) +
        (1 - hk matT) * η) := by
  have h := prime_pow_class p (Fact.out) m
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
  obtain ⟨η, hη⟩ := h
  refine ⟨η, ?_⟩
  simp only [LinearMap.mulLeft_apply] at hη
  unfold PMEq
  rw [sub_add_eq_sub_sub, hη, sub_self]
  exact zero_mem _

/-- `T_1^∞ = [1]`. -/
theorem heckeInfty_one : heckeInfty 1 = 1 := by
  simp [heckeInfty]
  rw [MonoidAlgebra.one_def, Matrix.one_fin_two.symm]

end RamanujanPeterssonGeneral
