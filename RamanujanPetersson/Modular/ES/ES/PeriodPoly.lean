module

public import RamanujanPetersson.Modular.ES.ES.W10Basis
public import RamanujanPetersson.Modular.ES.ES.Eichler
public import RamanujanPetersson.Modular.ES.ES.PeriodAlg
public import RamanujanPetersson.Modular.ES.ES.PeriodPositive
public import RamanujanPetersson.Modular.ES.ES.TauReal

/-!
# The period polynomial of `Δ` and its Hecke equivariance

`r(X) = Δ̃(X) - X¹⁰ Δ̃(-1/X)` (a polynomial of degree `≤ 10`, `Δ̃` the Eichler integral `etilde`)
satisfies `r ∈ W10` (`period_mem_W10`), `r|ξ = τ(n) r` under (A) (`period_eigen`), and
`r.coeff (10 - j) = -(-i)ʲ c_j` with `c_j > 0` (`period_coeff_phase`).

## Main results

* `exists_period_poly`: such an `r` exists.
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

/-- The period polynomial of `Δ`: a Hecke eigenvector in `W10` with explicit coefficient phases
(`r.coeff (10 - j) = -(-i)ʲ c_j`, `c_j > 0`; the even-`j` coefficients are real, the odd-`j` ones
purely imaginary, all nonzero). -/
theorem exists_period_poly :
    ∃ r : ℂ[X], r ∈ W10 ∧
      (∀ (n : ℕ) (ξ : HeckeAlg), 1 ≤ n → SupportedDet n ξ → PropA n ξ →
        algAct ξ r = tau n • r) ∧
      ∀ j ≤ 10, ∃ c : ℝ, 0 < c ∧ r.coeff (10 - j) = -(-Complex.I) ^ j * c := by
  obtain ⟨r, hrV, hr⟩ := etilde_sub_S
  exact ⟨r, period_mem_W10 hrV hr, fun n ξ hn hS hA => period_eigen hrV hr n ξ hn hS hA,
    period_coeff_phase hrV hr⟩

end RamanujanPetersson
