module

public import RamanujanPetersson.Modular.ES.ES.W10Basis
public import RamanujanPetersson.Modular.Hecke.Tau
public import RamanujanPetersson.Modular.ES.ES.EichlerHecke
public import RamanujanPetersson.Modular.ES.ES.EichlerPeriod

/-!
# The Eichler integral of `Δ`

`Δ̃(z) = ∑_{m ≥ 1} τ(m) m⁻¹¹ e^{2πimz}` for `z ∈ ℍ` (`etilde` is defined by the same series on all
of `ℂ`), so that `D¹¹ Δ̃ = (2πi)¹¹ Δ`. It is invariant under `z ↦ z + 1`, and
`Δ̃(z) - z¹⁰ Δ̃(-1/z)` is a polynomial of degree `≤ 10` on `ℍ`; its Hecke equivariance
`Δ̃|T_n^∞ = τ(n) Δ̃` is `etilde_hecke`.

## Main definitions

* `periodPoly`: the polynomial `∑_{j ≤ 10} a_j X^{10-j}`.

## Main results

* `etilde_add_one`: `Δ̃(z + 1) = Δ̃(z)`.
* `etilde_sub_S`: `Δ̃(z) - z¹⁰ Δ̃(-1/z)` is a polynomial of degree `≤ 10` on `ℍ`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- `Δ̃(z + 1) = Δ̃(z)` for all `z ∈ ℂ`. -/
theorem etilde_add_one (z : ℂ) : etilde (z + 1) = etilde z := by
  unfold etilde
  refine tsum_congr fun m => ?_
  unfold eterm
  have : 2 * Real.pi * Complex.I * m * (z + 1) =
      2 * Real.pi * Complex.I * m * z + m * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The polynomial `∑_{j ≤ 10} a_j X^{10-j}`. -/
def periodPoly (a : ℕ → ℂ) : ℂ[X] := ∑ j ∈ Finset.range 11, C (a j) * X ^ (10 - j)

/-- `periodPoly a ∈ V10`. -/
theorem periodPoly_mem_V10 (a : ℕ → ℂ) : periodPoly a ∈ V10 := by
  simp only [V10, Polynomial.mem_degreeLT]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  have : 10 - j ≤ 10 := Nat.sub_le _ _
  exact_mod_cast Nat.lt_succ_of_le this

/-- `periodPoly a` evaluated at `z` is `∑_{j ≤ 10} a_j z^{10-j}`. -/
theorem periodPoly_eval (a : ℕ → ℂ) (z : ℂ) :
    (periodPoly a).eval z = ∑ j ∈ Finset.range 11, a j * z ^ (10 - j) := by
  simp [periodPoly, Polynomial.eval_finsetSum]

/-- The coefficient of `X^{10-j}` in `periodPoly a` is `a_j`, for `j ≤ 10`. -/
theorem periodPoly_coeff (a : ℕ → ℂ) {j : ℕ} (hj : j ≤ 10) :
    (periodPoly a).coeff (10 - j) = a j := by
  simp only [periodPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b hb hbj
    have : 10 - j ≠ 10 - b := by
      have := Finset.mem_range.mp hb
      omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- `Δ̃(z) - z¹⁰ Δ̃(-1/z)` agrees on `ℍ` with a polynomial `r ∈ V10`. -/
theorem etilde_sub_S :
    ∃ r : ℂ[X], r ∈ V10 ∧ ∀ z : ℂ, 0 < z.im → etilde z - z ^ 10 * etilde (-1 / z) = r.eval z := by
  obtain ⟨c, _, hc⟩ := etilde_period
  refine ⟨periodPoly (fun j => -(-Complex.I) ^ j * c j), periodPoly_mem_V10 _, fun z hz => ?_⟩
  rw [periodPoly_eval, hc z hz]

end RamanujanPetersson
