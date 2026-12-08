module

public import RamanujanPetersson.Modular.Hecke.Tau
public import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# Convergence of the Eichler series of `Δ`

`|τ(m)| ≤ C m¹²` (Mathlib's `ModularFormClass.qExpansion_isBigO`), hence the terms
`τ(m) m⁻¹¹ e^{2πimz}` are bounded by `C m ρ^m` on `Im z ≥ ε`, `ρ = e^{-2πε}`, and the series
`Δ̃(z) = ∑_m τ(m) m⁻¹¹ e^{2πimz}` converges to a holomorphic function on `ℍ`.

## Main definitions

* `eterm`: the term `τ(m) m⁻¹¹ e^{2πimz}`.
* `etilde`: the Eichler integral `Δ̃(z) = ∑_m τ(m) m⁻¹¹ e^{2πimz}` of `Δ`.

## Main results

* `tau_bound`: `|τ(m)| ≤ C m¹²`.
* `summable_eterm`: the series converges absolutely on `ℍ`.
* `differentiableOn_etilde_series`: its sum is holomorphic on `ℍ`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open ModularForm UpperHalfPlane Filter Asymptotics
open scoped MatrixGroups

/-- `τ(0) = 0`. -/
theorem tau_zero : tau 0 = 0 := by
  have := CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  simpa [tau, CuspForm.coe_discriminant] using this

/-- There is `C > 0` with `|τ(m)| ≤ C m¹²` for all `m`. -/
theorem tau_bound : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ‖tau m‖ ≤ C * (m : ℝ) ^ 12 := by
  have h := ModularFormClass.qExpansion_isBigO (k := 12) (by norm_num) (Γ := 𝒮ℒ)
    (CuspForm.discriminant)
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  obtain ⟨C, hCpos, hC⟩ := h.exists_pos
  rw [isBigOWith_iff, eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  refine ⟨max C (∑ n ∈ Finset.range N, ‖tau n‖) + 1, by positivity, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [tau_zero]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 12 := one_le_pow₀ (by exact_mod_cast hm)
  by_cases hmN : N ≤ m
  · have := hN m hmN
    simp only [zpow_ofNat] at this
    calc ‖tau m‖ ≤ C * (m : ℝ) ^ 12 := by simpa [tau, CuspForm.coe_discriminant] using this
      _ ≤ (max C _ + 1) * (m : ℝ) ^ 12 := by
        gcongr; linarith [le_max_left C (∑ n ∈ Finset.range N, ‖tau n‖)]
  · have hlt : m < N := not_le.mp hmN
    have : ‖tau m‖ ≤ ∑ n ∈ Finset.range N, ‖tau n‖ :=
      Finset.single_le_sum (f := fun n => ‖tau n‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr hlt)
    calc ‖tau m‖ ≤ max C (∑ n ∈ Finset.range N, ‖tau n‖) + 1 := by
          linarith [le_max_right C (∑ n ∈ Finset.range N, ‖tau n‖)]
      _ ≤ _ := by nlinarith [le_max_right C (∑ n ∈ Finset.range N, ‖tau n‖), norm_nonneg (tau 0),
              Finset.sum_nonneg (fun n (_ : n ∈ Finset.range N) => norm_nonneg (tau n)),
              le_max_left C (∑ n ∈ Finset.range N, ‖tau n‖)]

/-- The `m`-th term `τ(m) m⁻¹¹ e^{2πimz}` of the Eichler series. -/
def eterm (m : ℕ) (z : ℂ) : ℂ :=
  tau m * (m : ℂ) ^ (-11 : ℤ) * Complex.exp (2 * Real.pi * Complex.I * m * z)

/-- The Eichler integral `Δ̃(z) = ∑_m τ(m) m⁻¹¹ e^{2πimz}` of `Δ`. -/
def etilde (z : ℂ) : ℂ := ∑' m : ℕ, eterm m z

/-- `|e^{2πimz}| = e^{-2πm Im z}`. -/
theorem norm_exp_term (m : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * m * z)‖ = Real.exp (-(2 * Real.pi * m * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- If `|τ(m)| ≤ C m¹²` for all `m`, then `|eterm m z| ≤ C m ρ^m` with `ρ = e^{-2πε}` whenever
`Im z ≥ ε > 0`. -/
theorem norm_eterm_le {C : ℝ} (hC : ∀ m : ℕ, ‖tau m‖ ≤ C * (m : ℝ) ^ 12) {ε : ℝ} (_hε : 0 < ε)
    (m : ℕ) {z : ℂ} (hz : ε ≤ z.im) :
    ‖eterm m z‖ ≤ C * (m * Real.exp (-(2 * Real.pi * ε)) ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [eterm, tau_zero]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * m * z)‖ ≤
      Real.exp (-(2 * Real.pi * ε)) ^ m := by
    rw [norm_exp_term, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2 * Real.pi * m)
    nlinarith [this]
  have h2 : ‖(m : ℂ) ^ (-11 : ℤ)‖ = ((m : ℝ) ^ 11)⁻¹ := by
    rw [norm_zpow, Complex.norm_natCast, zpow_neg, zpow_ofNat]
  have hC0 : 0 ≤ C := by
    have := hC 1
    simp only [Nat.cast_one, one_pow, mul_one] at this
    linarith [norm_nonneg (tau 1)]
  unfold eterm
  rw [norm_mul, norm_mul, h2]
  have h3 : ‖tau m‖ * ((m : ℝ) ^ 11)⁻¹ ≤ C * m := by
    calc ‖tau m‖ * ((m : ℝ) ^ 11)⁻¹ ≤ C * (m : ℝ) ^ 12 * ((m : ℝ) ^ 11)⁻¹ := by
          gcongr; exact hC m
      _ = C * m := by field_simp
  calc ‖tau m‖ * ((m : ℝ) ^ 11)⁻¹ * ‖Complex.exp (2 * Real.pi * Complex.I * m * z)‖
      ≤ (C * m) * (Real.exp (-(2 * Real.pi * ε)) ^ m) := by gcongr
    _ = _ := by ring

/-- `∑_m C m ρ^m` converges for `ρ = e^{-2πε}`, `ε > 0`. -/
theorem summable_bound {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Summable (fun m : ℕ => C * (m * Real.exp (-(2 * Real.pi * ε)) ^ m)) := by
  refine Summable.mul_left C ?_
  have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (r := Real.exp (-(2 * Real.pi * ε))) (by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simpa using Real.exp_lt_exp.mpr (show -(2 * Real.pi * ε) < 0 by nlinarith [Real.pi_pos]))
  simpa using this

/-- The Eichler series converges absolutely on `ℍ`. -/
theorem summable_eterm {z : ℂ} (hz : 0 < z.im) : Summable (fun m => ‖eterm m z‖) := by
  obtain ⟨C, _, hC⟩ := tau_bound
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => norm_eterm_le hC hz m le_rfl) (summable_bound hz C)

/-- The sum of the Eichler series is holomorphic on `ℍ`. -/
theorem differentiableOn_etilde_series :
    DifferentiableOn ℂ (fun z : ℂ => ∑' m : ℕ, eterm m z) {z : ℂ | 0 < z.im} := by
  obtain ⟨C, _, hC⟩ := tau_bound
  intro z hz0
  have hz : 0 < z.im := hz0
  have hε : 0 < z.im / 2 := half_pos hz
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' m : ℕ, eterm m w) {w : ℂ | z.im / 2 < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_bound hε C) (fun m => ?_) hU
      (fun m w hw => norm_eterm_le hC hε m (le_of_lt hw))
    unfold eterm
    exact (by fun_prop : Differentiable ℂ _).differentiableOn
  exact (hd.differentiableAt (hU.mem_nhds (by simpa using half_lt_self hz))).differentiableWithinAt

end RamanujanPetersson
