module

public import RamanujanPetersson.Modular.ES.ES.DeltaAxis
public import RamanujanPetersson.Modular.ES.ES.AxisIntegral

/-!
# `Δ(is)` as a real series and bounds

For `s > 0`, `Δ(is) = ∑_m τ(m) e^{-2πms}` with `τ(m)` real; `s ↦ Δ(is)` is continuous on `(0, ∞)`
and `Δ(is) = O(e^{-2πs})` for `s ≥ 1`.

## Main definitions

* `tr`: the real part of `τ(m)`, which equals `τ(m)`.

## Main results

* `hasSum_Dr`: `Δ(is) = ∑_m τ(m) e^{-2πms}`.
* `continuousOn_Dr`: `s ↦ Δ(is)` is continuous on `(0, ∞)`.
* `Dr_le`: `Δ(is) ≤ B e^{-2πs}` for `s ≥ 1`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open ModularForm UpperHalfPlane Complex MeasureTheory Set

/-- The real part of `τ(m)`; `τ(m)` is real, so `tau m = tr m` (`tau_eq_tr`). -/
def tr (m : ℕ) : ℝ := (tau m).re

/-- `τ(m)` is the real number `tr m`. -/
theorem tau_eq_tr (m : ℕ) : tau m = (tr m : ℂ) := by
  apply Complex.ext
  · simp [tr]
  · simp [tau_im_eq_zero]

/-- `Δ(is) = ∑_m τ(m) e^{-2πms}` for `s > 0`. -/
theorem hasSum_Dr (s : ℝ) (hs : 0 < s) :
    HasSum (fun m : ℕ => tr m * Real.exp (-(2 * Real.pi * m * s))) (Dr s) := by
  have h := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
    one_mem_strictPeriods_SL (axisPt s hs)
  rw [CuspForm.coe_discriminant, disc_axis, qParam_axis] at h
  have h2 := Complex.hasSum_re h
  have e : (fun m : ℕ => tr m * Real.exp (-(2 * Real.pi * m * s))) = fun m : ℕ =>
      ((PowerSeries.coeff m (qExpansion 1 discriminant)) *
        (Real.exp (-(2 * Real.pi * s)) : ℂ) ^ m).re := by
    funext m
    have : (tau m * (Real.exp (-(2 * Real.pi * s)) : ℂ) ^ m).re =
        tr m * Real.exp (-(2 * Real.pi * s)) ^ m := by
      rw [tau_eq_tr, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← Real.exp_nat_mul] at this
    rw [show -(2 * Real.pi * m * s) = m * -(2 * Real.pi * s) by ring, ← this]
    rfl
  rw [e, ← Complex.ofReal_re (Dr s)]
  exact h2

/-- `∑_m mᵏ e^{-cm}` converges for `c > 0`. -/
theorem summable_pow_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => (m : ℝ) ^ k * Real.exp (-(c * m))) := by
  have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k (r := Real.exp (-c)) (by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa using Real.exp_lt_exp.mpr (show -c < 0 by linarith))
  refine this.congr fun m => ?_
  rw [← Real.exp_nat_mul]
  congr 2
  ring

/-- `s ↦ Δ(is)` is continuous on `(0, ∞)`. -/
theorem continuousOn_Dr : ContinuousOn Dr (Ioi 0) := by
  obtain ⟨C, hCpos', hC⟩ := tau_bound
  intro s hs
  have hs' : 0 < s := hs
  have hopen : Ioi (s / 2) ∈ nhds s := Ioi_mem_nhds (by linarith)
  have hcont : ContinuousOn (fun x : ℝ => ∑' m : ℕ, tr m * Real.exp (-(2 * Real.pi * m * x)))
      (Ioi (s / 2)) := by
    refine continuousOn_tsum (u := fun m : ℕ => C * ((m : ℝ) ^ 12 * Real.exp (-(Real.pi * s * m))))
      (fun m => by fun_prop) ?_ ?_
    · exact (summable_pow_exp 12 (by positivity)).mul_left C
    · intro m x hx
      have hx' : s / 2 < x := hx
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : ‖tr m‖ ≤ C * (m : ℝ) ^ 12 := by
        have := hC m
        rwa [tau_eq_tr, Complex.norm_real] at this
      calc ‖tr m‖ * Real.exp (-(2 * Real.pi * m * x))
          ≤ (C * (m : ℝ) ^ 12) * Real.exp (-(Real.pi * s * m)) := by
            refine mul_le_mul h1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              (mul_nonneg hCpos'.le (by positivity))
            nlinarith [Real.pi_pos,
              mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sub_nonneg.mpr hx'.le),
              mul_nonneg Real.pi_pos.le
                (mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sub_nonneg.mpr hx'.le))]
        _ = _ := by ring
  have heq : ∀ x ∈ Ioi (s / 2), Dr x = ∑' m : ℕ, tr m * Real.exp (-(2 * Real.pi * m * x)) := by
    intro x hx
    exact (hasSum_Dr x (by have : s / 2 < x := hx; linarith)).tsum_eq.symm
  exact (hcont.congr heq).continuousAt hopen |>.continuousWithinAt

/-- There is `B > 0` with `Δ(is) ≤ B e^{-2πs}` for all `s ≥ 1`. -/
theorem Dr_le : ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 1 ≤ s → Dr s ≤ B * Real.exp (-(2 * Real.pi * s)) := by
  obtain ⟨C, hCpos, hC⟩ := tau_bound
  have hsum : Summable (fun m : ℕ => C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1))))) := by
    have := (summable_pow_exp 12 (c := 2 * Real.pi) (by positivity)).mul_left
      (C * Real.exp (2 * Real.pi))
    refine this.congr fun m => ?_
    rw [show -(2 * Real.pi * ((m : ℝ) - 1)) = -(2 * Real.pi * m) + 2 * Real.pi by ring,
      Real.exp_add]
    ring
  refine ⟨∑' m : ℕ, C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1)))) + 1, ?_,
    fun s hs => ?_⟩
  · have : 0 ≤ ∑' m : ℕ, C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1)))) :=
      tsum_nonneg fun m => by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have hg : HasSum (fun m : ℕ => Real.exp (-(2 * Real.pi * s)) *
      (C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1)))))) (Real.exp (-(2 * Real.pi * s)) *
      ∑' m : ℕ, C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1))))) := hsum.hasSum.mul_left _
  have key := HasSum.norm_le_of_bounded (hasSum_Dr s hs0) hg (fun m => by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : ‖tr m‖ ≤ C * (m : ℝ) ^ 12 := by
      have := hC m
      rwa [tau_eq_tr, Complex.norm_real] at this
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [tr, tau_zero]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc ‖tr m‖ * Real.exp (-(2 * Real.pi * m * s))
        ≤ (C * (m : ℝ) ^ 12) *
            (Real.exp (-(2 * Real.pi * s)) * Real.exp (-(2 * Real.pi * (m - 1)))) := by
          gcongr
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hm1))
            (sub_nonneg.mpr hs)]
      _ = _ := by ring)
  rw [Real.norm_of_nonneg (Dr_pos s hs0).le] at key
  have hB : 0 ≤ ∑' m : ℕ, C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1)))) :=
    tsum_nonneg fun m => by positivity
  nlinarith [Real.exp_pos (-(2 * Real.pi * s))]

end RamanujanPetersson
