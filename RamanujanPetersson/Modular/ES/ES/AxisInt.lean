module

public import RamanujanPetersson.Modular.ES.ES.AxisSeries
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Integrability of `Δ(is)` against polynomials

For `t > 0`, `s ↦ Δ(is) (s - t)ᵏ` is integrable on `(t, ∞)`, and integrating the series
`Δ(is) = ∑_m τ(m) e^{-2πms}` termwise gives `∫_t^∞ Δ(is) (s - t)¹⁰ ds = 10!/(2π)¹¹ · Δ̃(it)`.

## Main definitions

* `Er`: the real series `∑_m τ(m) m⁻¹¹ e^{-2πmt}`, equal to `Δ̃(it)`.

## Main results

* `integral_Dr_shift`: termwise integration of the series of `Δ(is)` against `(s - t)ᵏ` over
  `(t, ∞)`.
* `etilde_axis`: `Δ̃(it) = Er t`.
* `integral_Dr_shift_ten`: `∫_t^∞ Δ(is) (s - t)¹⁰ ds = 10!/(2π)¹¹ · Er t`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open MeasureTheory Set

/-- `s ↦ sʲ Δ(is)` is almost everywhere strongly measurable on every measurable `S ⊆ (0, ∞)`. -/
theorem aesm_Dr_mul_pow (j : ℕ) (S : Set ℝ) (hS : S ⊆ Ioi 0) (hm : MeasurableSet S) :
    AEStronglyMeasurable (fun s : ℝ => s ^ j * Dr s) (volume.restrict S) := by
  have : ContinuousOn (fun s : ℝ => s ^ j * Dr s) S :=
    (continuousOn_id.pow j).mul (continuousOn_Dr.mono hS)
  exact this.aestronglyMeasurable hm

/-- `s ↦ sʲ Δ(is)` is integrable on `(1, ∞)`. -/
theorem integrableOn_Ioi_one (j : ℕ) : IntegrableOn (fun s : ℝ => s ^ j * Dr s) (Ioi 1) := by
  obtain ⟨B, hB, hle⟩ := Dr_le
  have hg : IntegrableOn (fun s : ℝ => B * (s ^ j * Real.exp (-(2 * Real.pi * s)))) (Ioi 1) :=
    ((integrableOn_exp_pow (2 * Real.pi) (by positivity) j).mono_set
      (Ioi_subset_Ioi zero_le_one)).const_mul B
  refine Integrable.mono' hg
    (aesm_Dr_mul_pow j (Ioi 1) (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
  have hs1 : (1 : ℝ) ≤ s := le_of_lt hs
  have hs0 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hs0.le _) (Dr_pos s hs0).le)]
  calc s ^ j * Dr s ≤ s ^ j * (B * Real.exp (-(2 * Real.pi * s))) :=
        mul_le_mul_of_nonneg_left (hle s hs1) (pow_nonneg hs0.le _)
    _ = _ := by ring

/-- `s ↦ Δ(is) (s - t)ᵏ` is integrable on `(t, ∞)` for `t > 0`. -/
theorem integrableOn_Dr_shift (t : ℝ) (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ k) (Ioi t) := by
  set T := max t 1 with hT
  have hT1 : (1 : ℝ) ≤ T := le_max_right _ _
  have hA : IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ k) (Ioc t T) := by
    have hsub : Icc t T ⊆ Ioi (0 : ℝ) := fun _ hs => ht.trans_le (mem_Icc.mp hs).1
    have hc : ContinuousOn (fun s : ℝ => Dr s * (s - t) ^ k) (Icc t T) :=
      (continuousOn_Dr.mono hsub).mul
        ((continuousOn_id.sub continuousOn_const).pow k)
    exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hB : IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ k) (Ioi T) := by
    obtain ⟨B, hB, hle⟩ := Dr_le
    have hg : IntegrableOn (fun s : ℝ => B * (s ^ k * Real.exp (-(2 * Real.pi * s)))) (Ioi T) :=
      ((integrableOn_exp_pow (2 * Real.pi) (by positivity) k).mono_set
        (Ioi_subset_Ioi (by linarith))).const_mul B
    have hm : AEStronglyMeasurable (fun s : ℝ => Dr s * (s - t) ^ k) (volume.restrict (Ioi T)) := by
      have : ContinuousOn (fun s : ℝ => Dr s * (s - t) ^ k) (Ioi T) :=
        (continuousOn_Dr.mono (Ioi_subset_Ioi (by linarith))).mul
          ((continuousOn_id.sub continuousOn_const).pow k)
      exact this.aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' hg hm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    have hsT : T < s := hs
    have hs0 : 0 < s := by linarith
    have hts : t < s := lt_of_le_of_lt (le_max_left _ _) hsT
    have hs1 : (1 : ℝ) ≤ s := by linarith
    rw [norm_mul, Real.norm_of_nonneg (Dr_pos s hs0).le, Real.norm_eq_abs, abs_of_nonneg
      (pow_nonneg (by linarith) _)]
    calc Dr s * (s - t) ^ k ≤ (B * Real.exp (-(2 * Real.pi * s))) * s ^ k :=
          mul_le_mul (hle s hs1) (pow_le_pow_left₀ (by linarith) (by linarith) k)
            (pow_nonneg (by linarith) _) (by positivity)
      _ = _ := by ring
  have := hA.union hB
  rw [Ioc_union_Ioi_eq_Ioi (le_max_left _ _)] at this
  exact this

/-- `tr 0 = 0`. -/
theorem tr_zero : tr 0 = 0 := by simp [tr, tau_zero]

/-- Termwise integration of the series of `Δ(is)`: for `t > 0`,
`∫_t^∞ Δ(is) (s - t)ᵏ ds = ∑_m τ(m) e^{-2πmt} k! / (2πm)^{k+1}`. -/
theorem integral_Dr_shift (t : ℝ) (ht : 0 < t) (k : ℕ) :
    ∫ s in Ioi t, Dr s * (s - t) ^ k =
      ∑' m : ℕ, tr m * (Real.exp (-(2 * Real.pi * m * t)) *
        ((k.factorial : ℝ) / (2 * Real.pi * m) ^ (k + 1))) := by
  obtain ⟨C, hCpos, hC⟩ := tau_bound
  set F : ℕ → ℝ → ℝ := fun m s => tr m * Real.exp (-(2 * Real.pi * m * s)) * (s - t) ^ k with hF
  have hr : ∀ m : ℕ, 0 < m → 0 < 2 * Real.pi * m := fun m hm => by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hint : ∀ m, Integrable (F m) (volume.restrict (Ioi t)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hF, tr_zero]
    have := (integrableOn_shift_exp_pow (2 * Real.pi * m) (hr m hm) k t).const_mul (tr m)
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [hF]; ring
  have hnorm : ∀ m, ∫ s in Ioi t, ‖F m s‖ = |tr m| * (Real.exp (-(2 * Real.pi * m * t)) *
        ((k.factorial : ℝ) / (2 * Real.pi * m) ^ (k + 1))) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hF, tr_zero]
    rw [← integral_shift_exp_pow (2 * Real.pi * m) (hr m hm) k t, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs' : t < s := hs
    simp only [hF, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hs'.le) k)]
    ring
  have hsum : Summable (fun m => ∫ s in Ioi t, ‖F m s‖) := by
    simp only [hnorm]
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
      ((summable_pow_exp 12 (c := 2 * Real.pi * t) (by positivity)).mul_left (C * k.factorial))
    · positivity
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [tr_zero]
      have h1 : |tr m| ≤ C * (m : ℝ) ^ 12 := by
        have := hC m
        rwa [tau_eq_tr, Complex.norm_real, Real.norm_eq_abs] at this
      have hm1 : (1 : ℝ) ≤ 2 * Real.pi * m := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [Real.pi_gt_three]
      have h2 : (k.factorial : ℝ) / (2 * Real.pi * m) ^ (k + 1) ≤ k.factorial := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [one_le_pow₀ (n := k + 1) hm1, (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)]
      calc |tr m| * (Real.exp (-(2 * Real.pi * m * t)) *
            ((k.factorial : ℝ) / (2 * Real.pi * m) ^ (k + 1)))
          ≤ (C * (m : ℝ) ^ 12) * (Real.exp (-(2 * Real.pi * m * t)) * k.factorial) := by
            gcongr
        _ = C * k.factorial * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * t * m))) := by
            rw [show -(2 * Real.pi * m * t) = -(2 * Real.pi * t * m) by ring]; ring
  have := integral_tsum_of_summable_integral_norm hint hsum
  have hL : ∫ s in Ioi t, Dr s * (s - t) ^ k = ∫ s in Ioi t, ∑' m, F m s := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs' : t < s := hs
    have hs0 : 0 < s := lt_trans ht hs'
    simp only [hF]
    rw [tsum_mul_right, (hasSum_Dr s hs0).tsum_eq]
  rw [hL, ← this]
  refine tsum_congr fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hF, tr_zero]
  rw [show ∫ s in Ioi t, F m s =
      tr m * ∫ s in Ioi t, (s - t) ^ k * Real.exp (-(2 * Real.pi * m * s)) by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [hF]; ring]
  rw [integral_shift_exp_pow (2 * Real.pi * m) (hr m hm) k t]

/-- The real series `∑_m τ(m) m⁻¹¹ e^{-2πmt}`, equal to `Δ̃(it)` (`etilde_axis`). -/
def Er (t : ℝ) : ℝ := ∑' m : ℕ, tr m * ((m : ℝ) ^ 11)⁻¹ * Real.exp (-(2 * Real.pi * m * t))

/-- `Δ̃(it) = Er t`. -/
theorem etilde_axis (t : ℝ) : etilde (Complex.I * t) = (Er t : ℂ) := by
  unfold etilde Er
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  unfold eterm
  rw [tau_eq_tr]
  have : Complex.exp (2 * Real.pi * Complex.I * m * (Complex.I * t)) =
      (Real.exp (-(2 * Real.pi * m * t)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [this]
  push_cast
  rw [zpow_neg, zpow_ofNat]

/-- `∫_t^∞ Δ(is) (s - t)¹⁰ ds = 10!/(2π)¹¹ · Er t` for `t > 0`. -/
theorem integral_Dr_shift_ten (t : ℝ) (ht : 0 < t) :
    ∫ s in Ioi t, Dr s * (s - t) ^ 10 = ((10 : ℕ).factorial / (2 * Real.pi) ^ 11) * Er t := by
  rw [integral_Dr_shift t ht 10, Er, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [tr_zero]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mul_pow]
  field_simp
  ring

end RamanujanPetersson
