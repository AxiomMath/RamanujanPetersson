module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Real Gamma-type integrals on a half-line

For `r > 0`, `∫_0^∞ uᵏ e^{-ru} du = k!/r^{k+1}`, and after the translation `s = u + t`,
`∫_t^∞ (s - t)ᵏ e^{-rs} ds = e^{-rt} k!/r^{k+1}`.

## Main results

* `integral_exp_pow`: `∫_0^∞ uᵏ e^{-ru} du = k!/r^{k+1}`.
* `integral_shift_exp_pow`: `∫_t^∞ (s - t)ᵏ e^{-rs} ds = e^{-rt} k!/r^{k+1}`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open MeasureTheory Set

/-- `u ↦ uᵏ e^{-ru}` is integrable on `(0, ∞)` for `r > 0`. -/
theorem integrableOn_exp_pow (r : ℝ) (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(r * u))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := r)
    (by have : (0 : ℝ) ≤ k := by positivity
        linarith) one_pos hr
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

/-- `∫_0^∞ uᵏ e^{-ru} du = k!/r^{k+1}` for `r > 0`. -/
theorem integral_exp_pow (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(r * u)) = (k.factorial : ℝ) / r ^ (k + 1) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := r) (by positivity) hr
  simp only [add_sub_cancel_right, Real.rpow_natCast] at this
  have hg : Real.Gamma ((k : ℝ) + 1) = k.factorial := by
    exact_mod_cast Real.Gamma_nat_eq_factorial k
  rw [this, hg, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    one_div, inv_pow]
  ring
/-- The translation `u ↦ u + t` maps `(0, ∞)` onto `(t, ∞)`. -/
theorem shift_image (t : ℝ) : (fun u : ℝ => u + t) '' Ioi 0 = Ioi t := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro hx; exact ⟨x - t, by simpa using hx, by ring⟩

/-- The translation `u ↦ u + t` has derivative `1` within `(0, ∞)`. -/
theorem hasDerivWithin_shift (t : ℝ) :
    ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u + t) 1 (Ioi 0) x :=
  fun x _ => ((hasDerivAt_id' x).add_const t).hasDerivWithinAt

/-- `s ↦ (s - t)ᵏ e^{-rs}` is integrable on `(t, ∞)` for `r > 0`. -/
theorem integrableOn_shift_exp_pow (r : ℝ) (hr : 0 < r) (k : ℕ) (t : ℝ) :
    IntegrableOn (fun s : ℝ => (s - t) ^ k * Real.exp (-(r * s))) (Ioi t) := by
  rw [← shift_image t,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun u : ℝ => u + t)
      (f' := fun _ => 1) measurableSet_Ioi (hasDerivWithin_shift t)
      (fun x _ y _ h => by simpa using h)]
  have := (integrableOn_exp_pow r hr k).mul_const (Real.exp (-(r * t)))
  refine IntegrableOn.congr_fun this (fun u _ => ?_) measurableSet_Ioi
  simp only [abs_one, smul_eq_mul, add_sub_cancel_right]
  rw [mul_assoc, ← Real.exp_add, show -(r * u) + -(r * t) = -(r * (u + t)) by ring, one_mul]

/-- `∫_t^∞ (s - t)ᵏ e^{-rs} ds = e^{-rt} k!/r^{k+1}` for `r > 0`. -/
theorem integral_shift_exp_pow (r : ℝ) (hr : 0 < r) (k : ℕ) (t : ℝ) :
    ∫ s in Ioi t, (s - t) ^ k * Real.exp (-(r * s)) =
      Real.exp (-(r * t)) * ((k.factorial : ℝ) / r ^ (k + 1)) := by
  rw [← shift_image t,
    integral_image_eq_integral_abs_deriv_smul (f := fun u : ℝ => u + t) (f' := fun _ => 1)
      measurableSet_Ioi (hasDerivWithin_shift t)
      (fun x _ y _ h => by simpa using h)]
  simp only [abs_one, smul_eq_mul, add_sub_cancel_right]
  rw [← integral_exp_pow r hr k, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  rw [show -(r * (u + t)) = -(r * u) + -(r * t) by ring, Real.exp_add]
  ring

end RamanujanPetersson
