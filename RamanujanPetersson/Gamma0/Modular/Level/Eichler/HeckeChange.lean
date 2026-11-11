module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs

/-!
# Change of variables for the Eichler integral under an upper triangular matrix

For `M = [[a, b], [0, d]]` with `a, d > 0`, the Eichler integral
`eich w g z = ∫_0^∞ g(z + it) (it)^w i dt` satisfies
`d^w · eich w g ((az + b)/d) = (a^(w+1)/d) · eich w (g ∘ M) z`, where `(g ∘ M)(σ) = g((aσ + b)/d)`.

## Main results

* `eich_comp_upper_an2`: `d^w · eich w g ((az + b)/d) = (a^(w+1)/d) · eich w (g ∘ M) z`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open MeasureTheory Set

/-- For `a, d > 0` and `M = [[a, b], [0, d]]`:
`d^w · eich w g ((az + b)/d) = (a^(w+1)/d) · eich w (g ∘ M) z`, where `(g ∘ M)(σ) = g((aσ + b)/d)`.
-/
theorem eich_comp_upper_an2 (w : ℕ) (g : ℂ → ℂ) (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℂ) :
    (d : ℂ) ^ w * eich w g (((a : ℂ) * z + b) / d) =
      ((a : ℂ) ^ (w + 1) / d) * eich w (fun σ => g (((a : ℂ) * σ + b) / d)) z := by
  have hr : (0 : ℝ) < (a : ℝ) / d := by positivity
  set r : ℝ := (a : ℝ) / d with hrdef
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrC : (r : ℂ) = (a : ℂ) / d := by simp [hrdef]
  set φ : ℝ → ℂ := fun s => g (((a : ℂ) * z + b) / d + Complex.I * s) * (Complex.I * s) ^ w *
    Complex.I with hφ
  have h1 : eich w g (((a : ℂ) * z + b) / d) = ∫ s in Ioi (0 : ℝ), φ s := rfl
  have h2 := integral_comp_mul_left_Ioi φ 0 hr
  rw [mul_zero] at h2
  rw [h1, ← smul_inv_smul₀ hr.ne' (∫ s in Ioi (0 : ℝ), φ s), ← h2]
  simp only [eich]
  rw [Complex.real_smul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [hφ]
  have harg : ((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ) =
      ((a : ℂ) * (z + Complex.I * t) + b) / d := by
    push_cast; rw [hrC]; field_simp; ring
  rw [harg]
  push_cast
  rw [hrC]
  field_simp
  rw [show (a : ℂ) * Complex.I * t / d = ((a : ℂ) / d) * (Complex.I * t) by ring, mul_pow, div_pow]
  field_simp
  ring

end RamanujanPeterssonGeneral
