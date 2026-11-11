module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeAux
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeChange

/-!
# Linearity of the Eichler integral, and integrability after an affine change of variable

The Eichler integral `eich w g z` is linear in `g` (for finite sums whose integrands are
integrable) and, for `z` in the upper half plane, depends only on the values of `g` on the upper
half plane. For natural numbers `a, d > 0` and `b`, and `z` in the upper half plane, the integrand
`t ↦ famF N (w + 2) f x ((a(z + it) + b)/d) (it)^w i` is integrable on `(0, ∞)`.

## Main results

* `eich_sum_an2`: `eich w (∑ᵢ cᵢ gᵢ) z = ∑ᵢ cᵢ · eich w gᵢ z` when each integrand is integrable.
* `eich_congr_an2`: `eich w g z = eich w h z` if `g = h` on the upper half plane.
* `eich_const_mul_an2`: `eich w (c · g) z = c · eich w g z`.
* `integrableOn_famF_scaled_an2`: integrability of
  `t ↦ famF N (w + 2) f x ((a(z + it) + b)/d) (it)^w i` on `(0, ∞)`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open MeasureTheory Set
open scoped MatrixGroups ModularForm
open CongruenceSubgroup

/-- If `t ↦ g i (z + it) · (it)^w · i` is integrable on `(0, ∞)` for each `i ∈ s`, then
`eich w (fun σ => ∑ i ∈ s, c i * g i σ) z = ∑ i ∈ s, c i * eich w (g i) z`. -/
theorem eich_sum_an2 {ι : Type*} (w : ℕ) (s : Finset ι) (c : ι → ℂ) (g : ι → ℂ → ℂ) (z : ℂ)
    (hg : ∀ i ∈ s, IntegrableOn (fun t : ℝ => g i (z + Complex.I * t) * (Complex.I * t) ^ w *
      Complex.I) (Ioi 0)) :
    eich w (fun σ => ∑ i ∈ s, c i * g i σ) z = ∑ i ∈ s, c i * eich w (g i) z := by
  unfold eich
  have : ∀ t : ℝ, (∑ i ∈ s, c i * g i (z + Complex.I * t)) * (Complex.I * t) ^ w * Complex.I =
      ∑ i ∈ s, c i * (g i (z + Complex.I * t) * (Complex.I * t) ^ w * Complex.I) := by
    intro t
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [this]
  rw [integral_finset_sum _ (fun i hi => (hg i hi).const_mul (c i))]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- For `0 < z.im`, `eich w g z = eich w h z` whenever `g σ = h σ` for all `σ` with `0 < σ.im`. -/
theorem eich_congr_an2 (w : ℕ) (g h : ℂ → ℂ) (z : ℂ) (hz : 0 < z.im)
    (hgh : ∀ σ : ℂ, 0 < σ.im → g σ = h σ) : eich w g z = eich w h z := by
  unfold eich
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : (0 : ℝ) < t := ht
  have him : 0 < (z + Complex.I * t).im := by simp; positivity
  simp only [hgh _ him]

/-- The Eichler integral commutes with scalar multiplication:
`eich w (fun σ => c * g σ) z = c * eich w g z`. -/
theorem eich_const_mul_an2 (w : ℕ) (g : ℂ → ℂ) (c z : ℂ) :
    eich w (fun σ => c * g σ) z = c * eich w g z := by
  unfold eich
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)

/-- For natural numbers `a, d > 0` and `b`, and `0 < z.im`, the function
`t ↦ famF N (w + 2) f x ((a(z + it) + b)/d) · (it)^w · i` is integrable on `(0, ∞)`. -/
theorem integrableOn_famF_scaled_an2 (N : ℕ) [NeZero N] (w : ℕ)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (x : PVec N) (a d b : ℕ) (ha : 0 < a) (hd : 0 < d)
    (z : ℂ) (hz : 0 < z.im) :
    IntegrableOn (fun t : ℝ => famF N ((w : ℤ) + 2) f x (((a : ℂ) * (z + Complex.I * t) + b) / d) *
      (Complex.I * t) ^ w * Complex.I) (Ioi 0) := by
  have hr : (0 : ℝ) < (a : ℝ) / d := by positivity
  set r : ℝ := (a : ℝ) / d with hrdef
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : 0 < (((a : ℂ) * z + b) / d).im := by
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero]
    positivity
  have h1 := integrableOn_famF_an2 N w f x (((a : ℂ) * z + b) / d) hu
  have h2 := (integrableOn_Ioi_comp_mul_left_iff _ 0 hr).2 (by simpa using h1)
  have h3 : IntegrableOn (fun t : ℝ => ((r : ℂ) ^ w)⁻¹ *
      (famF N ((w : ℤ) + 2) f x (((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ)) *
        (Complex.I * ((r * t : ℝ) : ℂ)) ^ w * Complex.I)) (Ioi 0) := Integrable.const_mul h2 _
  refine IntegrableOn.congr_fun h3 (fun t ht => ?_) measurableSet_Ioi
  have hrC : (r : ℂ) = (a : ℂ) / d := by simp [hrdef]
  have harg : ((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ) =
      ((a : ℂ) * (z + Complex.I * t) + b) / d := by
    push_cast; rw [hrC]; field_simp; ring
  rw [harg]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [mul_pow]
  field_simp
  simp only [mul_pow]
  ring

end RamanujanPeterssonGeneral
