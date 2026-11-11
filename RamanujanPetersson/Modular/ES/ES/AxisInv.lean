module

public import RamanujanPetersson.Modular.ES.ES.AxisInt

/-!
# The substitution `s ↦ 1/s` on the half-line

For `a > 0`, the substitution `s = 1/u` turns integrals over `(0, a⁻¹)` into integrals over
`(a, ∞)`: `∫_0^{a⁻¹} h(s) ds = ∫_a^∞ u⁻² h(u⁻¹) du`.

## Main results

* `integrableOn_inv_iff`: integrability is preserved by the substitution.
* `integral_inv_eq`: the change of variables formula.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open MeasureTheory Set

/-- `u ↦ u⁻¹` maps `(a, ∞)` onto `(0, a⁻¹)` for `a > 0`. -/
theorem inv_image_Ioi (a : ℝ) (ha : 0 < a) : (fun u : ℝ => u⁻¹) '' Ioi a = Ioo 0 a⁻¹ := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : a < u := hu
    have : 0 < u := lt_trans ha hu'
    exact ⟨inv_pos.mpr this, (inv_lt_inv₀ this ha).mpr hu'⟩
  · rintro ⟨h0, h1⟩
    refine ⟨x⁻¹, ?_, inv_inv x⟩
    change a < x⁻¹
    rw [lt_inv_comm₀ ha h0]; exact h1

/-- `u ↦ u⁻¹` has derivative `-(u²)⁻¹` within `(a, ∞)` at every `u > a`, for `a > 0`. -/
theorem hasDerivWithin_inv (a : ℝ) (ha : 0 < a) :
    ∀ u ∈ Ioi a, HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) (Ioi a) u := by
  intro u hu
  have : u ≠ 0 := (lt_trans ha hu).ne'
  exact (hasDerivAt_inv this).hasDerivWithinAt

/-- `u ↦ u⁻¹` is injective on `(a, ∞)`. -/
theorem injOn_inv (a : ℝ) : InjOn (fun u : ℝ => u⁻¹) (Ioi a) := fun _x _ _y _ h => inv_injective h

/-- Substitution `s = 1/u`: for `a > 0`, `h` is integrable on `(0, a⁻¹)` if and only if
`u ↦ u⁻² h(u⁻¹)` is integrable on `(a, ∞)`. -/
theorem integrableOn_inv_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ)
    (ha : 0 < a) (h : ℝ → E) :
    IntegrableOn h (Ioo 0 a⁻¹) ↔ IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹ • h u⁻¹) (Ioi a) := by
  rw [← inv_image_Ioi a ha,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun u : ℝ => u⁻¹)
      (f' := fun u => -(u ^ 2)⁻¹) measurableSet_Ioi (hasDerivWithin_inv a ha) (injOn_inv a) h]
  refine integrableOn_congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]

/-- Substitution `s = 1/u`: `∫_0^{a⁻¹} h(s) ds = ∫_a^∞ u⁻² h(u⁻¹) du` for `a > 0`. -/
theorem integral_inv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (ha : 0 < a)
    (h : ℝ → E) :
    ∫ s in Ioo 0 a⁻¹, h s = ∫ u in Ioi a, (u ^ 2)⁻¹ • h u⁻¹ := by
  rw [← inv_image_Ioi a ha,
    integral_image_eq_integral_abs_deriv_smul (f := fun u : ℝ => u⁻¹)
      (f' := fun u => -(u ^ 2)⁻¹) measurableSet_Ioi (hasDerivWithin_inv a ha) (injOn_inv a) h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]

end RamanujanPetersson
