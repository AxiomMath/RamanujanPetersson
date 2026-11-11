module

public import RamanujanPetersson.Modular.ES.ES.EichlerSeries
public import RamanujanPetersson.Modular.ES.ES.TauReal

/-!
# `Δ` on the imaginary axis

`Δ(is) = e^{-2πs} ∏ (1 - e^{-2πns})²⁴ > 0` and `Δ(i/s) = s¹² Δ(is)`.

## Main definitions

* `axisPt`: the point `i s ∈ ℍ`.
* `Dr`: the real function `s ↦ e^{-2πs} ∏_{n ≥ 1} (1 - e^{-2πns})²⁴`.

## Main results

* `disc_axis`: `Δ(is) = Dr s`.
* `Dr_pos`: `Dr s > 0`.
* `Dr_inv`: `Dr (1/s) = s¹² Dr s`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open ModularForm UpperHalfPlane Complex
open scoped MatrixGroups

/-- The point `i s ∈ ℍ`. -/
def axisPt (s : ℝ) (hs : 0 < s) : ℍ := ⟨Complex.I * s, by simpa using hs⟩

/-- `Δ(-1/z) = z¹² Δ(z)` for `z ∈ ℍ`. -/
theorem disc_S (z : ℍ) : discriminant (ModularGroup.S • z) = (z : ℂ) ^ 12 * discriminant z := by
  have e : discriminant (ModularGroup.S • z) * (z : ℂ) ^ (-12 : ℤ) = discriminant z := by
    have := congrFun discriminant_S_invariant z
    rw [ModularForm.SL_slash_def] at this
    simpa using this
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h : (z : ℂ) ^ (-12 : ℤ) * (z : ℂ) ^ 12 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hz]; simp
  calc discriminant (ModularGroup.S • z)
      = discriminant (ModularGroup.S • z) * ((z : ℂ) ^ (-12 : ℤ) * (z : ℂ) ^ 12) := by
        rw [h, mul_one]
    _ = (discriminant (ModularGroup.S • z) * (z : ℂ) ^ (-12 : ℤ)) * (z : ℂ) ^ 12 := by ring
    _ = _ := by rw [e]; ring

/-- The real function `s ↦ e^{-2πs} ∏_{n ≥ 1} (1 - e^{-2πns})²⁴`, equal to `Δ(is)` for `s > 0`
(`disc_axis`). -/
def Dr (s : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * s)) * ∏' n : ℕ, (1 - Real.exp (-(2 * Real.pi * s)) ^ (n + 1)) ^ 24

/-- At `z = is`, the `q`-parameter `e^{2πiz}` is `e^{-2πs}`. -/
theorem qParam_axis (s : ℝ) (hs : 0 < s) :
    Function.Periodic.qParam 1 ((axisPt s hs : ℍ) : ℂ) = (Real.exp (-(2 * Real.pi * s)) : ℂ) := by
  simp only [Function.Periodic.qParam, axisPt]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  simp only [div_one]
  ring_nf
  simp [Complex.I_sq]

/-- `Δ(is) = Dr s` for `s > 0`. -/
theorem disc_axis (s : ℝ) (hs : 0 < s) : discriminant (axisPt s hs) = (Dr s : ℂ) := by
  rw [discriminant_eq_q_prod, qParam_axis]
  unfold Dr
  push_cast
  congr 1
  have hemb : Topology.IsClosedEmbedding (⇑Complex.ofRealHom) :=
    Complex.isometry_ofReal.isClosedEmbedding
  have := Topology.IsClosedEmbedding.map_tprod (L := .unconditional ℕ) (g := Complex.ofRealHom)
    (fun n : ℕ => (1 - Real.exp (-(2 * Real.pi * s)) ^ (n + 1)) ^ 24) hemb
  simp only [Complex.ofRealHom_eq_coe] at this
  rw [this]
  refine tprod_congr fun n => ?_
  simp only [eta_q, qParam_axis]
  push_cast
  rfl

/-- `Dr s > 0` for `s > 0`. -/
theorem Dr_pos (s : ℝ) (hs : 0 < s) : 0 < Dr s := by
  have hne : Dr s ≠ 0 := by
    intro h
    have := discriminant_ne_zero (axisPt s hs)
    rw [disc_axis, h] at this
    simp at this
  have hnn : 0 ≤ Dr s := by
    unfold Dr
    refine mul_nonneg (Real.exp_pos _).le (tprod_nonneg fun n => ?_)
    exact Even.pow_nonneg (by decide) _
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- `Δ(i/s) = s¹² Δ(is)`: `Dr (1 / s) = s ^ 12 * Dr s` for `s > 0`. -/
theorem Dr_inv (s : ℝ) (hs : 0 < s) : Dr (1 / s) = s ^ 12 * Dr s := by
  have h := disc_S (axisPt s hs)
  have e : ModularGroup.S • axisPt s hs = axisPt (1 / s) (by positivity) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    simp only [axisPt, UpperHalfPlane.coe_mk]
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
    simp [Complex.I_sq]
  rw [e, disc_axis, disc_axis] at h
  have h2 : ((axisPt s hs : ℍ) : ℂ) ^ 12 = (s : ℂ) ^ 12 := by
    simp only [axisPt, UpperHalfPlane.coe_mk]
    rw [mul_pow]
    have : Complex.I ^ 12 = 1 := by
      rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, Complex.I_sq]; norm_num
    rw [this, one_mul]
  rw [h2] at h
  exact_mod_cast h

end RamanujanPetersson
