module

public import RamanujanPetersson.Modular.ES.ES.AxisInv

/-!
# `Δ̃(it) + t¹⁰ Δ̃(i/t) = (2π)¹¹/10! ∫_0^∞ Δ(is)(s - t)¹⁰ ds`

Splitting `(0, ∞)` at `t` and substituting `s = 1/u` on `(0, t)`, using `Δ(i/u) = u¹² Δ(iu)`,
reduces both halves to `∫_t^∞ Δ(is) (s - t)¹⁰ ds = 10!/(2π)¹¹ · Δ̃(it)`.

## Main results

* `integral_Dr_total`: `∫_0^∞ Δ(is) (s - t)¹⁰ ds = 10!/(2π)¹¹ · (Er t + t¹⁰ Er t⁻¹)` for `t > 0`.
* `integrableOn_Ioi_zero`: `s ↦ sʲ Δ(is)` is integrable on `(0, ∞)` for `j ≤ 10`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open MeasureTheory Set

/-- For `t, u > 0`: `u⁻² Δ(i/u) (u⁻¹ - t)¹⁰ = t¹⁰ Δ(iu) (u - t⁻¹)¹⁰`, with `Δ(is) = Dr s`. -/
theorem integrand_inv (t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    (u ^ 2)⁻¹ • (Dr u⁻¹ * (u⁻¹ - t) ^ 10) = t ^ 10 * (Dr u * (u - t⁻¹) ^ 10) := by
  have h := Dr_inv u hu
  rw [one_div] at h
  rw [h, smul_eq_mul]
  have hu0 : u ≠ 0 := hu.ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- `s ↦ Δ(is) (s - t)¹⁰` is integrable on `(0, t)` for `t > 0`. -/
theorem integrableOn_Dr_Ioo (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ 10) (Ioo 0 t) := by
  have ha : 0 < t⁻¹ := inv_pos.mpr ht
  have := (integrableOn_inv_iff t⁻¹ ha (fun s : ℝ => Dr s * (s - t) ^ 10)).mpr ?_
  · rwa [inv_inv] at this
  · have h2 := (integrableOn_Dr_shift t⁻¹ ha 10).const_mul (t ^ 10)
    refine IntegrableOn.congr_fun h2 (fun u hu => ?_) measurableSet_Ioi
    have hu' : 0 < u := lt_trans ha hu
    exact (integrand_inv t u ht hu').symm

/-- For `t > 0`, `∫_0^∞ Δ(is) (s - t)¹⁰ ds = 10!/(2π)¹¹ · (Er t + t¹⁰ Er t⁻¹)`. -/
theorem integral_Dr_total (t : ℝ) (ht : 0 < t) :
    ∫ s in Ioi 0, Dr s * (s - t) ^ 10 =
      ((10 : ℕ).factorial / (2 * Real.pi) ^ 11) * (Er t + t ^ 10 * Er t⁻¹) := by
  have ha : 0 < t⁻¹ := inv_pos.mpr ht
  have hIoc : IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ 10) (Ioc 0 t) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo enorm_ne_top).mpr (integrableOn_Dr_Ioo t ht)
  have hsplit : ∫ s in Ioi 0, Dr s * (s - t) ^ 10 =
      (∫ s in Ioc 0 t, Dr s * (s - t) ^ 10) + ∫ s in Ioi t, Dr s * (s - t) ^ 10 := by
    rw [← Ioc_union_Ioi_eq_Ioi ht.le]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc
      (integrableOn_Dr_shift t ht 10)
  have h2 : ∫ s in Ioc 0 t, Dr s * (s - t) ^ 10 =
      t ^ 10 * ∫ u in Ioi t⁻¹, Dr u * (u - t⁻¹) ^ 10 := by
    rw [integral_Ioc_eq_integral_Ioo]
    have := integral_inv_eq t⁻¹ ha (fun s : ℝ => Dr s * (s - t) ^ 10)
    rw [inv_inv] at this
    rw [this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    exact integrand_inv t u ht (lt_trans ha hu)
  rw [hsplit, h2, integral_Dr_shift_ten t ht, integral_Dr_shift_ten t⁻¹ ha]
  ring

/-- `s ↦ sʲ Δ(is)` is integrable on `(0, ∞)` for `j ≤ 10`. -/
theorem integrableOn_Ioi_zero (j : ℕ) (hj : j ≤ 10) :
    IntegrableOn (fun s : ℝ => s ^ j * Dr s) (Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ => s ^ j * Dr s) (Ioo 0 (1 : ℝ)⁻¹) := by
    rw [integrableOn_inv_iff 1 one_pos]
    refine (integrableOn_Ioi_one (10 - j)).congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu' : 0 < u := lt_trans one_pos hu
    have h := Dr_inv u hu'
    rw [one_div] at h
    simp only [smul_eq_mul, h]
    have hu0 : u ≠ 0 := hu'.ne'
    have e : (u ^ 2)⁻¹ * (u⁻¹) ^ j * u ^ 12 = u ^ (10 - j) := by
      have h12 : u ^ 12 = u ^ (10 - j) * u ^ j * u ^ 2 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h12, inv_pow]; field_simp
    calc u ^ (10 - j) * Dr u = ((u ^ 2)⁻¹ * (u⁻¹) ^ j * u ^ 12) * Dr u := by rw [e]
      _ = _ := by ring
  rw [inv_one] at h1
  have h2 : IntegrableOn (fun s : ℝ => s ^ j * Dr s) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo enorm_ne_top).mpr h1
  have := h2.union (integrableOn_Ioi_one j)
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at this

/-- `-(-i)ʲ (i t)^{10-j} = (-t)^{10-j}` for `j ≤ 10`. -/
theorem phase_alg (j : ℕ) (hj : j ≤ 10) (t : ℂ) :
    -(-Complex.I) ^ j * (Complex.I * t) ^ (10 - j) = (-t) ^ (10 - j) := by
  obtain ⟨m, hm⟩ : ∃ m, 10 - j = m := ⟨_, rfl⟩
  rw [hm]
  have hjm : j + m = 10 := by omega
  have h1 : ((-1 : ℂ) ^ j) * (-1) ^ m = 1 := by rw [← pow_add, hjm]; norm_num
  have h2 : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have h3 : (-1 : ℂ) ^ m = (-1) ^ j := by
    calc (-1 : ℂ) ^ m = (-1) ^ m * ((-1) ^ j * (-1) ^ j) := by rw [h2, mul_one]
      _ = ((-1) ^ j * (-1) ^ m) * (-1) ^ j := by ring
      _ = _ := by rw [h1, one_mul]
  have hI : Complex.I ^ j * Complex.I ^ m = -1 := by
    rw [← pow_add, hjm, show (10 : ℕ) = 2 * 5 by rfl, pow_mul, Complex.I_sq]; norm_num
  rw [neg_pow Complex.I, neg_pow t, mul_pow, h3]
  linear_combination (-(((-1 : ℂ) ^ j) * t ^ m)) * hI

end RamanujanPetersson
