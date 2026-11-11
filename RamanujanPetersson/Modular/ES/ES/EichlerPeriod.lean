module

public import RamanujanPetersson.Modular.ES.ES.AxisMoments

/-!
# The period function of `Δ`

`Δ̃(z) - z¹⁰ Δ̃(-1/z)` is a polynomial with coefficients `-(-i)ʲ c_j`, `c_j > 0`. Both sides are
holomorphic on `ℍ`; they agree on the imaginary axis by `integral_Dr_total`.

## Main definitions

* `cc`: the constants `c_j = (2π)¹¹/10! · (10 choose j) · Mom j`.

## Main results

* `etilde_period`: `Δ̃(z) - z¹⁰ Δ̃(-1/z) = ∑_{j ≤ 10} -(-i)ʲ c_j z^{10-j}` on `ℍ` with all
  `c_j > 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open MeasureTheory Set Filter Topology

/-- The constants `c_j = (2π)¹¹/10! · (10 choose j) · Mom j`. -/
def cc (j : ℕ) : ℝ := ((2 * Real.pi) ^ 11 / (10 : ℕ).factorial) * (Nat.choose 10 j : ℝ) * Mom j

/-- `c_j > 0` for `j ≤ 10`. -/
theorem cc_pos (j : ℕ) (hj : j ≤ 10) : 0 < cc j := by
  unfold cc
  have := Mom_pos j hj
  have : (0 : ℝ) < Nat.choose 10 j := by exact_mod_cast Nat.choose_pos hj
  positivity

/-- On the imaginary axis: `Δ̃(it) - (it)¹⁰ Δ̃(-1/(it)) = ∑_{j ≤ 10} -(-i)ʲ c_j (it)^{10-j}` for
`t > 0`. -/
theorem axis_identity (t : ℝ) (ht : 0 < t) :
    etilde (Complex.I * t) - (Complex.I * t) ^ 10 * etilde (-1 / (Complex.I * t)) =
      ∑ j ∈ Finset.range 11, (-(-Complex.I) ^ j * (cc j : ℂ)) * (Complex.I * t) ^ (10 - j) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e1 : -1 / (Complex.I * (t : ℂ)) = Complex.I * ((t⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
    simp [Complex.I_sq]
  rw [e1, etilde_axis, etilde_axis]
  have hreal : Er t + t ^ 10 * Er t⁻¹ = ∑ j ∈ Finset.range 11, cc j * (-t) ^ (10 - j) := by
    have h1 := integral_Dr_total t ht
    rw [integral_Dr_expand] at h1
    have hk : ((10 : ℕ).factorial : ℝ) / (2 * Real.pi) ^ 11 ≠ 0 := by positivity
    have h2 : (2 * Real.pi) ^ 11 / ((10 : ℕ).factorial : ℝ) *
        ∑ j ∈ Finset.range 11, (Nat.choose 10 j : ℝ) * (-t) ^ (10 - j) * Mom j =
          Er t + t ^ 10 * Er t⁻¹ := by
      rw [h1]; field_simp
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cc; ring
  have hI10 : (Complex.I * (t : ℂ)) ^ 10 = -((t : ℂ) ^ 10) := by
    rw [mul_pow, show (10 : ℕ) = 2 * 5 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hL : (Er t : ℂ) - (Complex.I * t) ^ 10 * (Er t⁻¹ : ℂ) =
      ((Er t + t ^ 10 * Er t⁻¹ : ℝ) : ℂ) := by
    rw [hI10]; push_cast; ring
  rw [hL, hreal]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have := phase_alg j (by have := Finset.mem_range.mp hj; omega) (t : ℂ)
  calc (cc j : ℂ) * (-(t : ℂ)) ^ (10 - j)
      = (cc j : ℂ) * (-(-Complex.I) ^ j * (Complex.I * t) ^ (10 - j)) := by rw [this]
    _ = _ := by ring

/-- `Δ̃` is holomorphic on `ℍ`. -/
theorem differentiableOn_etilde : DifferentiableOn ℂ etilde {z : ℂ | 0 < z.im} :=
  differentiableOn_etilde_series

/-- `z ↦ Δ̃(z) - z¹⁰ Δ̃(-1/z)` is holomorphic on `ℍ`. -/
theorem differentiableOn_lhs : DifferentiableOn ℂ
    (fun z : ℂ => etilde z - z ^ 10 * etilde (-1 / z)) {z : ℂ | 0 < z.im} := by
  refine differentiableOn_etilde.sub ((differentiableOn_id.pow 10).mul ?_)
  refine differentiableOn_etilde.comp (differentiableOn_const _ |>.div differentiableOn_id
    (fun z hz => ?_)) (fun z hz => ?_)
  · intro h; have : (0 : ℝ) < z.im := hz; rw [h] at this; simp at this
  · have hz' : 0 < z.im := hz
    change 0 < (-1 / z).im
    rw [Complex.div_im]
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, zero_mul,
      zero_div, zero_sub]
    rw [neg_mul, one_mul, neg_div, neg_neg]
    have hn : 0 < Complex.normSq z :=
      Complex.normSq_pos.mpr (fun h => by rw [h] at hz'; simp at hz')
    positivity

/-- The period polynomial of `Δ`: there are `c_j > 0` (`j ≤ 10`) with
`Δ̃(z) - z¹⁰ Δ̃(-1/z) = ∑_{j ≤ 10} -(-i)ʲ c_j z^{10-j}` for all `z ∈ ℍ`. -/
theorem etilde_period : ∃ c : ℕ → ℝ, (∀ j ≤ 10, 0 < c j) ∧ ∀ z : ℂ, 0 < z.im →
    etilde z - z ^ 10 * etilde (-1 / z) =
      ∑ j ∈ Finset.range 11, (-(-Complex.I) ^ j * c j) * z ^ (10 - j) := by
  refine ⟨cc, cc_pos, fun z hz => ?_⟩
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hpoly : DifferentiableOn ℂ
      (fun z : ℂ => ∑ j ∈ Finset.range 11, (-(-Complex.I) ^ j * (cc j : ℂ)) * z ^ (10 - j))
      {z : ℂ | 0 < z.im} := by
    apply Differentiable.differentiableOn
    fun_prop
  have heq := (differentiableOn_lhs.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hpoly.analyticOnNhd hU) (convex_halfSpace_im_gt 0).isPreconnected
    (show Complex.I ∈ {z : ℂ | 0 < z.im} by simp) ?_
  · exact heq hz
  · have htend : Tendsto (fun t : ℝ => Complex.I * (t : ℂ)) (𝓝[>] 1) (𝓝[≠] Complex.I) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous (fun t : ℝ => Complex.I * (t : ℂ)) := by fun_prop
        simpa using this.tendsto 1 |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        intro h
        have := congrArg Complex.im h
        simp at this
        have ht' : (1 : ℝ) < t := ht
        linarith
    refine htend.frequently ?_
    refine (Filter.Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (1 : ℝ) < t := ht
    exact axis_identity t (by linarith)

end RamanujanPetersson
