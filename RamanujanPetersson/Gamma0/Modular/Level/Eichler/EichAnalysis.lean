module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Analytic properties of the Eichler integral `eich`

Let `g` be holomorphic on the upper half plane `UHPAn3`, with exponential decay on every half plane
`Im z ≥ ε`, `ε > 0` (`ExpDecayAn3 g`). Then `eich m g` is holomorphic on `UHPAn3`, with
`(eich 0 g)' = -g` and `(eich (m + 1) g)' = -(m + 1) eich m g`; it is bounded on `Im z ≥ 1`; and if
it agrees on `UHPAn3` with a polynomial of degree `≤ m`, then `g = 0` on `UHPAn3`.

## Main definitions

* `ExpDecayAn3 g`: for every `ε > 0` there are `C` and `c > 0` with `‖g τ‖ ≤ C exp(-c Im τ)` for
  `Im τ ≥ ε`.
* `UHPAn3`: the upper half plane `{z : ℂ | 0 < z.im}`.
* `eichIntAn3 m g z t`: the integrand `g(z + it) (it)^m i` of `eich m g z`.

## Main results

* `hasDerivAt_eich_an3`: the derivative of `eich m g` is `eich m g'`.
* `eich_zero_deriv_an3`, `eich_succ_deriv_an3`: `eich 0 g' = -g` and
  `eich (m + 1) g' = -(m + 1) eich m g` on `UHPAn3`.
* `differentiableOn_eich_an3`: `eich m g` is holomorphic on `UHPAn3`.
* `norm_eich_le_an3`: `eich m g` is bounded on `Im z ≥ 1`.
* `eich_poly_zero_an3`: if `eich m g` agrees on `UHPAn3` with a polynomial of degree `≤ m`, then
  `g = 0` on `UHPAn3`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open MeasureTheory Set Filter Topology

/-- Exponential decay of `g` on every half plane `Im τ ≥ ε`, `ε > 0`: there are `C` and `c > 0`
(depending on `ε`) with `‖g τ‖ ≤ C exp(-c Im τ)` for `Im τ ≥ ε`. -/
def ExpDecayAn3 (g : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ τ : ℂ, ε ≤ τ.im → ‖g τ‖ ≤ C * Real.exp (-c * τ.im)

/-- The upper half plane `{z : ℂ | 0 < z.im}`, as a subset of `ℂ`. -/
abbrev UHPAn3 : Set ℂ := {z : ℂ | 0 < z.im}

/-- The upper half plane `UHPAn3` is open. -/
theorem isOpen_UHP_an3 : IsOpen UHPAn3 := isOpen_lt continuous_const Complex.continuous_im

/-- For `c > 0`, `t ↦ t ^ m * exp(-c t)` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_exp_an3 (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-c * t)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := c)
    (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith) one_pos hc
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

/-- The integrand `g(z + it) (it)^m i` of the Eichler integral `eich m g z`. -/
def eichIntAn3 (m : ℕ) (g : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  g (z + Complex.I * t) * (Complex.I * t) ^ m * Complex.I

/-- `eich m g z` is the integral of `eichIntAn3 m g z t` over `t ∈ (0, ∞)`. -/
theorem eich_eq_an3 (m : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    eich m g z = ∫ t in Ioi (0 : ℝ), eichIntAn3 m g z t := rfl

/-- If `‖g τ‖ ≤ C exp(-c Im τ)` for `Im τ ≥ ε`, with `c > 0` and `0 ≤ ε ≤ Im z`, then
`‖eichIntAn3 m g z t‖ ≤ |C| t^m exp(-c t)` for `t > 0`. -/
theorem norm_eichInt_le_an3 {g : ℂ → ℂ} (m : ℕ) {ε C c : ℝ} (hc : 0 < c)
    (hg : ∀ τ : ℂ, ε ≤ τ.im → ‖g τ‖ ≤ C * Real.exp (-c * τ.im)) {z : ℂ} (hz : ε ≤ z.im)
    (hε : 0 ≤ ε) {t : ℝ} (ht : 0 < t) :
    ‖eichIntAn3 m g z t‖ ≤ |C| * (t ^ m * Real.exp (-c * t)) := by
  unfold eichIntAn3
  have him : (z + Complex.I * t).im = z.im + t := by simp
  have h1 := hg (z + Complex.I * t) (by rw [him]; linarith)
  rw [him] at h1
  have h2 : Real.exp (-c * (z.im + t)) ≤ Real.exp (-c * t) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h3 : ‖g (z + Complex.I * t)‖ ≤ |C| * Real.exp (-c * t) :=
    h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (by gcongr))
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, mul_one, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg ht.le, one_mul]
  calc ‖g (z + Complex.I * t)‖ * t ^ m ≤ |C| * Real.exp (-c * t) * t ^ m := by gcongr
    _ = |C| * (t ^ m * Real.exp (-c * t)) := by ring

/-- For `g` continuous on the upper half plane and `z` in it, `t ↦ eichIntAn3 m g z t` is
continuous on `(0, ∞)`. -/
theorem continuousOn_eichInt_an3 {g : ℂ → ℂ} (hcont : ContinuousOn g UHPAn3) (m : ℕ) (z : ℂ)
    (hz : z ∈ UHPAn3) : ContinuousOn (eichIntAn3 m g z) (Ioi 0) := by
  unfold eichIntAn3
  have hmaps : MapsTo (fun t : ℝ => z + Complex.I * t) (Ioi 0) UHPAn3 := fun t ht => by
    simp only [UHPAn3, mem_setOf_eq, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have : 0 < z.im := hz
    have : (0:ℝ) < t := ht
    simp; linarith
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const
  · exact hcont.comp (by fun_prop) hmaps
  · fun_prop

/-- For `g` continuous on the upper half plane with `ExpDecayAn3 g`, and `z` in the upper half
plane, `t ↦ eichIntAn3 m g z t` is integrable on `(0, ∞)`. -/
theorem integrableOn_eichInt_an3 {g : ℂ → ℂ} (hcont : ContinuousOn g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) : IntegrableOn (eichIntAn3 m g z) (Ioi 0) := by
  obtain ⟨C, c, hc, hg⟩ := hdec z.im hz
  refine Integrable.mono' ((integrableOn_pow_exp_an3 m hc).const_mul |C|)
    ((continuousOn_eichInt_an3 hcont m z hz).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_eichInt_le_an3 m hc hg le_rfl (le_of_lt hz) ht

/-- If `ExpDecayAn3 g`, then `eich m g` is bounded on the half plane `Im z ≥ 1`. -/
theorem norm_eich_le_an3 {g : ℂ → ℂ} (hdec : ExpDecayAn3 g) (m : ℕ) :
    ∃ B : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖eich m g z‖ ≤ B := by
  obtain ⟨C, c, hc, hg⟩ := hdec 1 one_pos
  refine ⟨∫ t in Ioi (0:ℝ), |C| * (t ^ m * Real.exp (-c * t)), fun z hz => ?_⟩
  rw [eich_eq_an3]
  refine norm_integral_le_of_norm_le ((integrableOn_pow_exp_an3 m hc).const_mul |C|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_eichInt_le_an3 m hc hg hz zero_le_one ht

/-- If `g` is holomorphic on the upper half plane and `ExpDecayAn3 g`, then
`ExpDecayAn3 (deriv g)`. -/
theorem expDecay_deriv_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g) :
    ExpDecayAn3 (deriv g) := by
  intro ε hε
  obtain ⟨C, c, hc, hg⟩ := hdec (ε / 2) (by linarith)
  refine ⟨|C| * Real.exp (c * (ε / 2)) / (ε / 2), c, hc, fun τ hτ => ?_⟩
  have hR : 0 < ε / 2 := by linarith
  have hsub : Metric.closedBall τ (ε / 2) ⊆ UHPAn3 := fun u hu => by
    have := Complex.abs_im_le_norm (u - τ)
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h2 : |(u - τ).im| ≤ ε / 2 := this.trans hu
    have h3 := (abs_le.mp h2).1
    simp only [UHPAn3, mem_setOf_eq]
    simp at h3
    linarith
  have hdc : DiffContOnCl ℂ g (Metric.ball τ (ε / 2)) :=
    ⟨(hd.mono ((Metric.ball_subset_closedBall).trans hsub)),
      (hd.continuousOn.mono (by rw [closure_ball _ hR.ne']; exact hsub))⟩
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := τ) (R := ε / 2)
    (C := |C| * Real.exp (-c * (τ.im - ε / 2))) hR hdc (fun u hu => by
      have hu' : dist u τ = ε / 2 := hu
      have := Complex.abs_im_le_norm (u - τ)
      rw [← dist_eq_norm, hu'] at this
      have h3 := (abs_le.mp this).1
      simp at h3
      have h4 := hg u (by linarith)
      calc ‖g u‖ ≤ C * Real.exp (-c * u.im) := h4
        _ ≤ |C| * Real.exp (-c * u.im) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * Real.exp (-c * (τ.im - ε / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
            apply Real.exp_le_exp.mpr
            nlinarith)
  refine key.trans (le_of_eq ?_)
  rw [show -c * (τ.im - ε / 2) = c * (ε / 2) + -c * τ.im by ring, Real.exp_add]
  ring

/-- For `g` holomorphic on the upper half plane with `ExpDecayAn3 g`, the derivative of `eich m g`
at a point `z` of the upper half plane is `eich m (deriv g) z`. -/
theorem hasDerivAt_eich_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) : HasDerivAt (eich m g) (eich m (deriv g) z) z := by
  have hzi : 0 < z.im := hz
  have hcont := hd.continuousOn
  have hdec' := expDecay_deriv_an3 hd hdec
  obtain ⟨C, c, hc, hg'⟩ := hdec' (z.im / 2) (by linarith)
  have hball : ∀ x ∈ Metric.ball z (z.im / 2), z.im / 2 ≤ x.im ∧ x ∈ UHPAn3 := fun x hx => by
    have := Complex.abs_im_le_norm (x - z)
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h3 := (abs_lt.mp (this.trans_lt hx)).1
    simp at h3
    exact ⟨by linarith, by show 0 < x.im; linarith⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun (x : ℂ) (t : ℝ) => eichIntAn3 m g x t) (F' := fun (x : ℂ) (t : ℝ) => eichIntAn3 m (deriv g) x t)
    (x₀ := z) (bound := fun t => |C| * (t ^ m * Real.exp (-c * t))) (s := Metric.ball z (z.im / 2))
    (Metric.ball_mem_nhds z (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · have : ∀ᶠ x in 𝓝 z, x ∈ UHPAn3 := isOpen_UHP_an3.mem_nhds hz
    filter_upwards [this] with x hx
    exact (continuousOn_eichInt_an3 hcont m x hx).aestronglyMeasurable measurableSet_Ioi
  · exact integrableOn_eichInt_an3 hcont hdec m hz
  · exact (continuousOn_eichInt_an3 ((hd.analyticOnNhd isOpen_UHP_an3).deriv.continuousOn) m z hz).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    exact norm_eichInt_le_an3 m hc hg' (hball x hx).1 (by linarith) ht
  · exact (integrableOn_pow_exp_an3 m hc).const_mul |C|
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have hx' := (hball x hx).2
    have hmem : x + Complex.I * t ∈ UHPAn3 := by
      show 0 < (x + Complex.I * t).im
      have : (0:ℝ) < t := ht
      have : 0 < x.im := hx'
      simp; linarith
    have hga : HasDerivAt g (deriv g (x + Complex.I * t)) (x + Complex.I * t) :=
      (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hmem)).hasDerivAt
    unfold eichIntAn3
    exact ((hga.comp_add_const x (Complex.I * t)).mul_const _).mul_const _

/-- For `c > 0`, `t ^ k * exp(-c t) → 0` as `t → ∞`. -/
theorem tendsto_pow_exp_an3 (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hc)).const_mul ((c ^ k)⁻¹)
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp, id]
  rw [mul_pow, neg_mul]
  field_simp

/-- For `g` holomorphic on the upper half plane, `z` in it and `t > 0`, the derivative of
`t ↦ g(z + it) (it)^k` at `t` is `g'(z + it) i (it)^k + g(z + it) k (it)^(k-1) i`. -/
theorem hasDerivAt_u_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (k : ℕ) {z : ℂ}
    (hz : z ∈ UHPAn3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ k)
      (deriv g (z + Complex.I * t) * Complex.I * (Complex.I * t) ^ k +
        g (z + Complex.I * t) * ((k : ℂ) * (Complex.I * t) ^ (k - 1) * Complex.I)) t := by
  have hmem : z + Complex.I * t ∈ UHPAn3 := by
    show 0 < (z + Complex.I * t).im
    have : 0 < z.im := hz
    simp; linarith
  have hga : HasDerivAt g (deriv g (z + Complex.I * t)) (z + Complex.I * t) :=
    (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hmem)).hasDerivAt
  have hk : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I)
  have hk' : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I t := hk.const_add z
  have h1 : HasDerivAt (fun t : ℝ => g (z + Complex.I * (t : ℂ)))
      (deriv g (z + Complex.I * t) * Complex.I) t := hga.comp t hk'
  have h3 : HasDerivAt (fun t : ℝ => (Complex.I * (t : ℂ)) ^ k)
      ((k : ℂ) * (Complex.I * t) ^ (k - 1) * Complex.I) t :=
    (hasDerivAt_pow k (Complex.I * (t : ℂ))).comp t hk
  exact h1.mul h3

/-- If `ExpDecayAn3 g` and `0 < z.im`, then `g(z + it) (it)^k → 0` as `t → ∞`. -/
theorem tendsto_u_an3 {g : ℂ → ℂ} (hdec : ExpDecayAn3 g) (k : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) :
    Tendsto (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ k) atTop (𝓝 0) := by
  obtain ⟨C, c, hc, hg⟩ := hdec z.im hz
  have h0 : Tendsto (fun t : ℝ => |C| * (t ^ k * Real.exp (-c * t))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_exp_an3 k hc).const_mul |C|
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h := norm_eichInt_le_an3 k hc hg le_rfl (le_of_lt (show 0 < z.im from hz)) ht
  unfold eichIntAn3 at h
  rw [norm_mul, Complex.norm_I, mul_one] at h
  exact h

/-- For `g` holomorphic on the upper half plane with `ExpDecayAn3 g`, and `z` in the upper half
plane, `eich 0 (deriv g) z = -g z`. -/
theorem eich_zero_deriv_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    {z : ℂ} (hz : z ∈ UHPAn3) : eich 0 (deriv g) z = - g z := by
  have hdec' := expDecay_deriv_an3 hd hdec
  have hmem : ∀ t : ℝ, 0 < t → z + Complex.I * t ∈ UHPAn3 := fun t ht => by
    show 0 < (z + Complex.I * t).im
    have : 0 < z.im := hz
    simp; linarith
  have hcz : ContinuousWithinAt (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ 0)
      (Ici 0) 0 := by
    have hga : ContinuousAt g (z + Complex.I * ((0:ℝ):ℂ)) := by
      have : z + Complex.I * ((0:ℝ):ℂ) = z := by simp
      rw [this]
      exact (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hz)).continuousAt
    exact ((hga.comp (f := fun t : ℝ => z + Complex.I * (t:ℂ)) (by fun_prop)).mul
      continuousAt_const).continuousWithinAt
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0:ℝ)) (m := (0:ℂ))
    (f := fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ 0) (f' := eichIntAn3 0 (deriv g) z)
    hcz (fun t ht => (hasDerivAt_u_an3 hd 0 hz ht).congr_deriv (by simp [eichIntAn3]))
    (integrableOn_eichInt_an3 (hd.analyticOnNhd isOpen_UHP_an3).deriv.continuousOn hdec' 0 hz)
    (tendsto_u_an3 hdec 0 hz)
  rw [eich_eq_an3, key]
  simp

/-- For `g` holomorphic on the upper half plane with `ExpDecayAn3 g`, and `z` in the upper half
plane, `eich (m + 1) (deriv g) z = -(m + 1) * eich m g z`. -/
theorem eich_succ_deriv_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) :
    eich (m + 1) (deriv g) z = - ((m + 1 : ℕ) : ℂ) * eich m g z := by
  have hdec' := expDecay_deriv_an3 hd hdec
  have hdcont := (hd.analyticOnNhd isOpen_UHP_an3).deriv.continuousOn
  have hcz : ContinuousWithinAt (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ (m + 1))
      (Ici 0) 0 := by
    have hga : ContinuousAt g (z + Complex.I * ((0:ℝ):ℂ)) := by
      have : z + Complex.I * ((0:ℝ):ℂ) = z := by simp
      rw [this]
      exact (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hz)).continuousAt
    exact ((hga.comp (f := fun t : ℝ => z + Complex.I * (t:ℂ)) (by fun_prop)).mul
      (by fun_prop)).continuousWithinAt
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0:ℝ)) (m := (0:ℂ))
    (f := fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ (m + 1))
    (f' := fun t => eichIntAn3 (m + 1) (deriv g) z t + ((m + 1 : ℕ) : ℂ) * eichIntAn3 m g z t)
    hcz (fun t ht => (hasDerivAt_u_an3 hd (m + 1) hz ht).congr_deriv (by
      simp only [eichIntAn3]; push_cast; ring_nf))
    ((integrableOn_eichInt_an3 hdcont hdec' (m + 1) hz).add
      ((integrableOn_eichInt_an3 hd.continuousOn hdec m hz).const_mul _))
    (tendsto_u_an3 hdec (m + 1) hz)
  rw [integral_add (integrableOn_eichInt_an3 hdcont hdec' (m + 1) hz)
    ((integrableOn_eichInt_an3 hd.continuousOn hdec m hz).const_mul _), integral_const_mul] at key
  rw [eich_eq_an3, eich_eq_an3]
  have : (0:ℂ) - g (z + Complex.I * ((0:ℝ):ℂ)) * (Complex.I * ((0:ℝ):ℂ)) ^ (m + 1) = 0 := by
    simp
  rw [this] at key
  linear_combination key

/-- For `g` holomorphic on the upper half plane with `ExpDecayAn3 g`, `eich m g` is holomorphic on
the upper half plane. -/
theorem differentiableOn_eich_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) : DifferentiableOn ℂ (eich m g) UHPAn3 := fun z hz =>
  (hasDerivAt_eich_an3 hd hdec m hz).differentiableAt.differentiableWithinAt

/-- For `g` holomorphic on the upper half plane with `ExpDecayAn3 g`: if `eich m g` agrees on the
upper half plane with a polynomial of degree `≤ m`, then `g = 0` on the upper half plane. -/
theorem eich_poly_zero_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) : ∀ P : Polynomial ℂ, P.natDegree ≤ m → (∀ z ∈ UHPAn3, eich m g z = P.eval z) →
      ∀ z ∈ UHPAn3, g z = 0 := by
  induction m with
  | zero =>
    intro P hP h z hz
    have hPc := Polynomial.eq_C_of_natDegree_le_zero hP
    have hev : eich 0 g =ᶠ[𝓝 z] fun _ => P.coeff 0 := by
      filter_upwards [isOpen_UHP_an3.mem_nhds hz] with y hy
      rw [h y hy, hPc]; simp
    have h1 : HasDerivAt (eich 0 g) 0 z := (hasDerivAt_const z (P.coeff 0)).congr_of_eventuallyEq hev
    have h2 := hasDerivAt_eich_an3 hd hdec 0 hz
    rw [eich_zero_deriv_an3 hd hdec hz] at h2
    have := h1.unique h2
    exact neg_eq_zero.mp this.symm
  | succ m ih =>
    intro P hP h
    refine ih (Polynomial.C (-(((m + 1 : ℕ) : ℂ))⁻¹) * Polynomial.derivative P) ?_ ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have := Polynomial.natDegree_derivative_le P
      omega
    · intro z hz
      have hev : eich (m + 1) g =ᶠ[𝓝 z] fun y => P.eval y := by
        filter_upwards [isOpen_UHP_an3.mem_nhds hz] with y hy
        exact h y hy
      have h1 : HasDerivAt (eich (m + 1) g) (Polynomial.eval z (Polynomial.derivative P)) z :=
        (Polynomial.hasDerivAt P z).congr_of_eventuallyEq hev
      have h2 := hasDerivAt_eich_an3 hd hdec (m + 1) hz
      rw [eich_succ_deriv_an3 hd hdec m hz] at h2
      have := h1.unique h2
      have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [this]
      field_simp

end RamanujanPeterssonGeneral
