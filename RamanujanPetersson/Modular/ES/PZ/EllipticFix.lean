module

public import RamanujanPetersson.Modular.ES.PZ.EllipticDefs

/-!
# The fixed point of an elliptic matrix

For an elliptic `N = [[a, b], [c, d]]`, the point
`z_N = ((a - d) + i sgn(c) √(4 det N - tr(N)²)) / (2c)` is the root in `ℍ` of
`c z² + (d - a) z - b`; it is the fixed point of `N` and transforms as `z_{γ⁻¹ N γ} = γ⁻¹ z_N`. For
`c > 0` the coefficient `pzE N` of Popa–Zagier's element `E` is the angle weight `χ_F(z_N)`, and
for `c < 0` it vanishes.

## Main results

* `ellFixedPt_quad`: `c z_N² + (d - a) z_N - b = 0`.
* `ellFixedPt_conj'`: `z_{γ⁻¹ N γ} = γ⁻¹ z_N`.
* `pzHat_pzE_eq_chiF'`: `pzE N + pzE (-N) = χ_F(z_N)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane

/-- If `N` is elliptic, so is `-N`. -/
theorem IsElliptic.neg {N : Mat2} (h : IsElliptic N) : IsElliptic (-N) := by
  unfold IsElliptic at *
  simpa [Matrix.trace_neg, Matrix.det_neg] using h

/-- For an elliptic `N = [[a, b], [c, d]]`,
`ellFixedPt N = ((a - d) + i sgn(c) √(4 det N - tr(N)²)) / (2c)`. -/
theorem ellFixedPt_coe {N : Mat2} (h : IsElliptic N) :
    (ellFixedPt N : ℂ) = (((N 0 0 - N 1 1 : ℤ) : ℂ) + Complex.I * (SignType.sign (N 1 0) : ℝ) *
        Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ)) / (2 * (N 1 0 : ℂ)) := by
  simp [ellFixedPt, h]

/-- If `c ≠ 0`, `σ² = 1`, `r² = 4(ad - bc) - (a + d)²` and `2cz = (a - d) + iσr`, then
`cz² + (d - a)z - b = 0`. -/
theorem quad_algebra (a b c d σ r z : ℂ) (hc : c ≠ 0) (hσ : σ ^ 2 = 1)
    (hr : r ^ 2 = 4 * (a * d - b * c) - (a + d) ^ 2)
    (hw : z * (2 * c) = (a - d) + Complex.I * σ * r) : c * z ^ 2 + (d - a) * z - b = 0 := by
  apply mul_left_cancel₀ (show (4 : ℂ) * c ≠ 0 from mul_ne_zero (by norm_num) hc)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (z * (2 * c) - (a - d) + Complex.I * σ * r) * hw
    + (Complex.I ^ 2 * r ^ 2) * hσ + (r ^ 2) * hI - hr

/-- `4 det N - tr(N)² = 4(ad - bc) - (a + d)²` for `N = [[a, b], [c, d]]`. -/
theorem disc_int (N : Mat2) :
    (4 * N.det - N.trace ^ 2 : ℤ) = 4 * (N 0 0 * N 1 1 - N 0 1 * N 1 0) - (N 0 0 + N 1 1) ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]

/-- `4 det N - tr(N)² ≥ 0` for an elliptic `N`. -/
theorem disc_nonneg {N : Mat2} (h : IsElliptic N) :
    (0 : ℝ) ≤ ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) := by
  have : 0 ≤ 4 * N.det - N.trace ^ 2 := by unfold IsElliptic at h; linarith
  exact_mod_cast this

/-- `sgn(c)² = 1` for `c ≠ 0`. -/
theorem sign_sq {c : ℤ} (hc : c ≠ 0) : ((SignType.sign c : ℝ)) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hc with h' | h'
  · simp [sign_neg h']
  · simp [sign_pos h']

/-- The fixed point `z` of an elliptic `N = [[a, b], [c, d]]` satisfies
`cz² + (d - a)z - b = 0`. -/
theorem ellFixedPt_quad {N : Mat2} (h : IsElliptic N) :
    ((N 1 0 : ℤ) : ℂ) * (ellFixedPt N : ℂ) ^ 2 + (((N 1 1 - N 0 0 : ℤ)) : ℂ) * (ellFixedPt N : ℂ)
      - ((N 0 1 : ℤ) : ℂ) = 0 := by
  have hc : ((N 1 0 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h.c_ne_zero
  have hs : ((SignType.sign (N 1 0) : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, sign_sq h.c_ne_zero]; simp
  have hr : ((Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) ^ 2 =
      4 * (((N 0 0 : ℤ) : ℂ) * (N 1 1 : ℤ) - (N 0 1 : ℤ) * (N 1 0 : ℤ)) -
        (((N 0 0 : ℤ) : ℂ) + (N 1 1 : ℤ)) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (disc_nonneg h), disc_int]
    push_cast; ring
  have hw : (ellFixedPt N : ℂ) * (2 * ((N 1 0 : ℤ) : ℂ)) = (((N 0 0 - N 1 1 : ℤ) : ℂ) +
      Complex.I * (SignType.sign (N 1 0) : ℝ) *
        Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ)) := by
    rw [ellFixedPt_coe h, div_mul_cancel₀]
    exact mul_ne_zero two_ne_zero hc
  have := quad_algebra ((N 0 0 : ℤ) : ℂ) ((N 0 1 : ℤ) : ℂ) ((N 1 0 : ℤ) : ℂ) ((N 1 1 : ℤ) : ℂ)
    _ _ _ hc hs hr (by rw [hw]; push_cast; ring)
  push_cast at this ⊢
  linear_combination this

/-- `Re (ellFixedPt N) = (a - d)/(2c)` for an elliptic `N`. -/
theorem ellFixedPt_re {N : Mat2} (h : IsElliptic N) :
    (ellFixedPt N).re = ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) := by
  have h2 : (2 * ((N 1 0 : ℤ) : ℂ)) = ((2 * ((N 1 0 : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [← UpperHalfPlane.coe_re, ellFixedPt_coe h, h2, Complex.div_ofReal_re]
  simp

/-- `(Im (ellFixedPt N))² = (4 det N - tr(N)²)/(4c²)` for an elliptic `N`. -/
theorem ellFixedPt_im_sq {N : Mat2} (h : IsElliptic N) :
    (ellFixedPt N).im ^ 2 = ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) / (4 * (N 1 0 : ℝ) ^ 2) := by
  have h2 : (2 * ((N 1 0 : ℤ) : ℂ)) = ((2 * ((N 1 0 : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [← UpperHalfPlane.coe_im, ellFixedPt_coe h, h2, Complex.div_ofReal_im]
  have e : (((N 0 0 - N 1 1 : ℤ) : ℂ) + Complex.I * (SignType.sign (N 1 0) : ℝ) *
        Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ)).im =
      (SignType.sign (N 1 0) : ℝ) * Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) := by
    simp
  rw [e, div_pow, mul_pow, sign_sq h.c_ne_zero, Real.sq_sqrt (disc_nonneg h)]
  ring

/-- If `N` is elliptic, so is `γ⁻¹ N γ` for `γ ∈ SL₂(ℤ)`. -/
theorem IsElliptic.conj {N : Mat2} (h : IsElliptic N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsElliptic ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1) := by
  unfold IsElliptic at *
  rw [trace_conj, det_conj]; exact h

/-- The entries of `γ⁻¹ N γ` for `γ = [[p, q], [r, s]] ∈ SL₂(ℤ)` and `N = [[a, b], [c, d]]`. -/
theorem conj_entries (N : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    let p := γ.1 0 0; let q := γ.1 0 1; let r := γ.1 1 0; let s := γ.1 1 1
    let a := N 0 0; let b := N 0 1; let c := N 1 0; let d := N 1 1
    let N' := (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1
    N' 0 0 = s * (a * p + b * r) - q * (c * p + d * r) ∧
    N' 0 1 = s * (a * q + b * s) - q * (c * q + d * s) ∧
    N' 1 0 = -r * (a * p + b * r) + p * (c * p + d * r) ∧
    N' 1 1 = -r * (a * q + b * s) + p * (c * q + d * s) := by
  intro p q r s a b c d N'
  simp only [N', p, q, r, s, a, b, c, d, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- For an elliptic `N`, `ellFixedPt (γ⁻¹ N γ) = γ⁻¹ • ellFixedPt N`. -/
theorem ellFixedPt_conj' {N : Mat2} (h : IsElliptic N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ellFixedPt ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1) = γ⁻¹ • ellFixedPt N := by
  have hN' := h.conj γ
  obtain ⟨e00, e01, e10, e11⟩ := conj_entries N γ
  set N' := (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1 with hN'def
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  refine quad_root_unique (N' 1 0) (N' 1 1 - N' 0 0) (-N' 0 1) hN'.c_ne_zero _ _ ?_ ?_
  · have := ellFixedPt_quad hN'
    push_cast at this ⊢
    linear_combination this
  · set z := ellFixedPt N with hz
    have hQ := ellFixedPt_quad h
    have hD := sl_denom_ne (γ⁻¹) z
    have hw : ((γ⁻¹ • z : UpperHalfPlane) : ℂ) =
        (((γ.1 1 1 : ℤ) : ℂ) * z - (γ.1 0 1 : ℤ)) / (-((γ.1 1 0 : ℤ) : ℂ) * z + (γ.1 0 0 : ℤ)) := by
      rw [coe_sl_smul]
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ring_nf
    have hY : (-((γ.1 1 0 : ℤ) : ℂ) * z + (γ.1 0 0 : ℤ)) ≠ 0 := by
      have := hD
      simp only [Fin.isValue, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Int.cast_neg, neg_mul, ne_eq] at this
      intro h0; apply this; linear_combination h0
    have hdetC : ((γ.1 0 0 : ℤ) : ℂ) * (γ.1 1 1 : ℤ) - (γ.1 0 1 : ℤ) * (γ.1 1 0 : ℤ) = 1 := by
      exact_mod_cast hdet
    have key := conj_quad_identity ((γ.1 0 0 : ℤ) : ℂ) ((γ.1 0 1 : ℤ) : ℂ) ((γ.1 1 0 : ℤ) : ℂ)
      ((γ.1 1 1 : ℤ) : ℂ) ((N 0 0 : ℤ) : ℂ) ((N 0 1 : ℤ) : ℂ) ((N 1 0 : ℤ) : ℂ) ((N 1 1 : ℤ) : ℂ) z
    rw [hdetC, one_pow, one_mul] at key
    have hQ' : ((N 1 0 : ℤ) : ℂ) * z ^ 2 + ((N 1 1 : ℤ) - (N 0 0 : ℤ)) * z - (N 0 1 : ℤ) = 0 := by
      push_cast at hQ; linear_combination hQ
    rw [hQ'] at key
    rw [hw]
    refine frac_quad _ _ _ _ _ hY ?_
    push_cast
    rw [e00, e01, e10, e11]
    push_cast
    linear_combination key

/-- `-N` has the same fixed point as an elliptic `N`. -/
theorem ellFixedPt_neg {N : Mat2} (h : IsElliptic N) : ellFixedPt (-N) = ellFixedPt N := by
  have h1 := ellFixedPt_quad h
  have h2 := ellFixedPt_quad h.neg
  refine quad_root_unique (N 1 0) (N 1 1 - N 0 0) (-N 0 1) h.c_ne_zero _ _ ?_ ?_
  · push_cast at h2 ⊢
    simp only [Matrix.neg_apply, Int.cast_neg] at h2
    linear_combination (-1 : ℂ) * h2
  · push_cast at h1 ⊢
    linear_combination h1

/-- An elliptic `[[a, b], [c, d]]` with `c > 0` has `b < 0`. -/
theorem ell_b_neg {N : Mat2} (h : IsElliptic N) (hc : 0 < N 1 0) : N 0 1 < 0 := by
  unfold IsElliptic at h
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at h
  by_contra hb
  push Not at hb
  nlinarith [sq_nonneg (N 0 0 - N 1 1), mul_nonneg hb hc.le]

/-- For an elliptic `N` with `c > 0`, `pzE N = χ_F(ellFixedPt N)`. -/
theorem pzE_eq_chiF_of_pos {N : Mat2} (h : IsElliptic N) (hc : 0 < N 1 0) :
    pzE N = chiF (ellFixedPt N) := by
  have hb := ell_b_neg h hc
  have hcR : (0 : ℝ) < (N 1 0 : ℝ) := by exact_mod_cast hc
  have hre := ellFixedPt_re h
  have him := ellFixedPt_im_sq h
  have hΔ : ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) =
      -((N 0 0 - N 1 1 : ℤ) : ℝ) ^ 2 - 4 * (N 0 1 : ℝ) * (N 1 0 : ℝ) := by
    rw [disc_int]; push_cast; ring
  have hu : ((ellFixedPt N).re - 1) ^ 2 + (ellFixedPt N).im ^ 2 =
      1 + (-((N 0 0 - N 1 1 : ℤ) : ℝ) - (N 0 1 : ℝ)) / (N 1 0 : ℝ) := by
    rw [hre, him, hΔ]
    field_simp
    ring
  have i1 : 0 ≤ ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) ↔ 0 ≤ N 0 0 - N 1 1 := by
    rw [div_nonneg_iff]; constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact_mod_cast h1
      · linarith
    · intro h1; left; exact ⟨by exact_mod_cast h1, by linarith⟩
  have i2 : ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) ≤ 1 / 2 ↔ N 0 0 - N 1 1 ≤ N 1 0 := by
    rw [div_le_iff₀ (by linarith)]; constructor
    · intro h1; exact_mod_cast (by linarith : ((N 0 0 - N 1 1 : ℤ) : ℝ) ≤ (N 1 0 : ℝ))
    · intro h1
      have : ((N 0 0 - N 1 1 : ℤ) : ℝ) ≤ (N 1 0 : ℝ) := by exact_mod_cast h1
      linarith
  have i3 : 1 ≤ 1 + (-((N 0 0 - N 1 1 : ℤ) : ℝ) - (N 0 1 : ℝ)) / (N 1 0 : ℝ) ↔
      N 0 0 - N 1 1 ≤ -N 0 1 := by
    rw [le_add_iff_nonneg_right, div_nonneg_iff]; constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · have : ((N 0 0 - N 1 1 : ℤ) : ℝ) ≤ ((-N 0 1 : ℤ) : ℝ) := by push_cast at h1 ⊢; linarith
        exact_mod_cast this
      · linarith
    · intro h1
      left
      have : ((N 0 0 - N 1 1 : ℤ) : ℝ) ≤ ((-N 0 1 : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢
      exact ⟨by linarith, by linarith⟩
  have i4 : 1 + (-((N 0 0 - N 1 1 : ℤ) : ℝ) - (N 0 1 : ℝ)) / (N 1 0 : ℝ) = 1 ↔
      N 0 0 - N 1 1 = -N 0 1 := by
    rw [add_eq_left, div_eq_zero_iff]; constructor
    · rintro (h1 | h1)
      · have : ((N 0 0 - N 1 1 : ℤ) : ℝ) = ((-N 0 1 : ℤ) : ℝ) := by push_cast at h1 ⊢; linarith
        exact_mod_cast this
      · exact absurd h1 hcR.ne'
    · intro h1; left
      have : ((N 0 0 - N 1 1 : ℤ) : ℝ) = ((-N 0 1 : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢; linarith
  have i5 : ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) = 0 ↔ 0 = N 0 0 - N 1 1 := by
    rw [div_eq_zero_iff]; constructor
    · rintro (h1 | h1)
      · exact_mod_cast h1.symm
      · linarith
    · intro h1; left; exact_mod_cast h1.symm
  have i6 : ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) = 1 / 2 ↔ N 0 0 - N 1 1 = N 1 0 := by
    rw [div_eq_iff (by linarith)]; constructor
    · intro h1; exact_mod_cast (by linarith : ((N 0 0 - N 1 1 : ℤ) : ℝ) = (N 1 0 : ℝ))
    · intro h1
      have : ((N 0 0 - N 1 1 : ℤ) : ℝ) = (N 1 0 : ℝ) := by exact_mod_cast h1
      linarith
  unfold pzE chiF
  rw [hu]
  simp only [hre, i1, i2, i3, i4, i5, i6]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `pzE N = 0` when the lower-left entry of `N` is negative. -/
theorem pzE_eq_zero_of_neg {N : Mat2} (hc : N 1 0 < 0) : pzE N = 0 := by
  unfold pzE
  rw [ite_eq_right]
  intro h'
  exact absurd h'.2.1 (by simpa using hc.le)

/-- For an elliptic `N`, `pzE N + pzE (-N) = χ_F(ellFixedPt N)`. -/
theorem pzHat_pzE_eq_chiF' {N : Mat2} (h : IsElliptic N) : pzHat pzE N = chiF (ellFixedPt N) := by
  unfold pzHat
  rcases lt_or_gt_of_ne h.c_ne_zero with hc | hc
  · rw [pzE_eq_zero_of_neg hc, zero_add]
    have hc' : 0 < (-N) 1 0 := by simpa using hc
    rw [pzE_eq_chiF_of_pos h.neg hc', ellFixedPt_neg h]
  · have hc' : (-N) 1 0 < 0 := by simpa using hc
    rw [pzE_eq_zero_of_neg hc', add_zero, pzE_eq_chiF_of_pos h hc]

end RamanujanPetersson
