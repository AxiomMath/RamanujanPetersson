module

public import Mathlib.NumberTheory.Modular

/-!
# Algebraic and counting lemmas for elliptic fixed points

The fixed point formula lies in `ℍ`, a quadratic with integer coefficients has at most one root in
`ℍ`, the Möbius action of `SL₂(ℤ)` in coordinates, and a fibre-counting formula for `finsum`.

## Main results

* `quad_root_unique`: a quadratic with `c ≠ 0` has at most one root in `ℍ`.
* `finsum_fiber_aux`: `∑ᶠ a, g (φ a) = m ∑ᶠ_{b ∈ range φ} g b` when every fibre of `φ` has `m`
  elements.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane
open scoped MatrixGroups

/-- For `c ≠ 0` and `D > 0`, `(A + i sgn(c) √D) / (2c)` has positive imaginary part. -/
theorem ell_pt_im_pos (A c D : ℤ) (hc : c ≠ 0) (hD : 0 < D) :
    0 < ((((A : ℤ) : ℂ) + Complex.I * (SignType.sign c : ℝ) *
        Real.sqrt ((D : ℤ) : ℝ)) / (2 * (c : ℂ))).im := by
  have hr : 0 < Real.sqrt ((D : ℤ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have h2 : (2 * (c : ℂ)) = ((2 * (c : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rcases lt_or_gt_of_ne hc with h | h
  · have : (c : ℝ) < 0 := by exact_mod_cast h
    simp only [sign_neg h, SignType.coe_neg, SignType.coe_one, Complex.ofReal_neg,
      Complex.ofReal_one, mul_neg, mul_one, Complex.neg_re, Complex.I_re, neg_zero, mul_zero,
      zero_add, neg_mul, one_mul, gt_iff_lt]
    apply div_pos_of_neg_of_neg <;> linarith
  · have : (0 : ℝ) < c := by exact_mod_cast h
    simp only [sign_pos h, SignType.coe_one, Complex.ofReal_one, mul_one, Complex.I_re, mul_zero,
      zero_add, one_mul, gt_iff_lt]
    positivity
/-- A ring identity: with `A = -r(ap + br) + p(cp + dr)`, `C = s(aq + bs) - q(cq + ds)`,
`E = (-r(aq + bs) + p(cq + ds)) - (s(ap + br) - q(cp + dr))`, `u = sz - q` and `v = -rz + p`, we
have `A u² + E u v - C v² = (ps - qr)² (cz² + (d - a)z - b)`. -/
theorem conj_quad_identity {R : Type*} [CommRing R] (p q r s a b c d z : R) :
    (-r*(a*p+b*r)+p*(c*p+d*r)) * (s*z - q)^2
      + ((-r*(a*q+b*s)+p*(c*q+d*s)) - (s*(a*p+b*r) - q*(c*p+d*r))) * (s*z - q) * (-r*z+p)
      - (s*(a*q+b*s) - q*(c*q+d*s)) * (-r*z+p)^2
    = (p*s-q*r)^2 * (c*z^2 + (d-a)*z - b) := by ring

/-- `γ z = (az + b)/(cz + d)` in `ℂ` for `γ = [[a, b], [c, d]] ∈ SL₂(ℤ)` and `z ∈ ℍ`. -/
theorem coe_sl_smul (g : SL(2, ℤ)) (z : ℍ) : ((g • z : ℍ) : ℂ) =
    (((g 0 0 : ℤ) : ℂ) * z + (g 0 1 : ℤ)) / (((g 1 0 : ℤ) : ℂ) * z + (g 1 1 : ℤ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

/-- `cz + d ≠ 0` for `[[a, b], [c, d]] ∈ SL₂(ℤ)` and `z ∈ ℍ`. -/
theorem sl_denom_ne (g : SL(2, ℤ)) (z : ℍ) : ((g 1 0 : ℤ) : ℂ) * z + (g 1 1 : ℤ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have hz := z.im_pos
  have hc : (g 1 0 : ℤ) = 0 := by
    have : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by simpa using him
    rcases mul_eq_zero.mp this with h' | h'
    · exact_mod_cast h'
    · exact absurd h' hz.ne'
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.intCast_re, hc,
    Int.cast_zero, zero_mul, Complex.zero_re] at hre
  have hd : (g 1 1 : ℤ) = 0 := by rw [zero_add] at hre; exact_mod_cast hre
  have hdet := g.2
  rw [Matrix.det_fin_two, hc, hd] at hdet
  simp at hdet

/-- A quadratic `c X² + e X + f` with integer coefficients and `c ≠ 0` has at most one root in
`ℍ`. -/
theorem quad_root_unique (c e f : ℤ) (hc : c ≠ 0) (w₁ w₂ : ℍ)
    (h₁ : (c : ℂ) * (w₁ : ℂ) ^ 2 + e * w₁ + f = 0) (h₂ : (c : ℂ) * (w₂ : ℂ) ^ 2 + e * w₂ + f = 0) :
    w₁ = w₂ := by
  have h : ((c : ℂ) * ((w₁ : ℂ) + w₂) + e) * ((w₁ : ℂ) - w₂) = 0 := by
    linear_combination h₁ - h₂
  rcases mul_eq_zero.mp h with h' | h'
  · exfalso
    have him := congrArg Complex.im h'
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.zero_im] at him
    have : ((c : ℤ) : ℝ) * ((w₁ : ℂ).im + (w₂ : ℂ).im) = 0 := by simpa using him
    rcases mul_eq_zero.mp this with h'' | h''
    · exact hc (by exact_mod_cast h'')
    · have := w₁.im_pos; have := w₂.im_pos
      simp only [UpperHalfPlane.coe_im] at h''
      linarith
  · exact UpperHalfPlane.ext (by simpa [sub_eq_zero] using h')

/-- If `C X² + E X Y + F Y² = 0` and `Y ≠ 0`, then `C (X/Y)² + E (X/Y) + F = 0`. -/
theorem frac_quad (C E F X Y : ℂ) (hY : Y ≠ 0) (h : C * X ^ 2 + E * X * Y + F * Y ^ 2 = 0) :
    C * (X / Y) ^ 2 + E * (X / Y) + F = 0 := by
  field_simp
  linear_combination h

/-- If every fibre of `φ` is finite with `m` elements and `g` has finite support on the range of
`φ`, then `∑ᶠ a, g (φ a) = m ∑ᶠ_{b ∈ range φ} g b`. -/
theorem finsum_fiber_aux {α β : Type*} (φ : α → β) (g : β → ℚ) (m : ℕ)
    (hfib : ∀ a, Nat.card {a' // φ a' = φ a} = m) (hfin : ∀ a, Finite {a' // φ a' = φ a})
    (hT : {b | b ∈ Set.range φ ∧ g b ≠ 0}.Finite) :
    ∑ᶠ a, g (φ a) = m * ∑ᶠ b ∈ Set.range φ, g b := by
  classical
  set T : Set β := {b | b ∈ Set.range φ ∧ g b ≠ 0} with hTdef
  have hP : (φ ⁻¹' T).Finite := by
    refine (hT.biUnion (t := fun b => {a | φ a = b}) (fun b hb => ?_)).subset ?_
    · obtain ⟨⟨a₀, rfl⟩, _⟩ := hb
      exact Set.finite_coe_iff.mp (hfin a₀)
    · intro a ha
      simp only [Set.mem_iUnion]
      exact ⟨φ a, ha, rfl⟩
  have step1 : ∑ᶠ a, g (φ a) = ∑ a ∈ hP.toFinset, g (φ a) := by
    apply finsum_eq_sum_of_support_subset
    intro a ha
    simp only [Function.mem_support] at ha
    simp only [Set.Finite.coe_toFinset, Set.mem_preimage]
    exact ⟨⟨a, rfl⟩, ha⟩
  have step2 : ∑ a ∈ hP.toFinset, g (φ a) =
      ∑ b ∈ hT.toFinset, ∑ a ∈ hP.toFinset with φ a = b, g (φ a) := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro a ha
    simpa using ha
  have step3 : ∀ b ∈ hT.toFinset, ∑ a ∈ hP.toFinset with φ a = b, g (φ a) = m * g b := by
    intro b hb
    have hbT : b ∈ T := by simpa using hb
    have hb' := hbT
    obtain ⟨⟨a₀, rfl⟩, _⟩ := hbT
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]), Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    have hcard : (hP.toFinset.filter fun a => φ a = φ a₀).card = m := by
      rw [← hfib a₀, ← Nat.card_eq_finsetCard]
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight (fun a => ?_)
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage,
        and_iff_right_iff_imp]
      intro h
      rw [h]; exact hb'
    exact_mod_cast hcard
  have step4 : ∑ᶠ b ∈ Set.range φ, g b = ∑ b ∈ hT.toFinset, g b := by
    rw [← finsum_mem_inter_support, ← finsum_mem_eq_finite_toFinset_sum (f := g) hT]
    have : Set.range φ ∩ Function.support g = T := by
      ext b; simp [hTdef, Function.mem_support]
    rw [this]
  rw [step1, step2, Finset.sum_congr rfl step3, ← Finset.mul_sum, step4]

end RamanujanPetersson
