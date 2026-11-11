module

public import Mathlib.NumberTheory.Modular

/-!
# The angle weight `χ_F` and the fundamental-domain count

`∑_{γ ∈ SL₂(ℤ)} χ_F(γ z) = 2`: reduced to the standard fundamental domain `𝒟`, via `F = F⁺ ∪ S F⁻`
(right half of `𝒟`, plus `S` applied to the left half), and
`ModularGroup.cases_of_mem_fd_smul_mem_fd`.

## Main definitions

* `wD`: the angle weight of `𝒟` in terms of `x = Re z` and `s = |z|²`.
* `wChi`: the angle weight of `𝒟` at a point of `ℍ`.
* `chiF`: the angle weight `χ_F` of `F = {0 ≤ Re z ≤ 1/2, |z - 1| ≥ 1}`.

## Main results

* `wChi_sum`: `∑ᶠ_{γ ∈ SL₂(ℤ)} wChi (γ z) = 2`.
* `chiF_sum`: `∑ᶠ_{γ ∈ SL₂(ℤ)} χ_F(γ z) = 2`.
* `stab_finite`: the stabiliser in `SL₂(ℤ)` of a point of `ℍ` is finite.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane

/-- The angle weight of the standard fundamental domain `𝒟 = {|Re z| ≤ 1/2, |z| ≥ 1}` in terms of
`x = Re z` and `s = |z|²`: `1` in the interior, `1/6` at the corners `|x| = 1/2`, `s = 1`, `1/2`
elsewhere on the boundary, and `0` outside. -/
def wD (x s : ℝ) : ℚ :=
  if |x| ≤ 1 / 2 ∧ 1 ≤ s then
    (if s = 1 ∧ |x| = 1 / 2 then 1 / 6 else if s = 1 ∨ |x| = 1 / 2 then 1 / 2 else 1)
  else 0

/-- The right half of `wD`: `wD x s` for `x > 0`, `wD x s / 2` for `x = 0`, `0` for `x < 0`. -/
def wR (x s : ℝ) : ℚ := if 0 < x then wD x s else if x = 0 then wD x s / 2 else 0
/-- The left half of `wD`: `wD x s` for `x < 0`, `wD x s / 2` for `x = 0`, `0` for `x > 0`. -/
def wL (x s : ℝ) : ℚ := if x < 0 then wD x s else if x = 0 then wD x s / 2 else 0

/-- `wD` at `(-x/s, 1/s)`, the image of `(x, s)` under `S`, written in terms of `x` and `s`. -/
theorem wD_S (x s : ℝ) (hs : 0 < s) : wD (-x / s) (1 / s) =
    (if 2 * |x| ≤ s ∧ s ≤ 1 then
      (if s = 1 ∧ 2 * |x| = s then 1 / 6 else if s = 1 ∨ 2 * |x| = s then 1 / 2 else 1)
    else 0) := by
  have habs : |-x / s| = |x| / s := by rw [abs_div, abs_neg, abs_of_pos hs]
  have h1 : |-x / s| ≤ 1 / 2 ↔ 2 * |x| ≤ s := by
    rw [habs, div_le_iff₀ hs]; constructor <;> intro h <;> linarith
  have h2 : |-x / s| = 1 / 2 ↔ 2 * |x| = s := by
    rw [habs, div_eq_iff hs.ne']; constructor <;> intro h <;> linarith
  have h3 : 1 ≤ 1 / s ↔ s ≤ 1 := by
    rw [le_div_iff₀ hs]; constructor <;> intro h <;> linarith
  have h4 : 1 / s = 1 ↔ s = 1 := by
    rw [div_eq_iff hs.ne']; constructor <;> intro h <;> linarith
  unfold wD
  simp only [h1, h2, h3, h4]

/-- The weight of `F` at the point with `Re z = x`, `|z|² = s`, written in terms of `x` and `s`, is
`wR x s + wL (-x/s) (1/s)`. -/
theorem chiF_key (x s : ℝ) (hs : 0 < s) :
    (if 0 ≤ x ∧ x ≤ 1 / 2 ∧ 1 ≤ s - 2 * x + 1 then
      (if s - 2 * x + 1 = 1 ∧ x = 1 / 2 then 1 / 3
        else if x = 0 ∨ s - 2 * x + 1 = 1 ∨ x = 1 / 2 then 1 / 2 else 1)
      else 0 : ℚ) = wR x s + wL (-x / s) (1 / s) := by
  have hu : -x / s < 0 ↔ 0 < x := by rw [div_neg_iff]; constructor <;> intro h <;> grind
  have hu0 : -x / s = 0 ↔ x = 0 := by rw [div_eq_zero_iff]; grind
  unfold wL wR
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : ¬ 0 ≤ x := by linarith
    have h2 : ¬ 0 < x := by linarith
    have h3 : ¬ -x / s < 0 := by rw [hu]; exact h2
    have h4 : ¬ -x / s = 0 := by rw [hu0]; exact h.ne
    simp [h1, h2, h3, h4, h.ne]
  · subst h
    have hw := wD_S 0 s hs
    simp only [neg_zero, zero_div, abs_zero, mul_zero] at hw
    simp only [neg_zero, zero_div, lt_self_iff_false, ite_false, ite_true, hw]
    unfold wD
    simp only [abs_zero, one_div, le_refl]
    split_ifs <;> grind
  · simp only [hu, hu0, wD_S x s hs, ite_eq_left h]
    unfold wD
    rw [abs_of_pos h]
    split_ifs <;> grind


/-! ### Moves of `(re, |z|²)` under `T`, `S`, `T⁻¹` -/

open scoped MatrixGroups ModularGroup

/-- The squared absolute value `|w|²`. -/
def nsq (w : ℍ) : ℝ := Complex.normSq (w : ℂ)

/-- The angle weight `wD (Re w) |w|²` of the standard fundamental domain at `w ∈ ℍ`. -/
def wChi (w : ℍ) : ℚ := wD w.re (nsq w)

/-- `|Tw|² = |w|² + 2 Re w + 1`. -/
theorem nsq_T (w : ℍ) : nsq (ModularGroup.T • w) = nsq w + 2 * w.re + 1 := by
  rw [nsq, nsq, modular_T_smul]
  simp [Complex.normSq_apply]
  ring

/-- `Re (Tw) = Re w + 1`. -/
theorem re_T (w : ℍ) : (ModularGroup.T • w).re = w.re + 1 := ModularGroup.re_T_smul w

/-- `Re (T⁻¹w) = Re w - 1`. -/
theorem re_Tinv (w : ℍ) : (ModularGroup.T⁻¹ • w).re = w.re - 1 := ModularGroup.re_T_inv_smul w

/-- `|T⁻¹w|² = |w|² - 2 Re w + 1`. -/
theorem nsq_Tinv (w : ℍ) : nsq (ModularGroup.T⁻¹ • w) = nsq w - 2 * w.re + 1 := by
  have h := nsq_T (ModularGroup.T⁻¹ • w)
  have h2 := re_Tinv w
  rw [smul_inv_smul] at h
  linarith

/-- `Re (Sw) = -Re w / |w|²`. -/
theorem re_S (w : ℍ) : (ModularGroup.S • w).re = - w.re / nsq w := by
  rw [nsq, modular_S_smul]
  simp [Complex.inv_re]
  ring

/-- `|Sw|² = |w|⁻²`. -/
theorem nsq_S (w : ℍ) : nsq (ModularGroup.S • w) = (nsq w)⁻¹ := by
  rw [nsq, nsq, modular_S_smul]
  simp []

/-- `|w|² > 0` for `w ∈ ℍ`. -/
theorem nsq_pos (w : ℍ) : 0 < nsq w := by
  rw [nsq]; exact Complex.normSq_pos.mpr w.ne_zero

/-- `wChi ((-γ) w) = wChi (γ w)`. -/
theorem wChi_neg_smul (g : SL(2, ℤ)) (w : ℍ) : wChi ((-g) • w) = wChi (g • w) := by
  simp

/-- `w` has `Re w = -1/2` and `|w|² = 1`, i.e. `w = ρ = e^{2πi/3}`. -/
def PP (w : ℍ) : Prop := w.re = -1 / 2 ∧ nsq w = 1
/-- `w` has `Re w = 1/2` and `|w|² = 1`, i.e. `w = 1 + ρ = e^{πi/3}`. -/
def QQ (w : ℍ) : Prop := w.re = 1 / 2 ∧ nsq w = 1

/-- If `PP w`, then `QQ (T w)`. -/
theorem PP.T {w : ℍ} (h : PP w) : QQ (ModularGroup.T • w) := by
  refine ⟨?_, ?_⟩
  · rw [re_T, h.1]; norm_num
  · rw [nsq_T, h.1, h.2]; norm_num

/-- If `QQ w`, then `PP (T⁻¹ w)`. -/
theorem QQ.Tinv {w : ℍ} (h : QQ w) : PP (ModularGroup.T⁻¹ • w) := by
  refine ⟨?_, ?_⟩
  · rw [re_Tinv, h.1]; norm_num
  · rw [nsq_Tinv, h.1, h.2]; norm_num

/-- If `PP w`, then `QQ (S w)`. -/
theorem PP.S {w : ℍ} (h : PP w) : QQ (ModularGroup.S • w) := by
  refine ⟨?_, ?_⟩
  · rw [re_S, h.1, h.2]; norm_num
  · rw [nsq_S, h.2]; norm_num

/-- If `QQ w`, then `PP (S w)`. -/
theorem QQ.S {w : ℍ} (h : QQ w) : PP (ModularGroup.S • w) := by
  refine ⟨?_, ?_⟩
  · rw [re_S, h.1, h.2]; norm_num
  · rw [nsq_S, h.2]; norm_num

/-- `wChi w = 1/6` when `PP w`. -/
theorem PP.wChi_eq {w : ℍ} (h : PP w) : wChi w = 1 / 6 := by
  rw [wChi, h.1, h.2]; norm_num [wD]

/-- `wChi w = 1/6` when `QQ w`. -/
theorem QQ.wChi_eq {w : ℍ} (h : QQ w) : wChi w = 1 / 6 := by
  rw [wChi, h.1, h.2]; norm_num [wD]

/-- If `wChi w ≠ 0`, then `w` lies in `ModularGroup.fd`. -/
theorem mem_fd_of_wChi_ne {w : ℍ} (h : wChi w ≠ 0) : w ∈ ModularGroup.fd := by
  by_contra hw
  apply h
  rw [wChi, wD, ite_eq_right]
  rintro ⟨h1, h2⟩
  exact hw ⟨h2, h1⟩

/-- `|w| = 1` if and only if `|w|² = 1`. -/
theorem norm_eq_one_iff_nsq (w : ℍ) : ‖(w : ℂ)‖ = 1 ↔ nsq w = 1 := by
  rw [nsq, Complex.normSq_eq_norm_sq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h


/-- `PP ρ`. -/
theorem ρ_PP : PP UpperHalfPlane.ρ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by simp [UpperHalfPlane.ρ], ?_⟩
  simp [nsq, Complex.normSq_apply, UpperHalfPlane.ρ]
  nlinarith

/-- `QQ (1 + ρ)`. -/
theorem vρ_QQ : QQ ((1 : ℝ) +ᵥ UpperHalfPlane.ρ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by simp [UpperHalfPlane.ρ]; norm_num, ?_⟩
  simp [nsq, Complex.normSq_apply, UpperHalfPlane.ρ]
  nlinarith

/-- `wD x s = 1/2` on the vertical edges `|x| = 1/2`, `s > 1`. -/
theorem wD_edge {x s : ℝ} (hx : |x| = 1 / 2) (hs : 1 < s) : wD x s = 1 / 2 := by
  unfold wD
  rw [ite_eq_left ⟨hx.le, hs.le⟩, ite_eq_right (fun h => by linarith [h.1]),
    ite_eq_left (Or.inr hx)]

/-- `wD x s = 1/2` on the arc `s = 1`, `|x| < 1/2`. -/
theorem wD_arc {x s : ℝ} (hx : |x| < 1 / 2) (hs : s = 1) : wD x s = 1 / 2 := by
  unfold wD
  rw [ite_eq_left ⟨hx.le, hs.ge⟩, ite_eq_right (fun h => by linarith [h.2]),
    ite_eq_left (Or.inl hs)]

/-- `wD x s = 1` in the interior `|x| < 1/2`, `s > 1`. -/
theorem wD_int {x s : ℝ} (hx : |x| < 1 / 2) (hs : 1 < s) : wD x s = 1 := by
  unfold wD
  rw [ite_eq_left ⟨hx.le, hs.le⟩, ite_eq_right (fun h => by linarith [h.1]),
    ite_eq_right (fun h => by rcases h with h | h <;> linarith)]

/-- If `wChi (γ z) ≠ 0` only for `γ ∈ s`, `wChi (γ z) = c` for all `γ ∈ s`, and `#s · c = 2`, then
`∑ᶠ γ, wChi (γ z) = 2`. -/
theorem sum_case (z : ℍ) (s : Finset SL(2, ℤ)) (c : ℚ)
    (hsub : ∀ γ : SL(2, ℤ), wChi (γ • z) ≠ 0 → γ ∈ s)
    (hval : ∀ γ ∈ s, wChi (γ • z) = c) (hc : (s.card : ℚ) * c = 2) :
    ∑ᶠ γ : SL(2, ℤ), wChi (γ • z) = 2 := by
  rw [finsum_eq_sum_of_support_subset (s := s)]
  · rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hc]
  · intro γ hγ
    exact hsub γ hγ

set_option maxHeartbeats 2000000 in
-- the case analysis below over the elements of `SL₂(ℤ)` needs more than the default
/-- For `z` in the standard fundamental domain, `∑ᶠ_{γ ∈ SL₂(ℤ)} wChi (γ z) = 2`. -/
theorem wChi_sum_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    ∑ᶠ γ : SL(2, ℤ), wChi (γ • z) = 2 := by
  classical
  have hs1 : 1 ≤ nsq z := hz.1
  have hx : |z.re| ≤ 1 / 2 := hz.2
  have hx' : -1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2 := by
    constructor <;> linarith [abs_le.mp hx]
  have hρ1 := ρ_PP.1
  have hρ2 := ρ_PP.2
  have hv1 := vρ_QQ.1
  have hv2 := vρ_QQ.2
  have hnorm := norm_eq_one_iff_nsq z
  have cls : ∀ γ : SL(2, ℤ), wChi (γ • z) ≠ 0 →
      (γ = 1 ∨ γ = -1) ∨
      ((γ = ModularGroup.T ∨ γ = -ModularGroup.T) ∧ z.re = -1 / 2) ∨
      ((γ = ModularGroup.T⁻¹ ∨ γ = -ModularGroup.T⁻¹) ∧ z.re = 1 / 2) ∨
      ((γ = ModularGroup.S ∨ γ = -ModularGroup.S) ∧ nsq z = 1) ∨
      ((γ = ModularGroup.T * ModularGroup.S ∨ γ = -(ModularGroup.T * ModularGroup.S)) ∧ QQ z) ∨
      ((γ = ModularGroup.T⁻¹ * ModularGroup.S * ModularGroup.T⁻¹ ∨
        γ = -(ModularGroup.T⁻¹ * ModularGroup.S * ModularGroup.T⁻¹)) ∧ QQ z) ∨
      ((γ = ModularGroup.S * ModularGroup.T⁻¹ ∨ γ = -(ModularGroup.S * ModularGroup.T⁻¹)) ∧ QQ z) ∨
      ((γ = ModularGroup.S * ModularGroup.T ∨ γ = -(ModularGroup.S * ModularGroup.T)) ∧ PP z) ∨
      ((γ = ModularGroup.T * ModularGroup.S * ModularGroup.T ∨
        γ = -(ModularGroup.T * ModularGroup.S * ModularGroup.T)) ∧ PP z) ∨
      ((γ = ModularGroup.T⁻¹ * ModularGroup.S ∨
        γ = -(ModularGroup.T⁻¹ * ModularGroup.S)) ∧ PP z) := by
    intro γ hγ
    have hmem := mem_fd_of_wChi_ne hγ
    rcases ModularGroup.cases_of_mem_fd_smul_mem_fd hz hmem with
      h | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, (norm_eq_one_iff_nsq z).mp h1⟩)))
    · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, vρ_QQ⟩))))
    · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, vρ_QQ⟩)))))
    · subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, vρ_QQ⟩))))))
    · subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ρ_PP⟩)))))))
    · subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, ρ_PP⟩))))))))
    · subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨h, ρ_PP⟩))))))))
  by_cases hA : z.re = -1 / 2
  · by_cases hC : nsq z = 1
    · have hP : PP z := ⟨hA, hC⟩
      have hT : QQ (ModularGroup.T • z) := hP.T
      have hS : QQ (ModularGroup.S • z) := hP.S
      have hST : PP (ModularGroup.S • ModularGroup.T • z) := hT.S
      have hTST : QQ (ModularGroup.T • ModularGroup.S • ModularGroup.T • z) := hST.T
      have hTiS : PP (ModularGroup.T⁻¹ • ModularGroup.S • z) := hS.Tinv
      refine sum_case z {1, -1, ModularGroup.T, -ModularGroup.T, ModularGroup.S, -ModularGroup.S,
        ModularGroup.S * ModularGroup.T, -(ModularGroup.S * ModularGroup.T),
        ModularGroup.T * ModularGroup.S * ModularGroup.T,
        -(ModularGroup.T * ModularGroup.S * ModularGroup.T),
        ModularGroup.T⁻¹ * ModularGroup.S, -(ModularGroup.T⁻¹ * ModularGroup.S)} (1 / 6) ?_ ?_ ?_
      · intro γ hγ
        rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
          ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
          ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
        all_goals first
          | (simp; done)
          | (exfalso; simp only [QQ, PP] at h1 hP; grind)
      · intro γ hγ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
        rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using hP.wChi_eq
        · simpa using hP.wChi_eq
        · exact hT.wChi_eq
        · rw [wChi_neg_smul]; exact hT.wChi_eq
        · exact hS.wChi_eq
        · rw [wChi_neg_smul]; exact hS.wChi_eq
        · rw [mul_smul]; exact hST.wChi_eq
        · rw [wChi_neg_smul, mul_smul]; exact hST.wChi_eq
        · rw [mul_smul, mul_smul]; exact hTST.wChi_eq
        · rw [wChi_neg_smul, mul_smul, mul_smul]; exact hTST.wChi_eq
        · rw [mul_smul]; exact hTiS.wChi_eq
        · rw [wChi_neg_smul, mul_smul]; exact hTiS.wChi_eq
      · decide +kernel
    · have hC' : 1 < nsq z := lt_of_le_of_ne hs1 (Ne.symm hC)
      have h0 : wChi z = 1 / 2 := by
        rw [wChi]; exact wD_edge (by rw [hA]; norm_num) hC'
      have h1 : wChi (ModularGroup.T • z) = 1 / 2 := by
        rw [wChi, re_T, nsq_T, hA]
        exact wD_edge (by norm_num) (by linarith)
      refine sum_case z {1, -1, ModularGroup.T, -ModularGroup.T} (1 / 2) ?_ ?_ ?_
      · intro γ hγ
        rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
          ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
          ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
        all_goals first
          | (simp; done)
          | (exfalso; (try simp only [QQ, PP] at h1); grind)
      · intro γ hγ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
        rcases hγ with rfl | rfl | rfl | rfl
        · simpa using h0
        · simpa using h0
        · exact h1
        · rw [wChi_neg_smul]; exact h1
      · decide +kernel
  · by_cases hB : z.re = 1 / 2
    · by_cases hC : nsq z = 1
      · have hQ : QQ z := ⟨hB, hC⟩
        have hTi : PP (ModularGroup.T⁻¹ • z) := hQ.Tinv
        have hS : PP (ModularGroup.S • z) := hQ.S
        have hTS : QQ (ModularGroup.T • ModularGroup.S • z) := hS.T
        have hTiS : QQ (ModularGroup.S • ModularGroup.T⁻¹ • z) := hTi.S
        have hTiSTi : PP (ModularGroup.T⁻¹ • ModularGroup.S • ModularGroup.T⁻¹ • z) := hTiS.Tinv
        refine sum_case z {1, -1, ModularGroup.T⁻¹, -ModularGroup.T⁻¹, ModularGroup.S,
          -ModularGroup.S, ModularGroup.T * ModularGroup.S, -(ModularGroup.T * ModularGroup.S),
          ModularGroup.T⁻¹ * ModularGroup.S * ModularGroup.T⁻¹,
          -(ModularGroup.T⁻¹ * ModularGroup.S * ModularGroup.T⁻¹),
          ModularGroup.S * ModularGroup.T⁻¹, -(ModularGroup.S * ModularGroup.T⁻¹)} (1 / 6) ?_ ?_ ?_
        · intro γ hγ
          rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
          all_goals first
            | (simp; done)
            | (exfalso; (try simp only [QQ, PP] at h1 hQ); grind)
        · intro γ hγ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
          rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using hQ.wChi_eq
          · simpa using hQ.wChi_eq
          · exact hTi.wChi_eq
          · rw [wChi_neg_smul]; exact hTi.wChi_eq
          · exact hS.wChi_eq
          · rw [wChi_neg_smul]; exact hS.wChi_eq
          · rw [mul_smul]; exact hTS.wChi_eq
          · rw [wChi_neg_smul, mul_smul]; exact hTS.wChi_eq
          · rw [mul_smul, mul_smul]; exact hTiSTi.wChi_eq
          · rw [wChi_neg_smul, mul_smul, mul_smul]; exact hTiSTi.wChi_eq
          · rw [mul_smul]; exact hTiS.wChi_eq
          · rw [wChi_neg_smul, mul_smul]; exact hTiS.wChi_eq
        · decide +kernel
      · have hC' : 1 < nsq z := lt_of_le_of_ne hs1 (Ne.symm hC)
        have h0 : wChi z = 1 / 2 := by
          rw [wChi]; exact wD_edge (by rw [hB]; norm_num [abs_of_pos]) hC'
        have h1 : wChi (ModularGroup.T⁻¹ • z) = 1 / 2 := by
          rw [wChi, re_Tinv, nsq_Tinv, hB]
          exact wD_edge (by norm_num [abs_of_neg]) (by linarith)
        refine sum_case z {1, -1, ModularGroup.T⁻¹, -ModularGroup.T⁻¹} (1 / 2) ?_ ?_ ?_
        · intro γ hγ
          rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
          all_goals first
            | (simp; done)
            | (exfalso; (try simp only [QQ, PP] at h1); grind)
        · intro γ hγ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
          rcases hγ with rfl | rfl | rfl | rfl
          · simpa using h0
          · simpa using h0
          · exact h1
          · rw [wChi_neg_smul]; exact h1
        · decide +kernel
    · have hxlt : |z.re| < 1 / 2 := by
        rw [abs_lt]; constructor
        · exact lt_of_le_of_ne (by linarith [hx'.1]) (fun h => hA (by linarith))
        · exact lt_of_le_of_ne hx'.2 hB
      by_cases hC : nsq z = 1
      · have h0 : wChi z = 1 / 2 := by rw [wChi]; exact wD_arc hxlt hC
        have h1 : wChi (ModularGroup.S • z) = 1 / 2 := by
          rw [wChi, re_S, nsq_S, hC]
          refine wD_arc ?_ (by norm_num)
          simpa using hxlt
        refine sum_case z {1, -1, ModularGroup.S, -ModularGroup.S} (1 / 2) ?_ ?_ ?_
        · intro γ hγ
          rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
          all_goals first
            | (simp; done)
            | (exfalso; (try simp only [QQ, PP] at h1); grind)
        · intro γ hγ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
          rcases hγ with rfl | rfl | rfl | rfl
          · simpa using h0
          · simpa using h0
          · exact h1
          · rw [wChi_neg_smul]; exact h1
        · decide +kernel
      · have hC' : 1 < nsq z := lt_of_le_of_ne hs1 (Ne.symm hC)
        have h0 : wChi z = 1 := by rw [wChi]; exact wD_int hxlt hC'
        refine sum_case z {1, -1} 1 ?_ ?_ ?_
        · intro γ hγ
          rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
          all_goals first
            | (simp; done)
            | (exfalso; (try simp only [QQ, PP] at h1); grind)
        · intro γ hγ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
          rcases hγ with rfl | rfl
          · simpa using h0
          · simpa using h0
        · decide +kernel


/-- Only finitely many `γ ∈ SL₂(ℤ)` have `wChi (γ z) ≠ 0`. -/
theorem wChi_support_finite (z : ℍ) :
    (Function.support fun γ : SL(2, ℤ) => wChi (γ • z)).Finite := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have h := wChi_sum_fd hg
  by_contra hinf
  have h2 : (Function.support fun γ : SL(2, ℤ) => wChi (γ • g • z)).Infinite := by
    intro hfin
    apply hinf
    have : (fun γ : SL(2, ℤ) => wChi (γ • z)) = (fun γ : SL(2, ℤ) => wChi ((γ * g⁻¹) • g • z)) := by
      funext γ; rw [mul_smul, inv_smul_smul]
    rw [this]
    have e := (Equiv.mulRight g⁻¹)
    exact (Set.Finite.preimage (f := fun γ : SL(2, ℤ) => γ * g⁻¹)
      (fun a _ b _ hab => mul_right_cancel hab) hfin)
  rw [finsum_of_infinite_support h2] at h
  norm_num at h

/-- `∑ᶠ_{γ ∈ SL₂(ℤ)} wChi (γ z) = 2` for every `z ∈ ℍ`. -/
theorem wChi_sum (z : ℍ) : ∑ᶠ γ : SL(2, ℤ), wChi (γ • z) = 2 := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← wChi_sum_fd hg]
  rw [← finsum_comp_equiv (Equiv.mulRight g)]
  refine finsum_congr fun γ => ?_
  simp [mul_smul]

/-! ### `χ_F` -/

/-- The angle weight of `F = {0 ≤ Re z ≤ 1/2, |z - 1| ≥ 1}`: `1` in the interior, `1/3` at the
corner `e^{πi/3}`, `1/2` at the other boundary points (`Re z = 0`, `Re z = 1/2` or `|z - 1| = 1`),
and `0` outside. -/
def chiF (z : ℍ) : ℚ :=
  if 0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 1 ≤ (z.re - 1) ^ 2 + z.im ^ 2 then
    (if (z.re - 1) ^ 2 + z.im ^ 2 = 1 ∧ z.re = 1 / 2 then 1 / 3
      else if z.re = 0 ∨ (z.re - 1) ^ 2 + z.im ^ 2 = 1 ∨ z.re = 1 / 2 then 1 / 2 else 1)
  else 0

/-- `wR` at `w ∈ ℍ`: the part of `wChi w` on the right half `Re w ≥ 0`. -/
def wRz (w : ℍ) : ℚ := wR w.re (nsq w)
/-- `wL` at `w ∈ ℍ`: the part of `wChi w` on the left half `Re w ≤ 0`. -/
def wLz (w : ℍ) : ℚ := wL w.re (nsq w)

/-- `wRz w + wLz w = wChi w`. -/
theorem wRz_add_wLz (w : ℍ) : wRz w + wLz w = wChi w := by
  unfold wRz wLz wR wL wChi
  rcases lt_trichotomy w.re 0 with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

/-- If `wRz w ≠ 0`, then `wChi w ≠ 0`. -/
theorem wRz_ne {w : ℍ} (h : wRz w ≠ 0) : wChi w ≠ 0 := by
  intro h0
  apply h
  unfold wRz wR; unfold wChi at h0
  split_ifs <;> simp [h0]

/-- If `wLz w ≠ 0`, then `wChi w ≠ 0`. -/
theorem wLz_ne {w : ℍ} (h : wLz w ≠ 0) : wChi w ≠ 0 := by
  intro h0
  apply h
  unfold wLz wL; unfold wChi at h0
  split_ifs <;> simp [h0]

/-- `χ_F(z) = wRz z + wLz (S z)`. -/
theorem chiF_eq (z : ℍ) : chiF z = wRz z + wLz (ModularGroup.S • z) := by
  have hs := nsq_pos z
  have h := chiF_key z.re (nsq z) hs
  have e : (z.re - 1) ^ 2 + z.im ^ 2 = nsq z - 2 * z.re + 1 := by
    rw [nsq, Complex.normSq_apply]; simp; ring
  unfold chiF
  rw [e, h]
  unfold wRz wLz
  rw [re_S, nsq_S, one_div]

/-- `∑ᶠ_{γ ∈ SL₂(ℤ)} χ_F(γ z) = 2` for every `z ∈ ℍ`. -/
theorem chiF_sum (z : ℍ) :
    ∑ᶠ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, chiF (γ • z) = 2 := by
  have hfin := wChi_support_finite z
  have hR : (Function.support fun γ : SL(2, ℤ) => wRz (γ • z)).Finite :=
    hfin.subset fun γ hγ => wRz_ne hγ
  have hL : (Function.support fun γ : SL(2, ℤ) => wLz (γ • z)).Finite :=
    hfin.subset fun γ hγ => wLz_ne hγ
  have hL' : (Function.support fun γ : SL(2, ℤ) => wLz (ModularGroup.S • γ • z)).Finite := by
    refine (Set.Finite.preimage (f := fun γ : SL(2, ℤ) => ModularGroup.S * γ)
      (fun a _ b _ hab => mul_left_cancel hab) hL).subset ?_
    intro γ hγ
    simpa [mul_smul] using hγ
  have e1 : ∀ γ : SL(2, ℤ), chiF (γ • z) = wRz (γ • z) + wLz (ModularGroup.S • γ • z) :=
    fun γ => chiF_eq (γ • z)
  simp_rw [e1]
  rw [finsum_add_distrib hR hL']
  have e2 : ∑ᶠ γ : SL(2, ℤ), wLz (ModularGroup.S • γ • z) = ∑ᶠ γ : SL(2, ℤ), wLz (γ • z) := by
    have := finsum_comp_equiv (Equiv.mulLeft ModularGroup.S) (f := fun γ : SL(2, ℤ) => wLz (γ • z))
    simpa only [Equiv.coe_mulLeft, mul_smul] using this
  rw [e2, ← finsum_add_distrib hR hL]
  simp_rw [wRz_add_wLz]
  exact wChi_sum z

/-- `wChi w ≠ 0` for `w` in the standard fundamental domain. -/
theorem wChi_pos_of_mem_fd {w : ℍ} (hw : w ∈ ModularGroup.fd) : wChi w ≠ 0 := by
  unfold wChi wD
  rw [ite_eq_left ⟨hw.2, hw.1⟩]
  split_ifs <;> norm_num

/-- The stabiliser in `SL₂(ℤ)` of a point of `ℍ` is finite. -/
theorem stab_finite (z : ℍ) : {γ : SL(2, ℤ) | γ • z = z}.Finite := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have hfin := wChi_support_finite (g • z)
  refine (Set.Finite.preimage (f := fun γ : SL(2, ℤ) => g * γ * g⁻¹)
    (fun a _ b _ hab => by simpa using hab) hfin).subset ?_
  intro γ hγ
  simp only [Set.mem_ofPred_eq] at hγ
  simp only [Set.mem_preimage, Function.mem_support]
  have : (g * γ * g⁻¹) • g • z = g • z := by
    rw [mul_smul, mul_smul, inv_smul_smul, hγ]
  rw [this]
  exact wChi_pos_of_mem_fd hg

end RamanujanPetersson
