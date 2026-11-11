module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bol's identity and functions with vanishing iterated derivative

Let `D = deriv` be the complex derivative and `UHP_an1 = {z : ℂ | 0 < z.im}` the upper half plane.
For `H` analytic on `UHP_an1`, Bol's identity
`D^(w+1) (z^w H(-1/z)) = z^(-(w+2)) (D^(w+1) H)(-1/z)` holds on `UHP_an1`; and a function analytic
on `UHP_an1` whose `(w+1)`-st derivative vanishes there is a polynomial of degree `≤ w` on
`UHP_an1`.

## Main definitions

* `UHP_an1`: the upper half plane `{z : ℂ | 0 < z.im}`.
* `Phi_an1 a H`: the function `z ↦ z ^ a * H (-z⁻¹)`, for `a : ℤ`.

## Main results

* `bol_an1`: Bol's identity: for `H` analytic on `UHP_an1` and `a + 1 = m`,
  `D^m (z^a H(-1/z)) = z^(-a-2) (D^m H)(-1/z)` on `UHP_an1`.
* `exists_poly_of_iterate_deriv_eq_zero_an1`: a function analytic on `UHP_an1` whose `(w+1)`-st
  derivative vanishes there agrees on `UHP_an1` with a polynomial of degree `≤ w`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open Polynomial Set

/-- The upper half plane `{z : ℂ | 0 < z.im}`, as a subset of `ℂ`. -/
def UHP_an1 : Set ℂ := {z | 0 < z.im}

/-- The upper half plane `UHP_an1` is open. -/
lemma isOpen_UHP_an1 : IsOpen UHP_an1 := isOpen_lt continuous_const Complex.continuous_im

/-- A point of the upper half plane is nonzero. -/
lemma ne_zero_of_mem_UHP_an1 {z : ℂ} (hz : z ∈ UHP_an1) : z ≠ 0 := by
  intro h; have : (0 : ℝ) < z.im := hz; rw [h] at this; simp at this

/-- `z ↦ -z⁻¹` maps the upper half plane to itself. -/
lemma neg_inv_mem_UHP_an1 {z : ℂ} (hz : z ∈ UHP_an1) : -z⁻¹ ∈ UHP_an1 := by
  have hz' : (0 : ℝ) < z.im := hz
  show (0 : ℝ) < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im]
  simp only [neg_div, neg_neg]
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr (ne_zero_of_mem_UHP_an1 hz)
  positivity

/-- The function `z ↦ z ^ a * H (-z⁻¹)`, for `a : ℤ`. -/
def Phi_an1 (a : ℤ) (H : ℂ → ℂ) : ℂ → ℂ := fun z => z ^ a * H (-z⁻¹)

/-- If `H` is analytic on the upper half plane, so is `Phi_an1 a H`. -/
lemma analyticOnNhd_Phi_an1 (a : ℤ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H UHP_an1) :
    AnalyticOnNhd ℂ (Phi_an1 a H) UHP_an1 := by
  intro z hz
  have hz0 := ne_zero_of_mem_UHP_an1 hz
  refine AnalyticAt.mul ?_ ?_
  · exact (analyticAt_id.zpow hz0 : AnalyticAt ℂ (fun z : ℂ => z ^ a) z)
  · refine (hH _ (neg_inv_mem_UHP_an1 hz)).comp (f := fun z : ℂ => -z⁻¹) ?_
    exact (analyticAt_id.inv hz0).neg

/-- For `H` analytic on the upper half plane and `z` in it, the derivative of `Phi_an1 a H` at `z`
is `a * Phi_an1 (a - 1) H z + Phi_an1 (a - 2) (deriv H) z`. -/
lemma hasDerivAt_Phi_an1 (a : ℤ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H UHP_an1) {z : ℂ}
    (hz : z ∈ UHP_an1) :
    HasDerivAt (Phi_an1 a H) ((a : ℂ) * Phi_an1 (a - 1) H z + Phi_an1 (a - 2) (deriv H) z) z := by
  have hz0 := ne_zero_of_mem_UHP_an1 hz
  have h1 : HasDerivAt (fun z : ℂ => z ^ a) ((a : ℂ) * z ^ (a - 1)) z := hasDerivAt_zpow a z (Or.inl hz0)
  have h2 : HasDerivAt (fun z : ℂ => -z⁻¹) ((z ^ 2)⁻¹) z := by
    exact ((hasDerivAt_inv hz0).neg).congr_deriv (by simp)
  have h3 : HasDerivAt H (deriv H (-z⁻¹)) (-z⁻¹) :=
    ((hH _ (neg_inv_mem_UHP_an1 hz)).differentiableAt).hasDerivAt
  have h4 := h3.comp z h2
  refine (h1.mul h4).congr_deriv ?_
  simp only [Phi_an1, Function.comp]
  rw [zpow_sub₀ hz0, zpow_sub₀ hz0]
  field_simp

/-- For `H` analytic on the upper half plane,
`deriv (Phi_an1 a H) = a * Phi_an1 (a - 1) H + Phi_an1 (a - 2) (deriv H)` there. -/
lemma deriv_Phi_an1 (a : ℤ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H UHP_an1) :
    EqOn (deriv (Phi_an1 a H)) (fun z => (a : ℂ) * Phi_an1 (a - 1) H z + Phi_an1 (a - 2) (deriv H) z)
      UHP_an1 :=
  fun _ hz => (hasDerivAt_Phi_an1 a hH hz).deriv

/-- Functions that agree on the upper half plane have the same iterated derivatives there. -/
lemma iterate_deriv_congr_an1 {F G : ℂ → ℂ} (h : EqOn F G UHP_an1) (m : ℕ) :
    EqOn (deriv^[m] F) (deriv^[m] G) UHP_an1 := by
  induction m generalizing F G with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (h.deriv isOpen_UHP_an1)

/-- The iterated derivatives of a function analytic on the upper half plane are analytic there. -/
lemma analyticOnNhd_iterate_deriv_an1 {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F UHP_an1) (m : ℕ) :
    AnalyticOnNhd ℂ (deriv^[m] F) UHP_an1 := by
  induction m generalizing F with
  | zero => exact hF
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hF.deriv)

/-- For `F` and `G` analytic on the upper half plane, `D^m (F + G) = D^m F + D^m G` there, where
`D = deriv`. -/
lemma iterate_deriv_add_an1 {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F UHP_an1)
    (hG : AnalyticOnNhd ℂ G UHP_an1) (m : ℕ) :
    EqOn (deriv^[m] (fun z => F z + G z)) (fun z => deriv^[m] F z + deriv^[m] G z) UHP_an1 := by
  induction m generalizing F G with
  | zero => intro z _; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (deriv fun z => F z + G z) (fun z => deriv F z + deriv G z) UHP_an1 := by
      intro z hz
      exact deriv_add (hF z hz).differentiableAt (hG z hz).differentiableAt
    exact (iterate_deriv_congr_an1 h1 m).trans (ih hF.deriv hG.deriv)

/-- For `F` analytic on the upper half plane and `c ∈ ℂ`, `D^m (c F) = c D^m F` there, where
`D = deriv`. -/
lemma iterate_deriv_const_mul_an1 {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F UHP_an1) (c : ℂ) (m : ℕ) :
    EqOn (deriv^[m] (fun z => c * F z)) (fun z => c * deriv^[m] F z) UHP_an1 := by
  induction m generalizing F with
  | zero => intro z _; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (deriv fun z => c * F z) (fun z => c * deriv F z) UHP_an1 := by
      intro z hz
      exact deriv_const_mul c (hF z hz).differentiableAt
    exact (iterate_deriv_congr_an1 h1 m).trans (ih hF.deriv)

/-- **Bol's identity**: for `H` analytic on the upper half plane and `a + 1 = m`,
`D^m (z^a H(-1/z)) = z^(-a-2) (D^m H)(-1/z)` on the upper half plane, where `D = deriv`. -/
theorem bol_an1 (m : ℕ) : ∀ {a : ℤ} {H : ℂ → ℂ}, a + 1 = (m : ℤ) → AnalyticOnNhd ℂ H UHP_an1 →
    EqOn (deriv^[m] (Phi_an1 a H)) (Phi_an1 (-a - 2) (deriv^[m] H)) UHP_an1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a H ha hH
    rcases m with _ | m
    · have : a = -1 := by push_cast at ha; omega
      subst this
      intro z _
      simp
    · have ha' : a = (m : ℤ) := by push_cast at ha; omega
      subst ha'
      rw [Function.iterate_succ_apply]
      have hA := analyticOnNhd_Phi_an1 ((m : ℤ) - 1) hH
      have hB := analyticOnNhd_Phi_an1 ((m : ℤ) - 2) hH.deriv
      have h1 : EqOn (deriv (Phi_an1 (m : ℤ) H))
          (fun z => ((m : ℤ) : ℂ) * Phi_an1 ((m : ℤ) - 1) H z + Phi_an1 ((m : ℤ) - 2) (deriv H) z)
          UHP_an1 := deriv_Phi_an1 _ hH
      have hAc : AnalyticOnNhd ℂ (fun z => ((m : ℤ) : ℂ) * Phi_an1 ((m : ℤ) - 1) H z) UHP_an1 :=
        fun z hz => analyticAt_const.mul (hA z hz)
      refine (iterate_deriv_congr_an1 h1 m).trans ?_
      refine (iterate_deriv_add_an1 hAc hB m).trans ?_
      intro z hz
      have e1 := iterate_deriv_const_mul_an1 hA ((m : ℤ) : ℂ) m hz
      have e2 := ih m (Nat.lt_succ_self m) (a := (m : ℤ) - 1) (H := H) (by ring) hH hz
      simp only at e1 ⊢
      rw [e1, e2]
      rcases m with _ | m'
      · simp [Phi_an1]
      · have hB' := ih m' (by omega) (a := ((m' + 1 : ℕ) : ℤ) - 2) (H := deriv H)
          (by push_cast; ring) hH.deriv
        have hder := (hB'.deriv isOpen_UHP_an1) hz
        have hAn : AnalyticOnNhd ℂ (deriv^[m'] (deriv H)) UHP_an1 :=
          analyticOnNhd_iterate_deriv_an1 hH.deriv m'
        have hd2 := deriv_Phi_an1 (-(((m' + 1 : ℕ) : ℤ) - 2) - 2) hAn hz
        have hit : deriv^[m'] (deriv H) = deriv (deriv^[m'] H) :=
          (Function.iterate_succ_apply deriv m' H).symm.trans (Function.iterate_succ_apply' deriv m' H)
        have key : deriv^[m' + 1] (Phi_an1 (((m' + 1 : ℕ) : ℤ) - 2) (deriv H)) z =
            deriv (Phi_an1 (-(((m' + 1 : ℕ) : ℤ) - 2) - 2) (deriv^[m'] (deriv H))) z := by
          rw [Function.iterate_succ_apply']
          exact (hB'.deriv isOpen_UHP_an1) hz
        have hd3 := deriv_Phi_an1 (-(((m' + 1 : ℕ) : ℤ) - 2) - 2) hAn hz
        rw [key, hd3, hit]
        have e5 : deriv^[m' + 1 + 1] H = deriv (deriv (deriv^[m'] H)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [e5]
        have x1 : -(((m' + 1 : ℕ) : ℤ) - 1) - 2 = -(((m' + 1 : ℕ) : ℤ) - 2) - 2 - 1 := by ring
        have x2 : -(((m' + 1 : ℕ) : ℤ)) - 2 = -(((m' + 1 : ℕ) : ℤ) - 2) - 2 - 2 := by ring
        rw [x1, x2]
        rw [Function.iterate_succ_apply' deriv m' H]
        push_cast
        ring

/-- A polynomial of degree `≤ w` is the derivative of a polynomial of degree `≤ w + 1`. -/
lemma exists_antideriv_an1 (w : ℕ) {q : ℂ[X]} (hq : q ∈ degreeLT ℂ (w + 1)) :
    ∃ Q ∈ degreeLT ℂ (w + 2), derivative Q = q := by
  have hnd : q.natDegree < w + 1 := by
    by_cases h0 : q = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hq)
  refine ⟨∑ i ∈ Finset.range (w + 1), C (q.coeff i / ((i : ℂ) + 1)) * X ^ (i + 1), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i hi => ?_
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    have := Finset.mem_range.mp hi
    exact_mod_cast (by omega : i + 1 < w + 2)
  · rw [Polynomial.derivative_sum]
    conv_rhs => rw [q.as_sum_range' (w + 1) hnd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Nat.add_sub_cancel]
    congr 1
    have : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    push_cast
    field_simp
    exact Polynomial.C_mul_X_pow_eq_monomial

/-- A function analytic on the upper half plane whose `(w + 1)`-st derivative vanishes there agrees
there with a polynomial of degree `≤ w`. -/
theorem exists_poly_of_iterate_deriv_eq_zero_an1 (w : ℕ) : ∀ {P : ℂ → ℂ},
    AnalyticOnNhd ℂ P UHP_an1 → EqOn (deriv^[w + 1] P) 0 UHP_an1 →
    ∃ p ∈ degreeLT ℂ (w + 1), EqOn P (fun z => p.eval z) UHP_an1 := by
  induction w with
  | zero =>
    intro P hP h
    have hP' : DifferentiableOn ℂ P UHP_an1 := hP.differentiableOn
    obtain ⟨z0, hz0⟩ : ∃ z0 : ℂ, z0 ∈ UHP_an1 := ⟨Complex.I, by simp [UHP_an1]⟩
    have hc : ∀ x ∈ UHP_an1, ∀ y ∈ UHP_an1, P x = P y := fun x hx y hy =>
      isOpen_UHP_an1.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
        hP' (by simpa using h) hx hy
    refine ⟨C (P z0), ?_, fun z hz => ?_⟩
    · rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.zero_lt_one)
    · simpa using hc z hz z0 hz0
  | succ w ih =>
    intro P hP h
    have h' : EqOn (deriv^[w + 1] (deriv P)) 0 UHP_an1 := by
      rw [← Function.iterate_succ_apply]; exact h
    obtain ⟨q, hq, hqe⟩ := ih hP.deriv h'
    obtain ⟨Q, hQ, hQd⟩ := exists_antideriv_an1 w hq
    have hdiff : DifferentiableOn ℂ (fun z => P z - Q.eval z) UHP_an1 :=
      hP.differentiableOn.sub (Polynomial.differentiable Q).differentiableOn
    have hz : EqOn (deriv fun z => P z - Q.eval z) 0 UHP_an1 := by
      intro z hz
      have h2 : deriv (fun z => P z - Q.eval z) z = deriv P z - (derivative Q).eval z :=
        ((hP z hz).differentiableAt.hasDerivAt.sub (Polynomial.hasDerivAt Q z)).deriv
      rw [h2, hQd, hqe hz]; simp
    obtain ⟨z0, hz0⟩ : ∃ z0 : ℂ, z0 ∈ UHP_an1 := ⟨Complex.I, by simp [UHP_an1]⟩
    have hc : ∀ x ∈ UHP_an1, ∀ y ∈ UHP_an1, (fun z => P z - Q.eval z) x = (fun z => P z - Q.eval z) y :=
      fun x hx y hy =>
      isOpen_UHP_an1.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
        hdiff hz hx hy
    refine ⟨Q + C (P z0 - Q.eval z0), ?_, fun z hz' => ?_⟩
    · refine Submodule.add_mem _ hQ ?_
      rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.zero_lt_succ _)
    · have := hc z hz' z0 hz0
      simp only [Polynomial.eval_add, Polynomial.eval_C]
      linear_combination this

end RamanujanPeterssonGeneral
