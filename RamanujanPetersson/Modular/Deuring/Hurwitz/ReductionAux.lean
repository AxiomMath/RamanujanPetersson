module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.Forms
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

/-!
# Reduction theory of positive definite binary quadratic forms

If `R` and `R ∘ g` are both reduced (`det g = 1`), then `g` lies in the explicit finite set
`stabSet R` (and then `R ∘ g = R`), of cardinality `2 / hurwitzWeight R`.

## Main definitions

* `stabSet`: the stabilizer in `SL₂(ℤ)` of a reduced form, as a set of entry tuples.
* `tmat`: the matrix with given entries.

## Main results

* `isReducedForm_iff_hz`: `IsReducedForm a b c` without absolute values.
* `stab_bound`: if `R` and `R ∘ g` are reduced, `|g₀₀|, |g₁₀|, |g₁₁| ≤ 1` and `|g₀₁| ≤ 2`.
* `stab_check`: such a `g` lies in `stabSet R`.
* `stabSet_spec`: the elements of `stabSet R` have determinant `1` and fix `R`.
* `stabSet_card`: `#stabSet R · hurwitzWeight R = 2`.
-/

@[expose] public section

namespace RamanujanPetersson

open Matrix

/-- `[a, b, c]` is reduced iff `0 < a`, `-a ≤ b ≤ a ≤ c`, and `b ≥ 0` when `b = ±a` or `a = c`. -/
theorem isReducedForm_iff_hz (a b c : ℤ) :
    IsReducedForm a b c ↔
      0 < a ∧ -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧ ((b = a ∨ b = -a ∨ a = c) → 0 ≤ b) := by
  unfold IsReducedForm
  rcases abs_cases b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> constructor
  · rintro ⟨h3, h4, h5, h6⟩
    exact ⟨h3, by omega, h4, h5, fun h => h6 (by omega)⟩
  · rintro ⟨h3, h4, h5, h6, h7⟩
    exact ⟨h3, h5, h6, fun _ => h2⟩
  · rintro ⟨h3, h4, h5, h6⟩
    exact ⟨h3, by omega, by omega, h5, fun h => h6 (by omega)⟩
  · rintro ⟨h3, h4, h5, h6, h7⟩
    exact ⟨h3, by omega, h6, fun h => h7 (by omega)⟩

/-! ### Lower bounds for reduced forms -/

/-- For a reduced `Q = [a, b, c]`, `a (x² - |x||y|) + c y² ≤ Q(x, y)`. -/
theorem eval_lb {Q : QForm} (h : IsReducedForm Q.1 Q.2.1 Q.2.2) (x y : ℤ) :
    Q.1 * (x ^ 2 - |x| * |y|) + Q.2.2 * y ^ 2 ≤ Q.eval x y := by
  obtain ⟨-, hb, -, -⟩ := h
  simp only [QForm.eval]
  have h1 : -(|Q.2.1| * (|x| * |y|)) ≤ Q.2.1 * x * y := by
    have : |Q.2.1 * x * y| = |Q.2.1| * (|x| * |y|) := by rw [abs_mul, abs_mul, mul_assoc]
    rw [← this]; exact neg_abs_le _
  have h2 : |Q.2.1| * (|x| * |y|) ≤ Q.1 * (|x| * |y|) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  nlinarith

/-- `u ≤ u² - uv + v²` for `u, v ≥ 0`. -/
theorem aux_sq (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) : u ≤ u ^ 2 - u * v + v ^ 2 := by
  rcases lt_or_ge v u with h | h
  · nlinarith [mul_nonneg hu (show (0 : ℤ) ≤ u - v - 1 by omega), sq_nonneg v]
  · nlinarith [Int.le_self_sq u, mul_nonneg hv (sub_nonneg.2 h)]

/-- For a reduced `Q = [a, b, c]`, `a |x| ≤ Q(x, y)` and `a |y| ≤ Q(x, y)`. -/
theorem eval_lb2 {Q : QForm} (h : IsReducedForm Q.1 Q.2.1 Q.2.2) (x y : ℤ) :
    Q.1 * |x| ≤ Q.eval x y ∧ Q.1 * |y| ≤ Q.eval x y := by
  have h1 := eval_lb h x y
  have ha := h.1
  have hac := h.2.2.1
  have hx := sq_abs x
  have hy := sq_abs y
  have k1 := aux_sq |x| |y| (abs_nonneg _) (abs_nonneg _)
  have k2 := aux_sq |y| |x| (abs_nonneg _) (abs_nonneg _)
  have k3 : Q.1 * y ^ 2 ≤ Q.2.2 * y ^ 2 := mul_le_mul_of_nonneg_right hac (sq_nonneg _)
  constructor
  · have := mul_le_mul_of_nonneg_left k1 ha.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left k2 ha.le
    nlinarith

/-- `(Q ∘ g)(g₁₁, -g₁₀) = a (det g)²` for `Q = [a, b, c]`. -/
theorem comp_eval_inv1 (Q : QForm) (g : M2) :
    (Q.comp g).eval (g 1 1) (-(g 1 0)) = Q.1 * g.det ^ 2 := by
  simp only [QForm.comp, QForm.eval, det_fin_two]; ring

/-- `(Q ∘ g)(-g₀₁, g₀₀) = c (det g)²` for `Q = [a, b, c]`. -/
theorem comp_eval_inv2 (Q : QForm) (g : M2) :
    (Q.comp g).eval (-(g 0 1)) (g 0 0) = Q.2.2 * g.det ^ 2 := by
  simp only [QForm.comp, QForm.eval, det_fin_two]; ring

/-- If `R` and `R ∘ g` are reduced (`det g = 1`), the entries of `g` are small:
`|g₀₀|, |g₁₀|, |g₁₁| ≤ 1` and `|g₀₁| ≤ 2`. -/
theorem stab_bound {R : QForm} (hR : IsReducedForm R.1 R.2.1 R.2.2) (g : M2) (hg : g.det = 1)
    (hR' : IsReducedForm (R.comp g).1 (R.comp g).2.1 (R.comp g).2.2) :
    |g 0 0| ≤ 1 ∧ |g 0 1| ≤ 2 ∧ |g 1 0| ≤ 1 ∧ |g 1 1| ≤ 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two]; exact hg
  have i1 := comp_eval_inv1 R g
  have i2 := comp_eval_inv2 R g
  rw [hg, one_pow, mul_one] at i1 i2
  have e1 : (R.comp g).1 = R.eval (g 0 0) (g 1 0) := rfl
  have e3 : (R.comp g).2.2 = R.eval (g 0 1) (g 1 1) := rfl
  have hA := eval_lb2 hR (g 0 0) (g 1 0)
  have hB := eval_lb2 hR' (g 1 1) (-(g 1 0))
  rw [i1, abs_neg] at hB
  rw [← e1] at hA
  have ha := hR.1
  have ha' := hR'.1
  have k1 := eval_lb hR (g 0 1) (g 1 1)
  have k2 := eval_lb hR' (-(g 0 1)) (g 0 0)
  rw [i2, neg_sq, abs_neg] at k2
  rw [← e3] at k1
  set p := g 0 0
  set q := g 0 1
  set r := g 1 0
  set s := g 1 1
  set a := R.1
  set a' := (R.comp g).1
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
  have hsr : s ≠ 0 ∨ r ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
  have h1 : a ≤ a' := by
    rcases hpr with h | h
    · have := Int.one_le_abs h; nlinarith
    · have := Int.one_le_abs h; nlinarith
  have h2 : a' ≤ a := by
    rcases hsr with h | h
    · have := Int.one_le_abs h; nlinarith
    · have := Int.one_le_abs h; nlinarith
  have hp : |p| ≤ 1 := le_of_mul_le_mul_left (by nlinarith [hA.1]) ha
  have hr : |r| ≤ 1 := le_of_mul_le_mul_left (by nlinarith [hA.2]) ha
  have hs : |s| ≤ 1 := le_of_mul_le_mul_left (by nlinarith [hB.1, abs_nonneg s]) ha
  refine ⟨hp, ?_, hr, hs⟩
  rw [abs_le] at hp hr hs
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero, sub_zero] at hdet
    have hps : |p| = 1 ∧ |s| = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h <;>
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h', h''⟩ | ⟨h', h''⟩ <;>
        simp [h', h'']
    have hp2 : p ^ 2 = 1 := by rw [← sq_abs, hps.1]; norm_num
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hps.2]; norm_num
    rw [hps.1] at k2
    rw [hps.2] at k1
    rw [hp2] at k2
    rw [hs2] at k1
    have hq2 : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
    have : a * (q ^ 2 - |q|) ≤ 0 := by
      have : a' = a := le_antisymm h2 h1
      rw [this] at k2; nlinarith
    have : |q| ^ 2 ≤ |q| := by
      by_contra hc; push Not at hc
      have : 0 < a * (q ^ 2 - |q|) := mul_pos ha (by linarith)
      linarith
    nlinarith [abs_nonneg q]
  · have hr1 : r = 1 ∨ r = -1 := by omega
    rw [abs_le]
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hs1, hs2⟩ := hs
    interval_cases p <;> interval_cases s <;> rcases hr1 with h | h <;> rw [h] at hdet <;>
      constructor <;> omega

/-! ### The explicit stabilizers -/

/-- Stabilizer of `a(x² + xy + y²)`, as tuples `(g₀₀, g₀₁, g₁₀, g₁₁)`. -/
def S6 : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 0, 1), (-1, 0, 0, -1), (0, -1, 1, 1), (0, 1, -1, -1), (1, 1, -1, 0), (-1, -1, 1, 0)}

/-- Stabilizer of `a(x² + y²)`. -/
def S4 : Finset (ℤ × ℤ × ℤ × ℤ) := {(1, 0, 0, 1), (-1, 0, 0, -1), (0, -1, 1, 0), (0, 1, -1, 0)}

/-- `{±1}`. -/
def S2 : Finset (ℤ × ℤ × ℤ × ℤ) := {(1, 0, 0, 1), (-1, 0, 0, -1)}

/-- The stabilizer of a reduced form `[a, b, c]`. -/
def stabSet (a b c : ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  if a = b ∧ b = c then S6 else if b = 0 ∧ a = c then S4 else S2

/-- `#stabSet a b c · hurwitzWeight a b c = 2`. -/
theorem stabSet_card (a b c : ℤ) : ((stabSet a b c).card : ℚ) * hurwitzWeight a b c = 2 := by
  unfold stabSet hurwitzWeight
  split_ifs <;> simp [S6, S4, S2] <;> norm_num

/-- The matrix with entries `t`. -/
def tmat (t : ℤ × ℤ × ℤ × ℤ) : M2 := !![t.1, t.2.1; t.2.2.1, t.2.2.2]

/-- Every `t ∈ stabSet a b c` has `t₀₀ t₁₁ - t₀₁ t₁₀ = 1` and fixes `[a, b, c]`. -/
theorem stabSet_spec {a b c : ℤ} {t : ℤ × ℤ × ℤ × ℤ} (ht : t ∈ stabSet a b c) :
    t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 ∧ QForm.comp (a, b, c) (tmat t) = (a, b, c) := by
  unfold stabSet at ht
  split_ifs at ht with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1
    revert t
    simp only [S6, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    simp [tmat, QForm.comp, QForm.eval]
    all_goals ring_nf
    all_goals trivial
  · obtain ⟨rfl, rfl⟩ := h2
    revert t
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    simp [tmat, QForm.comp, QForm.eval]
  · revert t
    simp only [S2, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    simp [tmat, QForm.comp, QForm.eval]

/-- If `[a, b, c]` is reduced, `ps - qr = 1`, `|p|, |r|, |s| ≤ 1`, `|q| ≤ 2`, and
`[a, b, c] ∘ (p q; r s)` is reduced, then `(p, q, r, s) ∈ stabSet a b c`. -/
theorem stab_check (a b c p q r s : ℤ) (hR : IsReducedForm a b c) (hdet : p * s - q * r = 1)
    (hp : -1 ≤ p ∧ p ≤ 1) (hq : -2 ≤ q ∧ q ≤ 2) (hr : -1 ≤ r ∧ r ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1)
    (hR' : IsReducedForm (QForm.eval (a, b, c) p r)
      (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) (QForm.eval (a, b, c) q s)) :
    (p, q, r, s) ∈ stabSet a b c := by
  rw [isReducedForm_iff_hz] at hR hR'
  simp only [QForm.eval] at hR'
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hs1, hs2⟩ := hs
  interval_cases p <;> interval_cases r <;> interval_cases s <;> (try omega) <;>
    interval_cases q <;> (try omega) <;> norm_num at hR' <;> unfold stabSet <;>
    split_ifs <;> simp [S6, S4, S2] <;> omega

end RamanujanPetersson
