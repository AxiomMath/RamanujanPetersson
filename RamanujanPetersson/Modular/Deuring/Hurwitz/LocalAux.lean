module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.Cosets
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The forms `Q ∘ V_j` and roots of quadratic polynomials

* `Q ∘ V_j` explicitly, and when `p² ∣ Q ∘ V_j`;
* the number of roots of `a x² + b x + c` over a finite field of odd characteristic.

## Main results

* `comp_cosetRep_of_lt`, `comp_cosetRep_last`: the coefficients of `Q ∘ V_j`.
* `dvd_comp_cosetRep_of_lt_iff`, `dvd_comp_cosetRep_last_iff`: when `p² ∣ Q ∘ V_j`.
* `card_quad_roots`: `#{x | ax² + bx + c = 0} = χ(b² - 4ac) + 1`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- For `j < p` and `Q = [a, b, c]`, `Q ∘ V_j = [a p², p (2aj + b), Q(j, 1)]`. -/
theorem comp_cosetRep_of_lt (Q : QForm) {p : ℕ} {j : Fin (p + 1)} (h : (j : ℕ) < p) :
    Q.comp (cosetRep p j) =
      (Q.1 * (p : ℤ) ^ 2, (p : ℤ) * (2 * Q.1 * (j : ℕ) + Q.2.1), Q.eval (j : ℕ) 1) := by
  rw [cosetRep_of_lt h]
  simp only [QForm.comp, QForm.eval, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp
  ring

/-- For `Q = [a, b, c]`, `Q ∘ V_p = [a, p b, c p²]`. -/
theorem comp_cosetRep_last (Q : QForm) (p : ℕ) :
    Q.comp (cosetRep p (Fin.last p)) = (Q.1, (p : ℤ) * Q.2.1, Q.2.2 * (p : ℤ) ^ 2) := by
  rw [cosetRep_last]
  simp only [QForm.comp, QForm.eval, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp
  ring

/-- For `j < p`, `p²` divides all coefficients of `Q ∘ V_j` iff `p ∣ 2aj + b` and `p² ∣ Q(j, 1)`.
-/
theorem dvd_comp_cosetRep_of_lt_iff (Q : QForm) {p : ℕ} (hp : p ≠ 0) {j : Fin (p + 1)}
    (h : (j : ℕ) < p) :
    QForm.Dvd ((p : ℤ) ^ 2) (Q.comp (cosetRep p j)) ↔
      (p : ℤ) ∣ 2 * Q.1 * (j : ℕ) + Q.2.1 ∧ (p : ℤ) ^ 2 ∣ Q.eval (j : ℕ) 1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  rw [comp_cosetRep_of_lt Q h, QForm.Dvd, pow_two, mul_dvd_mul_iff_left hp0]
  simp [← pow_two]

/-- `p²` divides all coefficients of `Q ∘ V_p` iff `p² ∣ a` and `p ∣ b`. -/
theorem dvd_comp_cosetRep_last_iff (Q : QForm) {p : ℕ} (hp : p ≠ 0) :
    QForm.Dvd ((p : ℤ) ^ 2) (Q.comp (cosetRep p (Fin.last p))) ↔
      (p : ℤ) ^ 2 ∣ Q.1 ∧ (p : ℤ) ∣ Q.2.1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  rw [comp_cosetRep_last Q p, QForm.Dvd, pow_two, mul_dvd_mul_iff_left hp0]
  simp

/-- Roots of a quadratic polynomial over a finite field of odd characteristic: for `a ≠ 0`,
`#{x | a x² + b x + c = 0} = χ(b² - 4ac) + 1`. -/
theorem card_quad_roots {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (a b c : F) (ha : a ≠ 0) :
    (#{x : F | a * x ^ 2 + b * x + c = 0} : ℤ) = quadraticChar F (b ^ 2 - 4 * a * c) + 1 := by
  rw [← quadraticChar_card_sqrts hF]
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have key : ∀ x : F, a * x ^ 2 + b * x + c = 0 ↔ (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
    intro x
    have h4a : 4 * a ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) ha
    constructor
    · intro h; linear_combination (4 * a) * h
    · intro h
      have : (4 * a) * (a * x ^ 2 + b * x + c) = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left h4a
  congr 1
  refine Finset.card_nbij' (fun x => 2 * a * x + b) (fun y => (y - b) / (2 * a)) ?_ ?_ ?_ ?_
  · intro x hx; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      Set.coe_toFinset] at hx ⊢; exact (key x).1 hx
  · intro y hy; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      Set.coe_toFinset] at hy ⊢
    rw [key]; convert hy using 2; field_simp; ring
  · intro x _; simp only; field_simp; ring
  · intro y _; simp only; field_simp; ring

end RamanujanPetersson
