module

public import RamanujanPetersson.Modular.ES.HypAux
public import RamanujanPetersson.Modular.Basic

/-!
# Reduction theory for integral binary quadratic forms

A form `(A, B, C)` is `A x² + B x y + C y²`. `SL₂(ℤ)` acts on the right by `f ↦ f ∘ γ`, preserving
the discriminant, and every positive definite form is equivalent to a reduced one.

## Main definitions

* `QF`: integral binary quadratic forms `(A, B, C)`.
* `fAct`: the right action `f ↦ f ∘ γ` of `SL₂(ℤ)`.

## Main results

* `disc_fAct`: the discriminant is invariant.
* `exists_reduced`: every positive definite form is equivalent to a reduced form.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- An integral binary quadratic form `(A, B, C)`. -/
abbrev QF := ℤ × ℤ × ℤ

/-- The value `A x² + B x y + C y²`. -/
def fval (f : QF) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- The right action of `γ = [[p, q], [r, s]]`: `(f ∘ γ)(x, y) = f (p x + q y, r x + s y)`. -/
def fAct (f : QF) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : QF :=
  (fval f (γ.1 0 0) (γ.1 1 0),
   2 * f.1 * γ.1 0 0 * γ.1 0 1 + f.2.1 * (γ.1 0 0 * γ.1 1 1 + γ.1 0 1 * γ.1 1 0) +
     2 * f.2.2 * γ.1 1 0 * γ.1 1 1,
   fval f (γ.1 0 1) (γ.1 1 1))

/-- `(f ∘ γ)(x, y) = f(p x + q y, r x + s y)` for `γ = [[p, q], [r, s]]`. -/
lemma fval_fAct (f : QF) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ) :
    fval (fAct f γ) x y =
      fval f (γ.1 0 0 * x + γ.1 0 1 * y) (γ.1 1 0 * x + γ.1 1 1 * y) := by
  simp only [fval, fAct]; ring

/-- `f ∘ (γ δ) = (f ∘ γ) ∘ δ`. -/
lemma fAct_mul (f : QF) (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fAct f (γ * δ) = fAct (fAct f γ) δ := by
  simp only [fAct, fval, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- `f ∘ 1 = f`. -/
lemma fAct_one (f : QF) : fAct f 1 = f := by
  simp [fAct, fval]

/-- The discriminant `B² - 4AC` is invariant under `SL₂(ℤ)`. -/
lemma disc_fAct (f : QF) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (fAct f γ).2.1 ^ 2 - 4 * (fAct f γ).1 * (fAct f γ).2.2 = f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  simp only [fAct, fval]
  have : (γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0) ^ 2 = 1 := by rw [hdet]; norm_num
  linear_combination (f.2.1 ^ 2 - 4 * f.1 * f.2.2) * this

/-- The matrix `S = [[0, -1], [1, 0]]` as an element of `SL₂(ℤ)`. -/
def slS : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

/-- `(A, B, C) ∘ [[1, k], [0, 1]] = (A, B + 2Ak, Ak² + Bk + C)`. -/
lemma fAct_unipT (f : QF) (k : ℤ) :
    fAct f (unipT k) = (f.1, f.2.1 + 2 * f.1 * k, f.1 * k ^ 2 + f.2.1 * k + f.2.2) := by
  simp [fAct, fval, unipT]; ring

/-- `(A, B, C) ∘ S = (C, -B, A)`. -/
lemma fAct_slS (f : QF) : fAct f slS = (f.2.2, -f.2.1, f.1) := by
  simp [fAct, fval, slS]

/-- `IsReducedForm a b c` holds iff `0 < a`, `-a ≤ b ≤ a`, `a ≤ c`, and `0 ≤ b` whenever `b = ±a`
or `a = c`. -/
lemma isReducedForm_iff (a b c : ℤ) :
    IsReducedForm a b c ↔ 0 < a ∧ -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧ ((b = a ∨ b = -a ∨ a = c) → 0 ≤ b) := by
  unfold IsReducedForm
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    rw [abs_le] at h1
    refine ⟨h0, h1.1, h1.2, h2, fun h => h3 ?_⟩
    rcases h with h | h | h
    · left; rw [h, abs_of_nonneg h0.le]
    · left; rw [h, abs_neg, abs_of_nonneg h0.le]
    · right; exact h
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, abs_le.2 ⟨h1, h2⟩, h3, fun h => h4 ?_⟩
    rcases h with h | h
    · rcases (abs_eq h0.le).1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- For `A > 0` there is `k ∈ ℤ` with `-A < B + 2Ak ≤ A`. -/
lemma exists_shift (A B : ℤ) (hA : 0 < A) : ∃ k : ℤ, -A < B + 2 * A * k ∧ B + 2 * A * k ≤ A := by
  refine ⟨-((B + A - 1) / (2 * A)), ?_, ?_⟩
  · have h1 := Int.emod_add_mul_ediv (B + A - 1) (2 * A)
    have h2 := Int.emod_nonneg (B + A - 1) (by omega : 2 * A ≠ 0)
    have h3 := Int.emod_lt_of_pos (B + A - 1) (by omega : 0 < 2 * A)
    nlinarith
  · have h1 := Int.emod_add_mul_ediv (B + A - 1) (2 * A)
    have h2 := Int.emod_nonneg (B + A - 1) (by omega : 2 * A ≠ 0)
    have h3 := Int.emod_lt_of_pos (B + A - 1) (by omega : 0 < 2 * A)
    nlinarith

/-- Every positive definite form (`A > 0`, `B² - 4AC < 0`) is `SL₂(ℤ)`-equivalent to a reduced
form; the statement is quantified over the value `m` of `A`. -/
theorem exists_reduced : ∀ (m : ℕ) (f : QF), f.1.toNat = m → 0 < f.1 →
    f.2.1 ^ 2 - 4 * f.1 * f.2.2 < 0 →
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsReducedForm (fAct f γ).1 (fAct f γ).2.1 (fAct f γ).2.2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f hm hA hD
    obtain ⟨k, hk1, hk2⟩ := exists_shift f.1 f.2.1 hA
    obtain ⟨A, B, C⟩ := f
    simp only at hA hD hk1 hk2 hm
    set f1 := fAct (A, B, C) (unipT k) with hf1
    have hf1' : f1 = (A, B + 2 * A * k, A * k ^ 2 + B * k + C) := by
      rw [hf1, fAct_unipT]
    have hD1 : (B + 2 * A * k) ^ 2 - 4 * A * (A * k ^ 2 + B * k + C) < 0 := by nlinarith
    by_cases hC : A * k ^ 2 + B * k + C < A
    · have hC0 : 0 < A * k ^ 2 + B * k + C := by nlinarith [sq_nonneg (B + 2 * A * k)]
      have hf2 : fAct f1 slS = (A * k ^ 2 + B * k + C, -(B + 2 * A * k), A) := by
        rw [fAct_slS, hf1']
      obtain ⟨γ, hγ⟩ := ih (A * k ^ 2 + B * k + C).toNat (by omega) (fAct f1 slS)
        (by rw [hf2]) (by rw [hf2]; exact hC0) (by rw [hf2]; simp only; nlinarith)
      refine ⟨unipT k * slS * γ, ?_⟩
      rw [fAct_mul, fAct_mul, ← hf1]
      exact hγ
    · push Not at hC
      by_cases hB : 0 ≤ B + 2 * A * k ∨ A ≠ A * k ^ 2 + B * k + C
      · refine ⟨unipT k, ?_⟩
        rw [← hf1, hf1']
        simp only
        rw [isReducedForm_iff]
        refine ⟨hA, hk1.le, hk2, hC, ?_⟩
        intro h
        omega
      · push Not at hB
        refine ⟨unipT k * slS, ?_⟩
        rw [fAct_mul, ← hf1, fAct_slS, hf1']
        simp only
        rw [isReducedForm_iff]
        omega

end RamanujanPetersson
