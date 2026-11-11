module

public import RamanujanPetersson.Modular.ES.FormStab

/-!
# Dictionary between matrices and quadratic forms

`M = [[a, b], [c, d]] ↦ (c, d - a, -b)`; conjugation by `γ` corresponds to `f ↦ f ∘ γ`. The
centraliser of `M` corresponds to the stabiliser of its form, which identifies the Popa–Zagier
weight of an elliptic matrix with minus the Hurwitz weight of its reduced form.

## Main definitions

* `formOf`: the form `c x² + (d - a) x y - b y²` of `M = [[a, b], [c, d]]`.
* `matOf`: the matrix of trace `t` with form `f`.
* `negF`: the negative of a form.

## Main results

* `formOf_conj`: `formOf (γ⁻¹ M γ) = formOf M ∘ γ`.
* `centralizer_iff`: `γ` commutes with `M` iff it fixes `formOf M`.
* `pzWeight_matOf_red`: `pzWeight (matOf t g) = -hurwitzWeight g` for reduced `g`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- The form attached to a matrix: `c x² + (d - a) x y - b y²`. -/
def formOf (M : Mat2) : QF := (M 1 0, M 1 1 - M 0 0, -M 0 1)

/-- The matrix `[[(t - B)/2, -C], [A, (t + B)/2]]`, which has trace `t` and form `(A, B, C)` when
`B ≡ t (mod 2)`. -/
def matOf (t : ℤ) (f : QF) : Mat2 := !![(t - f.2.1) / 2, -f.2.2; f.1, (t + f.2.1) / 2]

/-- Conjugation corresponds to the action on forms: `formOf (γ⁻¹ M γ) = formOf M ∘ γ`. -/
lemma formOf_conj (γ : SL2Z) (M : Mat2) :
    formOf ((γ⁻¹ : SL2Z).1 * M * γ.1) = fAct (formOf M) γ := by
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [formOf, fAct, fval, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- `matOf (tr M) (formOf M) = M`. -/
lemma matOf_formOf (M : Mat2) : matOf M.trace (formOf M) = M := by
  apply mat2_eq_of_entries <;>
    simp only [matOf, formOf, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] <;>
    omega

/-- `formOf (matOf t f) = f` when `B ≡ t (mod 2)`. -/
lemma formOf_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) : formOf (matOf t f) = f := by
  obtain ⟨A, B, C⟩ := f
  simp only [formOf, matOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h ⊢
  refine Prod.ext rfl (Prod.ext ?_ (by simp))
  simp only
  omega

/-- `tr (matOf t f) = t` when `B ≡ t (mod 2)`. -/
lemma trace_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) : (matOf t f).trace = t := by
  simp only [matOf, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  omega

/-- `4 det (matOf t f) = t² - (B² - 4AC)` when `B ≡ t (mod 2)`. -/
lemma det_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) :
    4 * (matOf t f).det = t ^ 2 - (f.2.1 ^ 2 - 4 * f.1 * f.2.2) := by
  obtain ⟨k, hk⟩ : ∃ k, t - f.2.1 = 2 * k := ⟨(t - f.2.1) / 2, by omega⟩
  have h1 : (t - f.2.1) / 2 = k := by omega
  have h2 : (t + f.2.1) / 2 = t - k := by omega
  simp only [matOf, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [h1, h2]
  have : f.2.1 = t - 2 * k := by omega
  rw [this]
  ring

/-- `γ ∈ SL₂(ℤ)` commutes with `M` if and only if it fixes `formOf M`. -/
lemma centralizer_iff (M : Mat2) (γ : SL2Z) :
    γ.1 * M = M * γ.1 ↔ fAct (formOf M) γ = formOf M := by
  rw [← formOf_conj]
  constructor
  · intro h
    have : (γ⁻¹ : SL2Z).1 * M * γ.1 = M := by
      rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul]
    rw [this]
  · intro h
    have h2 : matOf M.trace (formOf ((γ⁻¹ : SL2Z).1 * M * γ.1)) = matOf M.trace (formOf M) := by
      rw [h]
    rw [matOf_formOf] at h2
    have h3 : ((γ⁻¹ : SL2Z).1 * M * γ.1).trace = M.trace := trace_conj γ M
    rw [← h3, matOf_formOf] at h2
    exact mul_eq_of_conj γ h2.symm

/-- The negative of a form. -/
def negF (f : QF) : QF := (-f.1, -f.2.1, -f.2.2)

/-- `(negF f) ∘ γ = negF (f ∘ γ)`. -/
lemma fAct_neg (f : QF) (γ : SL2Z) : fAct (negF f) γ = negF (fAct f γ) := by
  simp only [fAct, fval, negF]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- `γ` fixes `negF f` if and only if it fixes `f`. -/
lemma stab_neg (f : QF) (γ : SL2Z) : fAct (negF f) γ = negF f ↔ fAct f γ = f := by
  rw [fAct_neg]
  constructor
  · intro h
    have := congrArg negF h
    simpa [negF] using this
  · intro h; rw [h]

/-- For `B ≡ t (mod 2)`, `centralizerCard (matOf t f)` is half the order of the stabiliser of `f`
in `SL₂(ℤ)`. -/
lemma centralizerCard_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) :
    centralizerCard (matOf t f) = Nat.card {γ : SL2Z // fAct f γ = f} / 2 := by
  unfold centralizerCard
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro γ
  rw [centralizer_iff, formOf_matOf t f h]

/-- If `B ≡ t (mod 2)`, `A ≠ 0` and `B² - 4AC < 0`, then `pzWeight (matOf t f) = -1/(s/2)`, `s` the
order of the stabiliser of `f` in `SL₂(ℤ)`. -/
lemma pzWeight_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) (hA : f.1 ≠ 0)
    (hD : f.2.1 ^ 2 - 4 * f.1 * f.2.2 < 0) :
    pzWeight (matOf t f) = -1 / ((Nat.card {γ : SL2Z // fAct f γ = f} / 2 : ℕ) : ℚ) := by
  have h4 := det_matOf t f h
  have htr := trace_matOf t f h
  have hD' : (matOf t f).trace ^ 2 - 4 * (matOf t f).det < 0 := by
    rw [htr]; nlinarith
  have h1 : ¬ ((matOf t f) 0 1 = 0 ∧ (matOf t f) 1 0 = 0 ∧ (matOf t f) 0 0 = (matOf t f) 1 1) := by
    intro ⟨_, h2, _⟩
    apply hA
    simpa [matOf] using h2
  simp only [pzWeight]
  rw [ite_eq_right h1, ite_eq_left hD', centralizerCard_matOf t f h]

/-- For a reduced form `g` with `B ≡ t (mod 2)` and `B² - 4AC < 0`,
`pzWeight (matOf t g) = -hurwitzWeight g`. -/
lemma pzWeight_matOf_red (t : ℤ) (g : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (h : (t - g.2.1) % 2 = 0) (hD : g.2.1 ^ 2 - 4 * g.1 * g.2.2 < 0) :
    pzWeight (matOf t g) = -hurwitzWeight g.1 g.2.1 g.2.2 := by
  have hA := ((isReducedForm_iff _ _ _).1 hg).1
  rw [pzWeight_matOf t g h hA.ne' hD, stab_card g hg]
  unfold hurwitzWeight
  split_ifs <;> norm_num

/-- For a reduced form `g` with `B ≡ t (mod 2)` and `B² - 4AC < 0`,
`pzWeight (matOf t (negF g)) = -hurwitzWeight g`. -/
lemma pzWeight_matOf_neg (t : ℤ) (g : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (h : (t - g.2.1) % 2 = 0) (hD : g.2.1 ^ 2 - 4 * g.1 * g.2.2 < 0) :
    pzWeight (matOf t (negF g)) = -hurwitzWeight g.1 g.2.1 g.2.2 := by
  have hA := ((isReducedForm_iff _ _ _).1 hg).1
  have h' : (t - (negF g).2.1) % 2 = 0 := by simp only [negF]; omega
  rw [pzWeight_matOf t (negF g) h' (by simp only [negF]; omega) (by simp only [negF]; nlinarith),
    Nat.card_congr (Equiv.subtypeEquivRight (fun γ => stab_neg g γ)), stab_card g hg]
  unfold hurwitzWeight
  split_ifs <;> norm_num

end RamanujanPetersson
