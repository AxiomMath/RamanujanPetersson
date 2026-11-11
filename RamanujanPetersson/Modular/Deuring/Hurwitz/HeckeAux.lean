module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.RedForms
public import RamanujanPetersson.Modular.Deuring.Hurwitz.Cosets
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Positivity, divisibility and the adjugate pairing for binary quadratic forms

A positive definite form takes positive values away from `0`, and stays positive definite under
substitution by a matrix of nonzero determinant. Divisibility of all coefficients by `m` is
preserved by substitution and is invariant under `SL₂(ℤ)`. For `det X = p ≠ 0`, `Q ∘ X = p² Q'` iff
`Q = Q' ∘ adj X`.

## Main results

* `QForm.eval_pos`: `Q(x, y) > 0` for `(x, y) ≠ (0, 0)`.
* `QForm.comp_pos`: `Q ∘ g` is positive definite when `det g ≠ 0`.
* `QForm.dvd_comp_gam`: `m ∣ Q ∘ γ` iff `m ∣ Q` for `γ ∈ SL₂(ℤ)`.
* `comp_adj_iff`: `Q ∘ X = p² Q'` iff `Q = Q' ∘ adj X`.
-/

@[expose] public section

namespace RamanujanPetersson

open Matrix Function

namespace QForm

/-- A positive definite form (`a > 0`, `4ac - b² > 0`) has `Q(x, y) > 0` for `(x, y) ≠ (0, 0)`. -/
theorem eval_pos {Q : QForm} (ha : 0 < Q.1) (hD : 0 < Q.disc) {x y : ℤ} (h : (x, y) ≠ (0, 0)) :
    0 < Q.eval x y := by
  obtain ⟨a, b, c⟩ := Q
  simp only [eval, disc] at *
  have h4 : 0 < 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
    have e : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2)
        = (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
    rw [e]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        rintro rfl; exact h (by simp [hy])
      subst hy
      have : 0 < (2 * a * x) ^ 2 := by positivity
      simpa using this
    · have : 0 < (4 * a * c - b ^ 2) * y ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * a * x + b * y)]
  have : 0 < 4 * a := by omega
  exact pos_of_mul_pos_right h4 this.le

/-- If `Q` is positive definite and `det g ≠ 0`, then `Q ∘ g` has positive first coefficient and
positive discriminant. -/
theorem comp_pos {Q : QForm} (ha : 0 < Q.1) (hD : 0 < Q.disc) {g : M2} (hg : g.det ≠ 0) :
    0 < (Q.comp g).1 ∧ 0 < (Q.comp g).disc := by
  refine ⟨?_, ?_⟩
  · apply eval_pos ha hD
    intro h
    simp only [Prod.mk.injEq] at h
    apply hg
    rw [Matrix.det_fin_two]
    rw [h.1, h.2]; ring
  · rw [disc_comp]; positivity

/-- `m` divides all coefficients of `Q` iff `Q = m • Q₀` for some form `Q₀`. -/
theorem dvd_iff {m : ℤ} {Q : QForm} : Dvd m Q ↔ ∃ Q0 : QForm, Q = Q0.smul m := by
  obtain ⟨a, b, c⟩ := Q
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    exact ⟨(x, y, z), by simp only [smul, Prod.mk.injEq] at *; refine ⟨?_, ?_, ?_⟩ <;> linarith⟩
  · rintro ⟨⟨x, y, z⟩, h⟩
    simp only [smul, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨⟨x, by simp only [h1]⟩, ⟨y, by simp only [h2]⟩, ⟨z, by simp only [h3]⟩⟩

/-- `m • Q = [m a, m b, m c]`. -/
theorem smul_def (m : ℤ) (Q : QForm) : Q.smul m = (m * Q.1, m * Q.2.1, m * Q.2.2) := rfl

/-- `Q ↦ m • Q` is injective for `m ≠ 0`. -/
theorem smul_injective {m : ℤ} (hm : m ≠ 0) : Function.Injective (smul m) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [smul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Prod.mk.injEq]
  exact ⟨mul_left_cancel₀ hm h1, mul_left_cancel₀ hm h2, mul_left_cancel₀ hm h3⟩

/-- `disc (m • Q) = m² disc Q`. -/
theorem smul_disc (m : ℤ) (Q : QForm) : (Q.smul m).disc = m ^ 2 * Q.disc := by
  simp only [smul, disc]; ring

/-- If `m` divides all coefficients of `Q`, it divides all coefficients of `Q ∘ g`. -/
theorem dvd_comp {m : ℤ} {Q : QForm} (h : Dvd m Q) (g : M2) : Dvd m (Q.comp g) := by
  obtain ⟨Q0, rfl⟩ := dvd_iff.1 h
  rw [comp_smul]
  exact dvd_iff.2 ⟨_, rfl⟩

/-- For `γ ∈ SL₂(ℤ)`, `m` divides all coefficients of `Q ∘ γ` iff it divides those of `Q`. -/
theorem dvd_comp_gam {m : ℤ} {Q : QForm} (γ : Gam) : Dvd m (Q.comp (γ : M2)) ↔ Dvd m Q := by
  refine ⟨fun h => ?_, fun h => dvd_comp h _⟩
  have := dvd_comp h ((γ⁻¹ : Gam) : M2)
  rwa [comp_comp, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, comp_one] at this

/-- `(m • Q) / m = Q` for `m ≠ 0`. -/
theorem div_smul {m : ℤ} (hm : m ≠ 0) (Q : QForm) : (Q.smul m).div m = Q := by
  obtain ⟨a, b, c⟩ := Q
  simp [smul, div, Int.mul_ediv_cancel_left _ hm]

/-- If `m` divides all coefficients of `Q`, then `m • (Q / m) = Q`. -/
theorem smul_div {m : ℤ} {Q : QForm} (h : Dvd m Q) : (Q.div m).smul m = Q := by
  obtain ⟨Q0, rfl⟩ := dvd_iff.1 h
  obtain ⟨a, b, c⟩ := Q0
  by_cases hm : m = 0
  · subst hm; simp [smul]
  · simp [smul, div, Int.mul_ediv_cancel_left _ hm]

/-- If `m ≠ 0` divides all coefficients of `Q`, then `(Q / m) ∘ g = (Q ∘ g) / m`. -/
theorem comp_div {m : ℤ} {Q : QForm} (hm : m ≠ 0) (h : Dvd m Q) (g : M2) :
    (Q.div m).comp g = (Q.comp g).div m := by
  obtain ⟨Q0, rfl⟩ := dvd_iff.1 h
  rw [div_smul hm, comp_smul, div_smul hm]

end QForm

/-! ### The adjugate pairing -/

/-- For `det X = p ≠ 0`, `Q ∘ X = p² Q'` iff `Q = Q' ∘ adj X`. -/
theorem comp_adj_iff {p : ℤ} (hp : p ≠ 0) {X : M2} (hX : X.det = p) (Q Q' : QForm) :
    Q.comp X = Q'.smul (p ^ 2) ↔ Q = Q'.comp X.adjugate := by
  have h1 : X * X.adjugate = p • (1 : M2) := by rw [Matrix.mul_adjugate, hX]
  have h2 : X.adjugate * X = p • (1 : M2) := by rw [Matrix.adjugate_mul, hX]
  constructor
  · intro h
    have := congrArg (fun R => R.comp X.adjugate) h
    simp only [QForm.comp_comp, h1, QForm.comp_scalar, QForm.comp_smul] at this
    exact QForm.smul_injective (pow_ne_zero 2 hp) this
  · intro h
    rw [h, QForm.comp_comp, h2, QForm.comp_scalar]

end RamanujanPetersson
