module

public import RamanujanPetersson.Modular.ES.FormRed

/-!
# Uniqueness of reduced forms and their stabilisers

If a form `(A, B, C)` and its transform by `γ = [[p, q], [r, s]] ∈ SL₂(ℤ)` are both reduced, then
they are equal, and `γ = ±1`, or `γ = ±S` with `A = C`, `B = 0`, or `γ` is one of
`[[0, -1], [1, 1]]`, `[[-1, -1], [1, 0]]`, `[[0, 1], [-1, -1]]`, `[[1, 1], [-1, 0]]` with
`A = B = C`.

## Main results

* `key_int`: this statement in terms of the entries `p, q, r, s`.
* `key_fAct`: this statement for `fAct f γ`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- A reduced form satisfies `A (x² - |xy| + y²) ≤ A x² + B x y + C y²`. -/
lemma red_lower (A B C x y : ℤ) (h : IsReducedForm A B C) :
    A * (x ^ 2 - |x * y| + y ^ 2) ≤ A * x ^ 2 + B * x * y + C * y ^ 2 := by
  rw [isReducedForm_iff] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rcases le_total 0 (x * y) with hxy | hxy
  · rw [abs_of_nonneg hxy]
    nlinarith [sq_nonneg y]
  · rw [abs_of_nonpos hxy]
    nlinarith [sq_nonneg y]

/-- `x² - |xy| + y² ≥ 1` for `(x, y) ≠ (0, 0)`. -/
lemma sq_sub_abs_ge_one (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : 1 ≤ x ^ 2 - |x * y| + y ^ 2 := by
  rcases le_total 0 (x * y) with hxy | hxy
  · rw [abs_of_nonneg hxy]
    rcases h with h | h
    · by_cases hy : y = 0
      · subst hy; have : 1 ≤ x ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
        simpa using this
      · have : 1 ≤ x * y := by
          rcases lt_or_gt_of_ne (mul_ne_zero h hy) with h' | h'
          · omega
          · omega
        nlinarith [sq_nonneg (x - y)]
    · by_cases hx : x = 0
      · subst hx; have : 1 ≤ y ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
        simpa using this
      · have : 1 ≤ x * y := by
          rcases lt_or_gt_of_ne (mul_ne_zero hx h) with h' | h'
          · omega
          · omega
        nlinarith [sq_nonneg (x - y)]
  · rw [abs_of_nonpos hxy]
    rcases h with h | h
    · by_cases hy : y = 0
      · subst hy; have : 1 ≤ x ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
        simpa using this
      · have : x * y ≤ -1 := by
          rcases lt_or_gt_of_ne (mul_ne_zero h hy) with h' | h'
          · omega
          · omega
        nlinarith [sq_nonneg (x + y)]
    · by_cases hx : x = 0
      · subst hx; have : 1 ≤ y ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
        simpa using this
      · have : x * y ≤ -1 := by
          rcases lt_or_gt_of_ne (mul_ne_zero hx h) with h' | h'
          · omega
          · omega
        nlinarith [sq_nonneg (x + y)]

/-- If `A > 0` and `-2A < 2Aq < 2A`, then `q = 0`. -/
lemma shift_eq_zero (A q : ℤ) (hA : 0 < A) (h1 : -(2 * A) < 2 * A * q) (h2 : 2 * A * q < 2 * A) :
    q = 0 := by
  rcases lt_trichotomy q 0 with h | h | h
  · nlinarith
  · exact h
  · nlinarith

/-- If `(A, B, C)` and its transform by `[[p, q], [r, s]] ∈ SL₂(ℤ)` are both reduced, then the
transform has first coefficient `A`, and `|p| ≤ 1`, `|r| ≤ 1`. -/
lemma key_first (A B C p q r s : ℤ) (hdet : p * s - q * r = 1) (hf : IsReducedForm A B C)
    (hf' : IsReducedForm (A * p ^ 2 + B * p * r + C * r ^ 2)
      (2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s) (A * q ^ 2 + B * q * s + C * s ^ 2)) :
    A * p ^ 2 + B * p * r + C * r ^ 2 = A ∧ -1 ≤ p ∧ p ≤ 1 ∧ -1 ≤ r ∧ r ≤ 1 := by
  have hA : 0 < A := ((isReducedForm_iff _ _ _).1 hf).1
  have hA' : 0 < A * p ^ 2 + B * p * r + C * r ^ 2 := ((isReducedForm_iff _ _ _).1 hf').1
  have hne : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hdet; simp at hdet
  have h1 := red_lower A B C p r hf
  have h2 := sq_sub_abs_ge_one p r hne
  have hge : A ≤ A * p ^ 2 + B * p * r + C * r ^ 2 := by nlinarith
  have hid : (A * p ^ 2 + B * p * r + C * r ^ 2) * s ^ 2 +
      (2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s) * s * (-r) +
      (A * q ^ 2 + B * q * s + C * s ^ 2) * r ^ 2 = A * (p * s - q * r) ^ 2 := by ring
  rw [hdet] at hid
  have h3 := red_lower _ _ _ s (-r) hf'
  have hne' : s ≠ 0 ∨ -r ≠ 0 := by
    by_contra h
    push Not at h
    have hs : s = 0 := h.1
    have hr : r = 0 := by simpa using h.2
    rw [hs, hr] at hdet; simp at hdet
  have h4 := sq_sub_abs_ge_one s (-r) hne'
  have hle : A * p ^ 2 + B * p * r + C * r ^ 2 ≤ A := by nlinarith
  have heq : A * p ^ 2 + B * p * r + C * r ^ 2 = A := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  have h5 : p ^ 2 - |p * r| + r ^ 2 ≤ 1 := by nlinarith
  have h6 : 2 * |p * r| ≤ p ^ 2 + r ^ 2 := by
    rcases abs_cases (p * r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg (p - r), sq_nonneg (p + r)]
  have h7 : p ^ 2 + r ^ 2 ≤ 2 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- If `(A, B, C)` and its transform by `[[p, q], [r, s]] ∈ SL₂(ℤ)` are both reduced, then the
transform is `(A, B, C)`, and `[[p, q], [r, s]]` is `±1`, or `±[[0, -1], [1, 0]]` with `A = C`,
`B = 0`, or one of `[[0, -1], [1, 1]]`, `[[-1, -1], [1, 0]]`, `[[0, 1], [-1, -1]]`,
`[[1, 1], [-1, 0]]` with `A = B = C`. -/
lemma key_int (A B C p q r s : ℤ) (hdet : p * s - q * r = 1) (hf : IsReducedForm A B C)
    (hf' : IsReducedForm (A * p ^ 2 + B * p * r + C * r ^ 2)
      (2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s) (A * q ^ 2 + B * q * s + C * s ^ 2)) :
    (A * p ^ 2 + B * p * r + C * r ^ 2 = A ∧
      2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s = B ∧
      A * q ^ 2 + B * q * s + C * s ^ 2 = C) ∧
    ((p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1) ∨ (p = -1 ∧ q = 0 ∧ r = 0 ∧ s = -1) ∨
      (A = C ∧ B = 0 ∧ ((p = 0 ∧ q = -1 ∧ r = 1 ∧ s = 0) ∨ (p = 0 ∧ q = 1 ∧ r = -1 ∧ s = 0))) ∨
      (A = B ∧ B = C ∧ ((p = 0 ∧ q = -1 ∧ r = 1 ∧ s = 1) ∨ (p = -1 ∧ q = -1 ∧ r = 1 ∧ s = 0) ∨
        (p = 0 ∧ q = 1 ∧ r = -1 ∧ s = -1) ∨ (p = 1 ∧ q = 1 ∧ r = -1 ∧ s = 0)))) := by
  obtain ⟨heq, hp1, hp2, hr1, hr2⟩ := key_first A B C p q r s hdet hf hf'
  have hf0 := (isReducedForm_iff _ _ _).1 hf
  have hf0' := (isReducedForm_iff _ _ _).1 hf'
  obtain ⟨hA, hBl, hBu, hAC, hbd⟩ := hf0
  obtain ⟨hA', hBl', hBu', hAC', hbd'⟩ := hf0'
  have hB1 : -A < B := by
    by_contra h
    have h1 : B = -A := by omega
    have := hbd (Or.inr (Or.inl h1))
    omega
  have hB1' : -A < 2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s := by
    by_contra h
    have h1 : 2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s =
        -(A * p ^ 2 + B * p * r + C * r ^ 2) := by
      rw [heq]; omega
    have := hbd' (Or.inr (Or.inl h1))
    omega
  have hp : p = -1 ∨ p = 0 ∨ p = 1 := by omega
  have hr : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
  · exfalso
    have e1 : B + C = 0 := by linarith
    have := hbd (Or.inr (Or.inl (by omega)))
    omega
  · have hs : s = -1 := by linarith
    subst hs
    have hq : q = 0 := by
      apply shift_eq_zero A q hA <;> nlinarith
    subst hq
    refine ⟨⟨by ring, by ring, by ring⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · have hs : s = -1 - q := by linarith
    subst hs
    have e1 : C = B := by linarith
    have e2 : A = B := by omega
    subst e1
    have hq : q = -1 := by
      rcases lt_trichotomy q (-1) with h | h | h
      · exfalso; nlinarith
      · exact h
      · exfalso; nlinarith
    subst hq
    refine ⟨⟨by ring, by nlinarith, by nlinarith⟩,
      Or.inr (Or.inr (Or.inr ⟨by omega, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, by norm_num⟩)⟩))⟩
  · have hq : q = 1 := by linarith
    subst hq
    have e1 : C = A := by linarith
    subst e1
    have hB0 : 0 ≤ B := hbd (Or.inr (Or.inr rfl))
    have hs : s = 0 ∨ s = -1 := by
      have : s ≤ -2 ∨ s = -1 ∨ s = 0 ∨ 1 ≤ s := by omega
      rcases this with h | h | h | h
      · exfalso; nlinarith
      · exact Or.inr h
      · exact Or.inl h
      · exfalso; nlinarith
    rcases hs with rfl | rfl
    · have := hbd' (Or.inr (Or.inr (by ring_nf)))
      have hB : B = 0 := by nlinarith
      subst hB
      refine ⟨⟨by ring, by ring, by ring⟩,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩))⟩
    · have hB : B = C := by nlinarith
      subst hB
      refine ⟨⟨by ring, by nlinarith, by nlinarith⟩,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩))⟩
  · exfalso; simp at hdet
  · have hq : q = -1 := by linarith
    subst hq
    have e1 : C = A := by linarith
    subst e1
    have hB0 : 0 ≤ B := hbd (Or.inr (Or.inr rfl))
    have hs : s = 0 ∨ s = 1 := by
      have : s ≤ -1 ∨ s = 0 ∨ s = 1 ∨ 2 ≤ s := by omega
      rcases this with h | h | h | h
      · exfalso; nlinarith
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; nlinarith
    rcases hs with rfl | rfl
    · have := hbd' (Or.inr (Or.inr (by ring_nf)))
      have hB : B = 0 := by nlinarith
      subst hB
      refine ⟨⟨by ring, by ring, by ring⟩,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩))⟩
    · have hB : B = C := by nlinarith
      subst hB
      refine ⟨⟨by ring, by nlinarith, by nlinarith⟩,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩))⟩
  · have hs : s = 1 - q := by linarith
    subst hs
    have e1 : C = B := by linarith
    have e2 : A = B := by omega
    subst e1
    have hq : q = 1 := by
      rcases lt_trichotomy q 1 with h | h | h
      · exfalso; nlinarith
      · exact h
      · exfalso; nlinarith
    subst hq
    refine ⟨⟨by ring, by nlinarith, by nlinarith⟩, Or.inr (Or.inr (Or.inr ⟨by omega, rfl,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by norm_num⟩))⟩))⟩
  · have hs : s = 1 := by linarith
    subst hs
    have hq : q = 0 := by
      apply shift_eq_zero A q hA <;> nlinarith
    subst hq
    refine ⟨⟨by ring, by ring, by ring⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exfalso
    have e1 : B + C = 0 := by linarith
    have := hbd (Or.inr (Or.inl (by omega)))
    omega

/-- Two integer `2 × 2` matrices with the same entries are equal. -/
lemma mat2_eq_of_entries {M N : Mat2} (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> simpa

/-- If `f` and `f ∘ γ` are both reduced, then `f ∘ γ = f`, and `γ` is `±1`, or `±[[0, -1], [1, 0]]`
with `A = C`, `B = 0`, or one of `[[0, -1], [1, 1]]`, `[[-1, -1], [1, 0]]`, `[[0, 1], [-1, -1]]`,
`[[1, 1], [-1, 0]]` with `A = B = C`. -/
lemma key_fAct (f : QF) (hf : IsReducedForm f.1 f.2.1 f.2.2)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hf' : IsReducedForm (fAct f γ).1 (fAct f γ).2.1 (fAct f γ).2.2) :
    fAct f γ = f ∧
    (γ.1 = !![1, 0; 0, 1] ∨ γ.1 = !![-1, 0; 0, -1] ∨
      (f.1 = f.2.2 ∧ f.2.1 = 0 ∧ (γ.1 = !![0, -1; 1, 0] ∨ γ.1 = !![0, 1; -1, 0])) ∨
      (f.1 = f.2.1 ∧ f.2.1 = f.2.2 ∧
        (γ.1 = !![0, -1; 1, 1] ∨ γ.1 = !![-1, -1; 1, 0] ∨ γ.1 = !![0, 1; -1, -1] ∨
          γ.1 = !![1, 1; -1, 0]))) := by
  obtain ⟨A, B, C⟩ := f
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hk := key_int A B C (γ.1 0 0) (γ.1 0 1) (γ.1 1 0) (γ.1 1 1) hdet hf hf'
  obtain ⟨⟨e1, e2, e3⟩, hcase⟩ := hk
  refine ⟨?_, ?_⟩
  · simp only [fAct, fval] at *
    ext <;> simp [e1, e2, e3]
  · rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨hAC, hB, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ |
      ⟨hAB, hBC, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · exact Or.inl (mat2_eq_of_entries (by simpa using h1) (by simpa using h2) (by simpa using h3)
        (by simpa using h4))
    · exact Or.inr (Or.inl (mat2_eq_of_entries (by simpa using h1) (by simpa using h2)
        (by simpa using h3) (by simpa using h4)))
    · exact Or.inr (Or.inr (Or.inl ⟨hAC, hB, Or.inl (mat2_eq_of_entries (by simpa using h1)
        (by simpa using h2) (by simpa using h3) (by simpa using h4))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hAC, hB, Or.inr (mat2_eq_of_entries (by simpa using h1)
        (by simpa using h2) (by simpa using h3) (by simpa using h4))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inl (mat2_eq_of_entries (by simpa using h1)
        (by simpa using h2) (by simpa using h3) (by simpa using h4))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inl (mat2_eq_of_entries
        (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inr (Or.inl (mat2_eq_of_entries
        (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4))))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inr (Or.inr (mat2_eq_of_entries
        (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4))))⟩))

end RamanujanPetersson
