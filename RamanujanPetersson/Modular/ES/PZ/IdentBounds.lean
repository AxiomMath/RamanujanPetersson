module

public import RamanujanPetersson.Modular.ES.PZ.Region

/-!
# Support and bound lemmas for the Popa–Zagier coefficient functions

On the support of each coefficient function the entries of `M = [[a, b], [c, d]]` satisfy the
inequalities of its region; at determinant `n ≥ 1` these force `|a|, |b|, |c|, |d| ≤ n`
(Popa–Zagier, Lemma 5(a)).

## Main results

* `pzFun_bound'`: if `det M = n ≥ 1` and `pzFun M ≠ 0`, every entry of `M` has absolute value at
  most `n`; likewise `pzE_bound'`, `pzH_bound'`, `pzX_bound'`, `pzY_bound'`, `pzZ_bound'`.
* `pzFun_normalized'`: if `pzFun M ≠ 0` then `c > 0`, or `c = 0` and `a > 0`.
* `pzE_ne_zero'`: `E` is supported on elliptic matrices with `c > 0`.
* `pzH_ne_zero'`: `H` is supported on `[[a, b], [0, d]]` with `a > 0` and `0 ≤ b ≤ d - a`.
-/

@[expose] public section

namespace RamanujanPetersson

section ints

/-- If `ad - bc = n ≥ 1`, `0 ≤ c < a` and `a - d ≤ -b ≤ c` (the region of `T₁`), then
`|a|, |b|, |c|, |d| ≤ n`. -/
lemma bT1 {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : 0 ≤ c) (h2 : c < a) (h3 : a - d ≤ -b) (h4 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have hd : 0 < d := by omega
  have e0 : 0 ≤ (d - a - b) * c := mul_nonneg (by omega) h1
  have key : d * (a - c) + a * c ≤ n := by nlinarith
  have e1 : d ≤ d * (a - c) := by nlinarith
  have e2 : a ≤ n := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- If `ad - bc = n ≥ 1`, `b < d ≤ 0` and `-b ≤ a - d ≤ c` (the region of `T₂`), then
`|a|, |b|, |c|, |d| ≤ n`. -/
lemma bT2 {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : b < d) (h2 : d ≤ 0) (h3 : -b ≤ a - d) (h4 : a - d ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have ha : 0 < a := by omega
  have hc : 0 < c := by omega
  have hb : 0 < -b := by omega
  have e1 : a ≤ n := by nlinarith
  have e2 : -b ≤ n := by nlinarith
  have e3 : c ≤ n := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- If `ad - bc = n ≥ 1`, `a ≤ 0 < c` and `0 ≤ a - d ≤ c ≤ -b` (the region of `T₃`), then
`|a|, |b|, |c|, |d| ≤ n`. -/
lemma bT3 {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : a ≤ 0) (h2 : 0 < c) (h3 : 0 ≤ a - d) (h4 : a - d ≤ c) (h5 : c ≤ -b) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have e1 : 0 ≤ a * d := by nlinarith
  have e2 : c ≤ (-b) * c := by nlinarith
  have e3 : -b ≤ n := by nlinarith
  have e4 : -a ≤ -a * -a := by nlinarith
  have e5 : -d ≤ n := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- If `ad - bc = n ≥ 1`, `d ≤ 0 < -b` and `0 ≤ a - d ≤ -b ≤ c` (the region of `T₄`), then
`|a|, |b|, |c|, |d| ≤ n`. -/
lemma bT4 {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : d ≤ 0) (h2 : 0 < -b) (h3 : 0 ≤ a - d) (h4 : a - d ≤ -b) (h5 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  obtain ⟨e, he⟩ : ∃ e, e = -d := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -b := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by omega
  have key : β * β - e * β + e * e ≤ n := by
    have : e * (β - (a - d)) ≥ 0 := mul_nonneg e0 (by omega)
    have : β * (c - β) ≥ 0 := mul_nonneg (by omega) (by omega)
    nlinarith
  have hβn : β ≤ n := by
    rcases Nat.eq_zero_or_pos e.toNat with h | h
    · have : e = 0 := by omega
      subst this; nlinarith
    · nlinarith [sq_nonneg (e - β)]
  have hen : e ≤ n := by nlinarith [sq_nonneg (e - β)]
  have key2 : β * c - e * β + e * e ≤ n := by
    have : e * (β - (a - d)) ≥ 0 := mul_nonneg e0 (by omega)
    nlinarith
  have hcn : c ≤ n := by
    rcases le_total e c with h | h
    · have : β * (c - e) ≥ c - e := by nlinarith
      nlinarith [mul_nonneg e0 (show 0 ≤ e - 1 + 1 by omega)]
    · rcases eq_or_lt_of_le h with h' | h'
      · nlinarith
      · nlinarith [mul_nonneg e0 (show 0 ≤ e - β - 1 by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega

/-- If `ad - bc = n ≥ 1`, `c = 0 < a` and `a - d ≤ -b ≤ c` (the region of `H`), then
`|a|, |b|, |c|, |d| ≤ n`. -/
lemma bH {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : c = 0) (h2 : 0 < a) (h3 : a - d ≤ -b) (h4 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  subst h1
  have hd : 0 < d := by
    by_contra h; push Not at h; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- If `ad - bc = n ≥ 1`, `b < 0 < d`, `0 ≤ a - d` and `-b ≤ c` (the region of `X`), then
`|a|, |b|, |c|, |d| ≤ n`. -/
lemma bX {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : b < 0) (h2 : 0 < d) (h3 : 0 ≤ a - d) (h4 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have e1 : 1 ≤ a * d := by nlinarith
  have e2 : 1 ≤ (-b) * c := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- If `ad - bc = n ≥ 1`, `0 < c < a` and `a - d ≤ -b ≤ c` (the region of `Y`), then
`|a|, |b|, |c|, |d| ≤ n`. -/
lemma bY {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : 0 < c) (h2 : c < a) (h3 : a - d ≤ -b) (h4 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- If `ad - bc = n ≥ 1`, `0 < a`, `0 < c` and `a - d ≤ c ≤ -b` (the region of `Z`), then
`|a|, |b|, |c|, |d| ≤ n`. -/
lemma bZ {a b c d n : ℤ} (_hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : 0 < a) (h2 : 0 < c) (h3 : a - d ≤ c) (h4 : c ≤ -b) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have key : a * a - a * c + c * c ≤ n := by
    have : a * (c - (a - d)) ≥ 0 := mul_nonneg h1.le (by omega)
    have : c * (-b - c) ≥ 0 := mul_nonneg h2.le (by omega)
    nlinarith
  have h5 : a ≤ n := by nlinarith [sq_nonneg (a - c), mul_nonneg h1.le (show 0 ≤ c - 1 by omega)]
  have h6 : c ≤ n := by nlinarith [sq_nonneg (a - c), mul_nonneg h2.le (show 0 ≤ a - 1 by omega)]
  have h7 : -b ≤ n := by
    have : (-b - c) * (c - 1) ≥ 0 := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (a - c), mul_nonneg h2.le (show 0 ≤ a - 1 by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor
  all_goals first | omega | skip
  nlinarith

/-- If `ad - bc = n ≥ 1`, `b < 0 < c`, `0 ≤ a - d ≤ -b` and `a - d ≤ c` (the region of `E`), then
`|a|, |b|, |c|, |d| ≤ n`. -/
lemma bE {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : b < 0) (h2 : 0 < c) (h3 : 0 ≤ a - d) (h4 : a - d ≤ -b) (h5 : a - d ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  obtain ⟨t, ht⟩ : ∃ t, t = a - d := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -b := ⟨_, rfl⟩
  have hβ1 : 1 ≤ β := by omega
  have hq : 4 * (d * a) + t * t ≥ 0 := by nlinarith [sq_nonneg (d + a)]
  have htt : t * t ≤ β * c := by nlinarith [mul_nonneg h3 (show 0 ≤ β - t by omega)]
  have hsmall : (c = 1 ∨ β = 1) → 0 ≤ d * a := by
    intro h
    have : t ≤ 1 := by rcases h with h | h <;> omega
    have : t = 0 ∨ t = 1 := by omega
    rcases this with h | h
    · nlinarith [sq_nonneg d, show a = d by omega]
    · have : a = d + 1 := by omega
      subst this; nlinarith [sq_nonneg d, mul_self_nonneg (d+1), sq_nonneg (2*d+1)]
  have hβn : β ≤ n := by
    by_cases hc : c = 1
    · have := hsmall (Or.inl hc); subst hc; nlinarith
    · have : 2 ≤ c := by omega
      nlinarith
  have hcn : c ≤ n := by
    by_cases hb : β = 1
    · have := hsmall (Or.inr hb); subst hb; nlinarith
    · have : 2 ≤ β := by omega
      nlinarith
  have htn : t ≤ n := by omega
  have hP : 1 ≤ β * c := by nlinarith
  have hAD : a ≤ n ∧ -a ≤ n ∧ d ≤ n ∧ -d ≤ n := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 d with hd | hd
    all_goals first
      | omega
      | (refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega

end ints

section mats

/-- If `det M = n ≥ 1` and `H` bounds the absolute values of the four entries of `M` by every
`n' ≥ 1` equal to `M 0 0 * M 1 1 - M 0 1 * M 1 0`, then `|M i j| ≤ n` for all `i`, `j`. -/
lemma abs_of_four {n : ℕ} {M : Mat2} (hM : M.det = n)
    (H : ∀ {n' : ℤ}, 1 ≤ n' → M 0 0 * M 1 1 - M 0 1 * M 1 0 = n' →
      |M 0 0| ≤ n' ∧ |M 0 1| ≤ n' ∧ |M 1 0| ≤ n' ∧ |M 1 1| ≤ n') (hn : 1 ≤ n) (i j : Fin 2) :
    |M i j| ≤ n := by
  rw [Matrix.det_fin_two] at hM
  obtain ⟨h1, h2, h3, h4⟩ := H (n' := n) (by exact_mod_cast hn) hM
  fin_cases i <;> fin_cases j <;> simpa using ‹_›

/-- If `pzT1 M ≠ 0` then `M = [[a, b], [c, d]]` satisfies `0 ≤ c < a` and `a - d ≤ -b ≤ c`. -/
lemma pzT1_cond {M : Mat2} (h : pzT1 M ≠ 0) :
    0 ≤ M 1 0 ∧ M 1 0 < M 0 0 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzT1, ite_eq_right hc])

/-- If `pzT2 M ≠ 0` then `M = [[a, b], [c, d]]` satisfies `b < d ≤ 0` and `-b ≤ a - d ≤ c`. -/
lemma pzT2_cond {M : Mat2} (h : pzT2 M ≠ 0) :
    M 0 1 < M 1 1 ∧ M 1 1 ≤ 0 ∧ -M 0 1 ≤ M 0 0 - M 1 1 ∧ M 0 0 - M 1 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzT2, ite_eq_right hc])

/-- If `pzT3 M ≠ 0` then `M = [[a, b], [c, d]]` satisfies `a ≤ 0 < c` and `0 ≤ a - d ≤ c ≤ -b`. -/
lemma pzT3_cond {M : Mat2} (h : pzT3 M ≠ 0) :
    M 0 0 ≤ 0 ∧ 0 < M 1 0 ∧ 0 ≤ M 0 0 - M 1 1 ∧ M 0 0 - M 1 1 ≤ M 1 0 ∧ M 1 0 ≤ -M 0 1 := by
  by_contra hc; exact h (by simp only [pzT3, ite_eq_right hc])

/-- If `pzT4 M ≠ 0` then `M = [[a, b], [c, d]]` satisfies `d ≤ 0 < -b` and `0 ≤ a - d ≤ -b ≤ c`. -/
lemma pzT4_cond {M : Mat2} (h : pzT4 M ≠ 0) :
    M 1 1 ≤ 0 ∧ 0 < -M 0 1 ∧ 0 ≤ M 0 0 - M 1 1 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzT4, ite_eq_right hc])

/-- If `pzE M ≠ 0` then `M = [[a, b], [c, d]]` satisfies `b < 0 < c`, `0 ≤ a - d ≤ -b` and
`a - d ≤ c`. -/
lemma pzE_cond {M : Mat2} (h : pzE M ≠ 0) :
    M 0 1 < 0 ∧ 0 < M 1 0 ∧ 0 ≤ M 0 0 - M 1 1 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧
      M 0 0 - M 1 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzE, ite_eq_right hc])

/-- If `pzH M ≠ 0` then `M = [[a, b], [c, d]]` satisfies `c = 0 < a` and `a - d ≤ -b ≤ c`. -/
lemma pzH_cond {M : Mat2} (h : pzH M ≠ 0) :
    M 1 0 = 0 ∧ 0 < M 0 0 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzH, ite_eq_right hc])

/-- If `pzX M ≠ 0` then `M = [[a, b], [c, d]]` satisfies `b < 0 < d`, `0 ≤ a - d` and `-b ≤ c`. -/
lemma pzX_cond {M : Mat2} (h : pzX M ≠ 0) :
    M 0 1 < 0 ∧ 0 < M 1 1 ∧ 0 ≤ M 0 0 - M 1 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzX, ite_eq_right hc])

/-- If `pzY M ≠ 0` then `M = [[a, b], [c, d]]` satisfies `0 < c < a` and `a - d ≤ -b ≤ c`. -/
lemma pzY_cond {M : Mat2} (h : pzY M ≠ 0) :
    0 < M 1 0 ∧ M 1 0 < M 0 0 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzY, ite_eq_right hc])

/-- If `pzZ M ≠ 0` then `M = [[a, b], [c, d]]` satisfies `0 < a`, `0 < c` and `a - d ≤ c ≤ -b`. -/
lemma pzZ_cond {M : Mat2} (h : pzZ M ≠ 0) :
    0 < M 0 0 ∧ 0 < M 1 0 ∧ M 0 0 - M 1 1 ≤ M 1 0 ∧ M 1 0 ≤ -M 0 1 := by
  by_contra hc; exact h (by simp only [pzZ, ite_eq_right hc])

/-- If `pzFun M ≠ 0` then one of `pzT1 M`, `pzT2 M`, `pzT3 M`, `pzT4 M` is nonzero. -/
lemma pzFun_cases {M : Mat2} (h : pzFun M ≠ 0) :
    pzT1 M ≠ 0 ∨ pzT2 M ≠ 0 ∨ pzT3 M ≠ 0 ∨ pzT4 M ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  exact h (by simp [pzFun, h1, h2, h3, h4])

end mats

/-- If `pzFun M ≠ 0` then `M = [[a, b], [c, d]]` has `c > 0`, or `c = 0` and `a > 0`. -/
theorem pzFun_normalized' {M : Mat2} (h : pzFun M ≠ 0) :
    0 < M 1 0 ∨ (M 1 0 = 0 ∧ 0 < M 0 0) := by
  rcases pzFun_cases h with h | h | h | h
  · obtain ⟨h1, h2, -, -⟩ := pzT1_cond h; omega
  · obtain ⟨h1, h2, h3, h4⟩ := pzT2_cond h; omega
  · obtain ⟨h1, h2, -, -, -⟩ := pzT3_cond h; omega
  · obtain ⟨h1, h2, h3, h4, h5⟩ := pzT4_cond h; omega

/-- If `det M = n ≥ 1` and `pzFun M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzFun_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzFun M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  rcases pzFun_cases h with h | h | h | h
  · obtain ⟨h1, h2, h3, h4⟩ := pzT1_cond h; exact bT1 hn' hd h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := pzT2_cond h; exact bT2 hn' hd h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4, h5⟩ := pzT3_cond h; exact bT3 hn' hd h1 h2 h3 h4 h5
  · obtain ⟨h1, h2, h3, h4, h5⟩ := pzT4_cond h; exact bT4 hn' hd h1 h2 h3 h4 h5

/-- If `det M = n ≥ 1` and `pzE M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzE_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzE M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := pzE_cond h; exact bE hn' hd h1 h2 h3 h4 h5

/-- If `det M = n ≥ 1` and `pzH M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzH_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzH M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4⟩ := pzH_cond h; exact bH hn' hd h1 h2 h3 h4

/-- If `det M = n ≥ 1` and `pzX M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzX_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzX M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4⟩ := pzX_cond h; exact bX hn' hd h1 h2 h3 h4

/-- If `det M = n ≥ 1` and `pzY M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzY_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzY M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4⟩ := pzY_cond h; exact bY hn' hd h1 h2 h3 h4

/-- If `det M = n ≥ 1` and `pzZ M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzZ_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzZ M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4⟩ := pzZ_cond h; exact bZ hn' hd h1 h2 h3 h4

/-- `E` is supported on elliptic matrices with `c > 0`: if `pzE M ≠ 0` then `(tr M)² < 4 det M` and
`0 < M 1 0`. -/
theorem pzE_ne_zero' {M : Mat2} (h : pzE M ≠ 0) : M.trace ^ 2 < 4 * M.det ∧ 0 < M 1 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pzE_cond h
  refine ⟨?_, h2⟩
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  nlinarith [mul_nonneg h3 (show 0 ≤ -M 0 1 - (M 0 0 - M 1 1) by omega),
    mul_nonneg (show 0 ≤ M 1 0 - (M 0 0 - M 1 1) by omega) (show 0 ≤ -M 0 1 by omega),
    mul_pos (show 0 < -M 0 1 by omega) h2]

/-- `H` is supported on `[[a, b], [0, d]]` with `a > 0` and `0 ≤ b ≤ d - a`. -/
theorem pzH_ne_zero' {M : Mat2} (h : pzH M ≠ 0) :
    M 1 0 = 0 ∧ 0 < M 0 0 ∧ 0 ≤ M 0 1 ∧ M 0 1 ≤ M 1 1 - M 0 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := pzH_cond h
  refine ⟨h1, h2, by omega, by omega⟩

/-- `pzH` takes the value `1/6` at a positive scalar matrix `[[a, 0], [0, a]]`. -/
theorem pzH_scalar' (a : ℤ) (ha : 0 < a) : pzH !![a, 0; 0, a] = 1 / 6 := by
  simp [pzH, wt2, ha]

end RamanujanPetersson
