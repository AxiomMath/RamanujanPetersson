module

public import RamanujanPetersson.Modular.ES.ClassGlue

/-!
# Representatives of the split hyperbolic classes

For `m < l`, a matrix of determinant `lm` and trace `l + m` is `SL₂(ℤ)`-conjugate to an upper
triangular `[[l, b], [0, m]]` with `0 ≤ b < l - m`; distinct such `b` give non-conjugate matrices,
and each has Popa–Zagier weight `1`.

## Main definitions

* `hypRep`: the upper triangular matrix `[[l, b], [0, m]]`.
* `unipT`: the unipotent `[[1, k], [0, 1]]`.

## Main results

* `exists_conj_rep`: the conjugation to `[[l, b], [0, m]]` with `0 ≤ b < l - m`.
* `hypRep_inj`: distinct `b` give non-conjugate matrices.
* `pzWeight_hypRep`: `pzWeight [[l, b], [0, m]] = 1`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- The upper triangular representative `[[l, b], [0, m]]`. -/
def hypRep (l m b : ℤ) : Mat2 := !![l, b; 0, m]

/-- If `M γ = γ N` for some `γ ∈ SL₂(ℤ)`, then `PMConj N M`. -/
lemma PMConj_of_mul_eq {M N : Mat2} (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : M * γ.1 = γ.1 * N) : PMConj N M := by
  refine ⟨γ⁻¹, Or.inl ?_⟩
  simp only [inv_inv]
  rw [← h, Matrix.mul_assoc, sl_mul_inv, Matrix.mul_one]

/-- If `N = γ⁻¹ M γ`, then `γ N = M γ`. -/
lemma mul_eq_of_conj {M N : Mat2} (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : N = (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) :
    γ.1 * N = M * γ.1 := by
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sl_mul_inv, Matrix.one_mul]

/-- `tr (γ⁻¹ M γ) = tr M` for `γ ∈ SL₂(ℤ)`. -/
lemma trace_conj' (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Mat2) :
    ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl_mul_inv, Matrix.one_mul]

/-- A coprime pair `(p, r)` is the first column of some `γ ∈ SL₂(ℤ)`. -/
lemma exists_sl_col (p r : ℤ) (h : IsCoprime p r) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ.1 0 0 = p ∧ γ.1 1 0 = r := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨⟨!![p, -b; r, a], ?_⟩, by simp, by simp⟩
  rw [Matrix.det_fin_two_of]; linarith

/-- A nonzero integer matrix `A` with `det A = 0` kills a primitive vector `(p, r)`. -/
lemma exists_prim_vec {A : Mat2} (hA : A ≠ 0) (hdet : A.det = 0) :
    ∃ p r : ℤ, IsCoprime p r ∧ A 0 0 * p + A 0 1 * r = 0 ∧ A 1 0 * p + A 1 1 * r = 0 := by
  rw [Matrix.det_fin_two] at hdet
  have key : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → A 0 0 * x + A 0 1 * y = 0 → A 1 0 * x + A 1 1 * y = 0 →
      ∃ p r : ℤ, IsCoprime p r ∧ A 0 0 * p + A 0 1 * r = 0 ∧ A 1 0 * p + A 1 1 * r = 0 := by
    intro x y hxy h1 h2
    have hg : 0 < Int.gcd x y := by
      rw [Int.gcd_pos_iff]; exact hxy
    obtain ⟨g, p, r, hg0, hpr, hx, hy⟩ := Int.exists_gcd_one' hg
    refine ⟨p, r, Int.isCoprime_iff_gcd_eq_one.2 hpr, ?_, ?_⟩
    · subst hx hy
      have : (A 0 0 * p + A 0 1 * r) * g = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast hg0.ne')
    · subst hx hy
      have : (A 1 0 * p + A 1 1 * r) * g = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast hg0.ne')
  by_cases h1 : A 0 1 ≠ 0 ∨ A 0 0 ≠ 0
  · exact key (A 0 1) (-A 0 0) (by rcases h1 with h | h <;> simp [h]) (by ring)
      (by linarith)
  · push Not at h1
    by_cases h2 : A 1 1 ≠ 0 ∨ A 1 0 ≠ 0
    · exact key (A 1 1) (-A 1 0) (by rcases h2 with h | h <;> simp [h])
        (by rw [h1.1, h1.2] at hdet ⊢; nlinarith [hdet]) (by ring)
    · push Not at h2
      exact absurd (by ext i j; fin_cases i <;> fin_cases j <;> simp [h1.1, h1.2, h2.1, h2.2]) hA

/-- If `m < l`, `det M = lm` and `tr M = l + m`, then `M γ = γ [[l, b], [0, m]]` for some
`γ ∈ SL₂(ℤ)` and `b ∈ ℤ`. -/
lemma exists_conj_upper (l m : ℤ) (hlm : m < l) (M : Mat2) (hdet : M.det = l * m)
    (htr : M.trace = l + m) :
    ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (b : ℤ), M * γ.1 = γ.1 * hypRep l m b := by
  have htr0 := htr
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  set A : Mat2 := !![M 0 0 - l, M 0 1; M 1 0, M 1 1 - l] with hA
  have hAdet : A.det = 0 := by
    rw [hA, Matrix.det_fin_two_of]; linear_combination hdet - l * htr
  have hA0 : A ≠ 0 := by
    intro h
    have h1 : A 0 0 = 0 := by rw [h]; rfl
    have h2 : A 1 1 = 0 := by rw [h]; rfl
    simp [hA] at h1 h2
    omega
  obtain ⟨p, r, hpr, e1, e2⟩ := exists_prim_vec hA0 hAdet
  simp only [hA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at e1 e2
  obtain ⟨γ, hp, hr⟩ := exists_sl_col p r hpr
  have hdetγ : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  set N : Mat2 := (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1 with hN
  have hNγ : γ.1 * N = M * γ.1 := mul_eq_of_conj γ hN
  have hN10 : N 1 0 = 0 := by
    rw [hN, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      hp, hr]
    linear_combination (-r) * e1 + p * e2
  have hN00 : N 0 0 = l := by
    rw [hN, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      hp, hr]
    rw [hp, hr] at hdetγ
    linear_combination (γ.1 1 1) * e1 - (γ.1 0 1) * e2 + l * hdetγ
  have hNtr : N.trace = l + m := by rw [hN, trace_conj']; exact htr0
  rw [Matrix.trace_fin_two] at hNtr
  refine ⟨γ, N 0 1, ?_⟩
  have : N = hypRep l m (N 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hypRep, hN10, hN00]
    omega
  rw [← this, hNγ]

/-- The unipotent `[[1, k], [0, 1]]`. -/
def unipT (k : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- If `m < l`, `det M = lm` and `tr M = l + m`, then `M γ = γ [[l, b], [0, m]]` for some
`γ ∈ SL₂(ℤ)` and `0 ≤ b < l - m`. -/
lemma exists_conj_rep (l m : ℤ) (hlm : m < l) (M : Mat2) (hdet : M.det = l * m)
    (htr : M.trace = l + m) :
    ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (b : ℤ), 0 ≤ b ∧ b < l - m ∧
      M * γ.1 = γ.1 * hypRep l m b := by
  obtain ⟨γ, b, h⟩ := exists_conj_upper l m hlm M hdet htr
  have hu : 0 < l - m := by omega
  refine ⟨γ * unipT (-(b / (l - m))), b % (l - m), Int.emod_nonneg _ hu.ne',
    Int.emod_lt_of_pos _ hu, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hypRep, unipT, Matrix.mul_apply, Fin.sum_univ_two,
    Int.emod_def]
  ring

/-- For `m < l` and `0 ≤ b, b' < l - m`, if `[[l, b], [0, m]] γ = γ [[l, b'], [0, m]]` for some
`γ ∈ SL₂(ℤ)`, then `b = b'`. -/
lemma hypRep_inj (l m b b' : ℤ) (hlm : m < l) (hb : 0 ≤ b) (hb2 : b < l - m) (hb' : 0 ≤ b')
    (hb2' : b' < l - m) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : hypRep l m b * γ.1 = γ.1 * hypRep l m b') : b = b' := by
  have e00 := congrFun (congrFun h 0) 0
  have e10 := congrFun (congrFun h 1) 0
  have e01 := congrFun (congrFun h 0) 1
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  simp only [hypRep, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one, mul_zero,
    add_zero, zero_mul, zero_add] at e00 e10 e01
  have hr : γ.1 1 0 = 0 := by
    have : (l - m) * γ.1 1 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by omega)
  rw [hr] at hdet
  have hps : γ.1 0 0 * γ.1 1 1 = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hps with hp | hp
  · rw [hp] at hps e01
    have hs : γ.1 1 1 = 1 := by linarith
    rw [hs] at e01
    rcases lt_trichotomy (γ.1 0 1) 0 with h1 | h1 | h1
    · nlinarith
    · rw [h1] at e01; linarith
    · nlinarith
  · rw [hp] at hps e01
    have hs : γ.1 1 1 = -1 := by linarith
    rw [hs] at e01
    rcases lt_trichotomy (γ.1 0 1) 0 with h1 | h1 | h1
    · nlinarith
    · rw [h1] at e01; linarith
    · nlinarith

/-- `PMConj M N` implies `PMConj M (-N)`. -/
lemma PMConj.neg_right {M N : Mat2} (h : PMConj M N) : PMConj M (-N) := by
  obtain ⟨γ, h | h⟩ := h
  · exact ⟨γ, Or.inr (by rw [h])⟩
  · exact ⟨γ, Or.inl (by rw [h, neg_neg])⟩

/-- `pzWeight [[l, b], [0, m]] = 1` for `m < l`. -/
lemma pzWeight_hypRep (l m b : ℤ) (hlm : m < l) : pzWeight (hypRep l m b) = 1 := by
  have h1 : ¬ (hypRep l m b 0 1 = 0 ∧ hypRep l m b 1 0 = 0 ∧
      hypRep l m b 0 0 = hypRep l m b 1 1) := by
    simp [hypRep]; omega
  have hD : (hypRep l m b).trace ^ 2 - 4 * (hypRep l m b).det = (l - m) ^ 2 := by
    simp [hypRep, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
  have h2 : ¬ ((hypRep l m b).trace ^ 2 - 4 * (hypRep l m b).det < 0) := by
    rw [hD]; exact not_lt.2 (by positivity)
  have h3 : 0 < (hypRep l m b).trace ^ 2 - 4 * (hypRep l m b).det ∧
      IsSquare ((hypRep l m b).trace ^ 2 - 4 * (hypRep l m b).det) := by
    rw [hD]; exact ⟨by nlinarith, ⟨l - m, by ring⟩⟩
  simp only [pzWeight]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

end RamanujanPetersson
