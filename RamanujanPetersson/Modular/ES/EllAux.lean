module

public import RamanujanPetersson.Modular.ES.EllDict

/-!
# Elliptic matrices and reduced forms

Reduced forms of discriminant `t² - 4n` (`redForms (4n - t²)`) parametrise the `±`-conjugacy
classes of matrices of determinant `n` and trace `±t` with `t² < 4n`: every such matrix is
`±`-conjugate to `matOf t g` or `matOf t (negF g)` for a reduced `g`, and distinct reduced forms
give matrices that are not `±`-conjugate.

## Main definitions

* `redForms`: the reduced forms of discriminant `-N`.

## Main results

* `hurwitz_eq_sum`: `H(N) = ∑_{g ∈ redForms N} hurwitzWeight g`.
* `core_pos`: the case of a positive lower-left entry.
* `core_neg`: the case of a negative lower-left entry.
* `inj_pp`: `matOf t g` determines the reduced form `g` up to `±`-conjugacy.
* `no_pn`: for `t ≠ 0`, `matOf t g` and `matOf t (negF g')` are not `±`-conjugate.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- The reduced forms of discriminant `-N`, as in the definition of `hurwitz`. -/
def redForms (N : ℤ) : Finset QF :=
  (Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N).filter
    (fun x => IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = N)

/-- `H(N) = ∑_{g ∈ redForms N} hurwitzWeight g` for `N ≠ 0`. -/
lemma hurwitz_eq_sum (N : ℤ) (hN : N ≠ 0) :
    hurwitz N = ∑ x ∈ redForms N, hurwitzWeight x.1 x.2.1 x.2.2 := by
  unfold hurwitz redForms
  rw [ite_eq_right hN]

/-- For `N > 0`, `g ∈ redForms N` if and only if `g` is reduced with `4AC - B² = N`. -/
lemma mem_redForms (N : ℤ) (hN : 0 < N) (g : QF) :
    g ∈ redForms N ↔ IsReducedForm g.1 g.2.1 g.2.2 ∧ 4 * g.1 * g.2.2 - g.2.1 ^ 2 = N := by
  unfold redForms
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨A, B, C⟩ := g
    have hr := (isReducedForm_iff _ _ _).1 h.1
    obtain ⟨h0, h1, h2, h3, h4⟩ := hr
    have e := h.2
    simp only at h0 h1 h2 h3 h4 e
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ⟨?_, ?_⟩, ⟨by omega, ?_⟩⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

/-- If `4AC - B² = 4n - t²`, then `B ≡ t (mod 2)`. -/
lemma parity_of_disc (A B C t n : ℤ) (h : 4 * A * C - B ^ 2 = 4 * n - t ^ 2) :
    (t - B) % 2 = 0 := by
  have hab : (t - B) * (t + B) = 4 * (n - A * C) := by linear_combination h
  by_contra hodd
  have h1 : Odd (t - B) := by
    rw [Int.odd_iff]; omega
  have h2 : Odd (t + B) := by
    have : t + B = (t - B) + 2 * B := by ring
    rw [this]; exact h1.add_even (even_two_mul _)
  have h3 := h1.mul h2
  rw [hab] at h3
  exact (Int.not_even_iff_odd.2 h3) ⟨2 * (n - A * C), by ring⟩

/-- `formOf M` has discriminant `tr(M)² - 4 det M`. -/
lemma disc_formOf (M : Mat2) :
    (formOf M).2.1 ^ 2 - 4 * (formOf M).1 * (formOf M).2.2 = M.trace ^ 2 - 4 * M.det := by
  simp only [formOf, Matrix.trace_fin_two, Matrix.det_fin_two]; ring

/-- If `det M = n`, `tr M = t`, `t² < 4n` and the lower-left entry of `M` is positive, then `M` is
`±`-conjugate to `matOf t g` for some `g ∈ redForms (4n - t²)`. -/
lemma core_pos (n t : ℕ) (M : Mat2) (hdet : M.det = n) (htr : M.trace = t) (hpos : 0 < M 1 0)
    (hlt : (t : ℤ) ^ 2 < 4 * n) :
    ∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t g) M := by
  have hD : (formOf M).2.1 ^ 2 - 4 * (formOf M).1 * (formOf M).2.2 < 0 := by
    rw [disc_formOf, hdet, htr]; linarith
  obtain ⟨γ, hγ⟩ := exists_reduced _ (formOf M) rfl hpos hD
  set g := fAct (formOf M) γ with hg
  have hdisc : g.2.1 ^ 2 - 4 * g.1 * g.2.2 = (t : ℤ) ^ 2 - 4 * n := by
    rw [hg, disc_fAct, disc_formOf, hdet, htr]
  have hpar := parity_of_disc g.1 g.2.1 g.2.2 t n (by linarith)
  refine ⟨g, (mem_redForms _ (by linarith) g).2 ⟨hγ, by linarith⟩, ?_⟩
  set M' : Mat2 := (γ⁻¹ : SL2Z).1 * M * γ.1 with hM'
  have hf : formOf M' = g := formOf_conj γ M
  have htr' : M'.trace = t := by rw [hM', trace_conj, htr]
  have hM'eq : matOf t g = M' := by
    rw [← htr', ← hf, matOf_formOf]
  rw [hM'eq]
  exact PMConj_of_mul_eq γ (mul_eq_of_conj γ hM').symm

/-- If `det M = n`, `tr M = t`, `t² < 4n` and the lower-left entry of `M` is negative, then `M` is
`±`-conjugate to `matOf t (negF g)` for some `g ∈ redForms (4n - t²)`. -/
lemma core_neg (n t : ℕ) (M : Mat2) (hdet : M.det = n) (htr : M.trace = t) (hneg : M 1 0 < 0)
    (hlt : (t : ℤ) ^ 2 < 4 * n) :
    ∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t (negF g)) M := by
  have hpos : 0 < (negF (formOf M)).1 := by simp only [negF, formOf]; omega
  have hD : (negF (formOf M)).2.1 ^ 2 - 4 * (negF (formOf M)).1 * (negF (formOf M)).2.2 < 0 := by
    have := disc_formOf M
    simp only [negF] at hpos ⊢
    rw [hdet, htr] at this
    nlinarith
  obtain ⟨γ, hγ⟩ := exists_reduced _ (negF (formOf M)) rfl hpos hD
  set g := fAct (negF (formOf M)) γ with hg
  have hgneg : fAct (formOf M) γ = negF g := by
    rw [hg, fAct_neg]; simp [negF]
  have hdisc : g.2.1 ^ 2 - 4 * g.1 * g.2.2 = (t : ℤ) ^ 2 - 4 * n := by
    have := disc_fAct (negF (formOf M)) γ
    rw [← hg] at this
    rw [this]
    simp only [negF]
    have := disc_formOf M
    rw [hdet, htr] at this
    nlinarith
  have hpar := parity_of_disc g.1 g.2.1 g.2.2 t n (by linarith)
  refine ⟨g, (mem_redForms _ (by linarith) g).2 ⟨hγ, by linarith⟩, ?_⟩
  set M' : Mat2 := (γ⁻¹ : SL2Z).1 * M * γ.1 with hM'
  have hf : formOf M' = negF g := by rw [formOf_conj, hgneg]
  have htr' : M'.trace = t := by rw [hM', trace_conj, htr]
  have hM'eq : matOf t (negF g) = M' := by
    rw [← htr', ← hf, matOf_formOf]
  rw [hM'eq]
  exact PMConj_of_mul_eq γ (mul_eq_of_conj γ hM').symm

/-- `formOf (-X) = negF (formOf X)`. -/
lemma formOf_neg (X : Mat2) : formOf (-X) = negF (formOf X) := by
  simp only [formOf, negF, Matrix.neg_apply]
  refine Prod.ext rfl (Prod.ext (by ring) (by ring))

/-- The transform `g ∘ γ` of a reduced form `g` by `γ ∈ SL₂(ℤ)` has positive first coefficient. -/
lemma pos_of_act (g : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2) (γ : SL2Z) :
    0 < (fAct g γ).1 := by
  obtain ⟨A, B, C⟩ := g
  have hA := ((isReducedForm_iff _ _ _).1 hg).1
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hne : γ.1 0 0 ≠ 0 ∨ γ.1 1 0 ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hdet; simp at hdet
  have h1 := red_lower A B C (γ.1 0 0) (γ.1 1 0) hg
  have h2 := sq_sub_abs_ge_one _ _ hne
  simp only [fAct, fval] at h1 ⊢
  nlinarith

/-- A reduced form `g'` of the form `g ∘ γ`, `g` reduced, equals `g`. -/
lemma red_unique (g g' : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (hg' : IsReducedForm g'.1 g'.2.1 g'.2.2) (γ : SL2Z) (h : fAct g γ = g') : g' = g := by
  have := key_fAct g hg γ (by rw [h]; exact hg')
  rw [← h]; exact this.1

/-- For reduced `g, g'` with `B ≡ t (mod 2)`, if `matOf t g` and `matOf t g'` are `±`-conjugate,
then `g = g'`. -/
lemma inj_pp (t : ℤ) (g g' : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (hg' : IsReducedForm g'.1 g'.2.1 g'.2.2) (hp : (t - g.2.1) % 2 = 0) (hp' : (t - g'.2.1) % 2 = 0)
    (h : PMConj (matOf t g) (matOf t g')) : g = g' := by
  obtain ⟨γ, hγ | hγ⟩ := h
  · have := congrArg formOf hγ
    rw [formOf_matOf t g' hp', formOf_conj, formOf_matOf t g hp] at this
    exact (red_unique g g' hg hg' γ this.symm).symm
  · have := congrArg formOf hγ
    rw [formOf_matOf t g' hp', formOf_neg, formOf_conj, formOf_matOf t g hp] at this
    have h1 := pos_of_act g hg γ
    have h2 := ((isReducedForm_iff _ _ _).1 hg').1
    rw [this] at h2
    simp only [negF] at h2
    omega

/-- For reduced `g, g'` with `B ≡ t (mod 2)`, if `matOf t (negF g)` and `matOf t (negF g')` are
`±`-conjugate, then `g = g'`. -/
lemma inj_nn (t : ℤ) (g g' : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (hg' : IsReducedForm g'.1 g'.2.1 g'.2.2) (hp : (t - g.2.1) % 2 = 0) (hp' : (t - g'.2.1) % 2 = 0)
    (h : PMConj (matOf t (negF g)) (matOf t (negF g'))) : g = g' := by
  have hp1 : (t - (negF g).2.1) % 2 = 0 := by simp only [negF]; omega
  have hp1' : (t - (negF g').2.1) % 2 = 0 := by simp only [negF]; omega
  obtain ⟨γ, hγ | hγ⟩ := h
  · have := congrArg formOf hγ
    rw [formOf_matOf t _ hp1', formOf_conj, formOf_matOf t _ hp1, fAct_neg] at this
    have h2 : g' = fAct g γ := by
      have := congrArg negF this
      simpa [negF] using this
    exact (red_unique g g' hg hg' γ h2.symm).symm
  · have := congrArg formOf hγ
    rw [formOf_matOf t _ hp1', formOf_neg, formOf_conj, formOf_matOf t _ hp1, fAct_neg] at this
    have h1 := pos_of_act g hg γ
    have h2 := ((isReducedForm_iff _ _ _).1 hg').1
    have h3 := congrArg Prod.fst this
    simp only [negF] at h3
    omega

/-- For `t ≠ 0` and reduced `g, g'` with `B ≡ t (mod 2)`, the matrices `matOf t g` and
`matOf t (negF g')` are not `±`-conjugate. -/
lemma no_pn (t : ℤ) (ht : t ≠ 0) (g g' : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (hg' : IsReducedForm g'.1 g'.2.1 g'.2.2) (hp : (t - g.2.1) % 2 = 0) (hp' : (t - g'.2.1) % 2 = 0)
    (h : PMConj (matOf t g) (matOf t (negF g'))) : False := by
  have hp1' : (t - (negF g').2.1) % 2 = 0 := by simp only [negF]; omega
  obtain ⟨γ, hγ | hγ⟩ := h
  · have := congrArg formOf hγ
    rw [formOf_matOf t _ hp1', formOf_conj, formOf_matOf t g hp] at this
    have h1 := pos_of_act g hg γ
    have h2 := ((isReducedForm_iff _ _ _).1 hg').1
    have h3 := congrArg Prod.fst this
    simp only [negF] at h3
    omega
  · have := congrArg Matrix.trace hγ
    rw [trace_matOf t _ hp1', Matrix.trace_neg, trace_conj, trace_matOf t g hp] at this
    omega

end RamanujanPetersson
