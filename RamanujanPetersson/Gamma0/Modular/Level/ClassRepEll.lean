module

public import RamanujanPetersson.Modular.ES.EllTotal

/-!
# Explicit representatives of the elliptic `±`-classes

For `t² < 4n`, let `g = [a, b, c]` run over the reduced positive definite forms with
`4ac - b² = 4n - t²` (`redForms (4n - t²)`). The matrices `matOf t g` and, for `t ≠ 0`, the
matrices `matOf t (negF g)` of the negative definite forms `negF g = [-a, -b, -c]` form a system of
representatives of the `±SL₂(ℤ)`-conjugacy classes (`PMConj`) of integer matrices of determinant
`n` and trace `±t`. Each of them has Popa–Zagier weight `pzWeight` equal to `-hurwitzWeight a b c`.

## Main definitions

* `ellR n t`: the matrices `matOf t g` and, for `t ≠ 0`, `matOf t (negF g)`, for
  `g ∈ redForms (4n - t²)`.

## Main results

* `ellR_spec`: for `t² < 4n`, `ellR n t` is a system of representatives of the `PMConj`-classes of
  integer matrices of determinant `n` and `|trace| = t`.
* `ellR_sum`: for `t² < 4n`, the sum of `pzWeight r * Φ r` over `r ∈ ellR n t` is
  `-∑ hurwitzWeight a b c * (Φ (matOf t g) + Φ (matOf t (negF g)))` over
  `g = [a, b, c] ∈ redForms (4n - t²)`, the `negF` term only for `t ≠ 0`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- The matrices `matOf t g` and, if `t ≠ 0`, `matOf t (negF g)`, for `g ∈ redForms (4n - t²)`. For
`t² < 4n` they represent the `PMConj`-classes of determinant `n` and trace `±t` (`ellR_spec`). -/
def ellR (n t : ℕ) : Finset Mat2 :=
  if t = 0 then (redForms (4 * n - (t : ℤ) ^ 2)).image (matOf t)
  else (redForms (4 * n - (t : ℤ) ^ 2)).image (matOf t) ∪
    (redForms (4 * n - (t : ℤ) ^ 2)).image (fun g => matOf t (negF g))

/-- For `t² < 4n`, every `g = [a, b, c] ∈ redForms (4n - t²)` is reduced, with `b² - 4ac < 0`,
`4ac - b² = 4n - t²` and `t ≡ b (mod 2)`. -/
lemma ell_hfacts (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), IsReducedForm g.1 g.2.1 g.2.2 ∧
      g.2.1 ^ 2 - 4 * g.1 * g.2.2 < 0 ∧ 4 * g.1 * g.2.2 - g.2.1 ^ 2 = 4 * n - t ^ 2 ∧
      (t - g.2.1) % 2 = 0 := by
  intro g hg
  rw [mem_redForms _ (by omega)] at hg
  exact ⟨hg.1, by linarith [hg.2], hg.2, parity_of_disc _ _ _ t n hg.2⟩

/-- For `t² < 4n` and `g ∈ redForms (4n - t²)`, `det (matOf t g) = n`. -/
lemma ell_hdetp (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (matOf t g).det = n := by
  intro g hg
  obtain ⟨_, _, h3, h4⟩ := ell_hfacts n t h g hg
  have := det_matOf t g h4
  linarith

/-- For `t² < 4n` and `g ∈ redForms (4n - t²)`, `det (matOf t (negF g)) = n`. -/
lemma ell_hdetm (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (matOf t (negF g)).det = n := by
  intro g hg
  obtain ⟨_, _, h3, h4⟩ := ell_hfacts n t h g hg
  have h5 : (t - (negF g).2.1) % 2 = 0 := by simp only [negF]; omega
  have := det_matOf t (negF g) h5
  have e : (negF g).2.1 ^ 2 - 4 * (negF g).1 * (negF g).2.2 = g.2.1 ^ 2 - 4 * g.1 * g.2.2 := by
    simp only [negF]; ring
  rw [e] at this
  linarith

/-- For `t² < 4n` and `g ∈ redForms (4n - t²)`, `tr (matOf t g) = t`. -/
lemma ell_htrp (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (matOf t g).trace = t := fun g hg =>
  trace_matOf t g (ell_hfacts n t h g hg).2.2.2

/-- For `t² < 4n` and `g ∈ redForms (4n - t²)`, `tr (matOf t (negF g)) = t`. -/
lemma ell_htrm (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (matOf t (negF g)).trace = t := by
  intro g hg
  have h4 := (ell_hfacts n t h g hg).2.2.2
  exact trace_matOf t (negF g) (by simp only [negF]; omega)

/-- For `t² < 4n`, `matOf t` is injective on `redForms (4n - t²)`. -/
lemma ell_hinjp (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    Set.InjOn (matOf t) (redForms (4 * n - (t : ℤ) ^ 2) : Set QF) := by
  intro g hg g' hg' heq
  have h1 := (ell_hfacts n t h g hg).2.2.2
  have h2 := (ell_hfacts n t h g' hg').2.2.2
  have := congrArg formOf heq
  rwa [formOf_matOf t g h1, formOf_matOf t g' h2] at this

/-- For `t² < 4n`, `g ↦ matOf t (negF g)` is injective on `redForms (4n - t²)`. -/
lemma ell_hinjm (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    Set.InjOn (fun g => matOf t (negF g)) (redForms (4 * n - (t : ℤ) ^ 2) : Set QF) := by
  intro g hg g' hg' heq
  have h1 := (ell_hfacts n t h g hg).2.2.2
  have h2 := (ell_hfacts n t h g' hg').2.2.2
  have := congrArg formOf heq
  simp only at this
  rw [formOf_matOf t _ (by simp only [negF]; omega),
    formOf_matOf t _ (by simp only [negF]; omega)] at this
  have := congrArg negF this
  simpa [negF] using this

/-- For `t² < 4n`, the images of `redForms (4n - t²)` under `matOf t` and under
`g ↦ matOf t (negF g)` are disjoint. -/
lemma ell_disj (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    Disjoint ((redForms (4 * n - (t : ℤ) ^ 2)).image (matOf t))
      ((redForms (4 * n - (t : ℤ) ^ 2)).image (fun g => matOf t (negF g))) := by
  rw [Finset.disjoint_left]
  intro r hr hr'
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨g', hg', hgg⟩ := Finset.mem_image.1 hr'
  have h1 := congrArg (fun X : Mat2 => X 1 0) hgg
  simp only [matOf, negF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h1
  have a1 := ((isReducedForm_iff _ _ _).1 (ell_hfacts n t h g hg).1).1
  have a2 := ((isReducedForm_iff _ _ _).1 (ell_hfacts n t h g' hg').1).1
  omega

/-- For `t² < 4n`, `ellR n t` is a system of representatives of the `PMConj`-classes of integer
matrices of determinant `n` and `|trace| = t`: its elements have this determinant and trace, every
such matrix is `PMConj` to one of them, and two `PMConj` elements of `ellR n t` are equal. -/
theorem ellR_spec (n t : ℕ) (hn : 1 ≤ n) (h : (t : ℤ) ^ 2 < 4 * n) :
    (∀ r ∈ ellR n t, r.det = n ∧ r.trace.natAbs = t) ∧
      (∀ M : Mat2, M.det = n → M.trace.natAbs = t → ∃ r ∈ ellR n t, PMConj r M) ∧
      (∀ r ∈ ellR n t, ∀ r' ∈ ellR n t, PMConj r r' → r = r') := by
  have hfacts := ell_hfacts n t h
  have hdetp := ell_hdetp n t h
  have hdetm := ell_hdetm n t h
  have htrp := ell_htrp n t h
  have htrm := ell_htrm n t h
  by_cases ht : t = 0
  · have key : ∀ M : Mat2, M.det = n → M.trace = t →
        ∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t g) M := by
      intro M hdet htr0
      rcases exists_rep n t h M hdet htr0 with ⟨g, hg, hc⟩ | ⟨g, hg, hc⟩
      · exact ⟨g, hg, hc⟩
      · refine ⟨g, hg, ?_⟩
        have h4 := (hfacts g hg).2.2.2
        have ht' : (t : ℤ) = 0 := by exact_mod_cast ht
        rw [ht'] at h4
        have := matOf_zero_neg g h4
        have hc' : PMConj (matOf t g) (matOf t (negF g)) := by
          rw [ht', this]; exact pm_neg _
        exact hc'.trans hc
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rw [ellR, ite_eq_left ht] at hr
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨hdetp g hg, by rw [htrp g hg]; simp⟩
    · intro M hdet htr
      have htr0 : M.trace = t := by subst ht; simpa using htr
      obtain ⟨g, hg, hc⟩ := key M hdet htr0
      have hm : matOf t g ∈ ellR n t := by
        rw [ellR, ite_eq_left ht]; exact Finset.mem_image.2 ⟨g, hg, rfl⟩
      exact ⟨matOf t g, hm, hc⟩
    · intro r hr r' hr' hconj
      rw [ellR, ite_eq_left ht] at hr hr'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
      have := inj_pp t g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
        (hfacts g' hg').2.2.2 hconj
      rw [this]
  · refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rw [ellR, ite_eq_right ht] at hr
      rcases Finset.mem_union.1 hr with hr | hr
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨hdetp g hg, by rw [htrp g hg]; simp⟩
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨hdetm g hg, by rw [htrm g hg]; simp⟩
    · intro M hdet htr
      have key : ∀ M : Mat2, M.det = n → M.trace = t → ∃ r ∈ ellR n t, PMConj r M := by
        intro M hdet htr
        rcases exists_rep n t h M hdet htr with ⟨g, hg, hc⟩ | ⟨g, hg, hc⟩
        · have hm : matOf t g ∈ ellR n t := by
            rw [ellR, ite_eq_right ht]
            exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨g, hg, rfl⟩)
          exact ⟨_, hm, hc⟩
        · have hm : matOf t (negF g) ∈ ellR n t := by
            rw [ellR, ite_eq_right ht]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, rfl⟩)
          exact ⟨_, hm, hc⟩
      rcases Int.natAbs_eq_iff.1 htr with h1 | h1
      · exact key M hdet h1
      · obtain ⟨r, hr, hc⟩ := key (-M) (by rw [Matrix.det_neg]; simpa using hdet)
          (by rw [Matrix.trace_neg, h1]; simp)
        exact ⟨r, hr, by simpa using hc.neg_right⟩
    · intro r hr r' hr' hconj
      rw [ellR, ite_eq_right ht] at hr hr'
      rcases Finset.mem_union.1 hr with hr | hr <;> rcases Finset.mem_union.1 hr' with hr' | hr'
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        rw [inj_pp t g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
          (hfacts g' hg').2.2.2 hconj]
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        exact (no_pn t (by exact_mod_cast ht) g g' (hfacts g hg).1 (hfacts g' hg').1
          (hfacts g hg).2.2.2 (hfacts g' hg').2.2.2 hconj).elim
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        exact (no_pn t (by exact_mod_cast ht) g' g (hfacts g' hg').1 (hfacts g hg).1
          (hfacts g' hg').2.2.2 (hfacts g hg).2.2.2 hconj.symm).elim
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        rw [inj_nn t g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
          (hfacts g' hg').2.2.2 hconj]

/-- For `t² < 4n` and `Φ : Mat2 → ℂ`, `∑ r ∈ ellR n t, pzWeight r * Φ r` is the sum over
`g = [a, b, c] ∈ redForms (4n - t²)` of `-hurwitzWeight a b c * Φ (matOf t g)` and, if `t ≠ 0`, of
`-hurwitzWeight a b c * Φ (matOf t (negF g))`. -/
theorem ellR_sum (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) (Φ : Mat2 → ℂ) :
    ∑ r ∈ ellR n t, (pzWeight r : ℂ) * Φ r =
      -∑ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (hurwitzWeight g.1 g.2.1 g.2.2 : ℂ) *
        (Φ (matOf t g) + if t = 0 then 0 else Φ (matOf t (negF g))) := by
  have hfacts := ell_hfacts n t h
  have hP : ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2),
      (pzWeight (matOf t g) : ℂ) = -(hurwitzWeight g.1 g.2.1 g.2.2 : ℂ) := by
    intro g hg
    obtain ⟨h1, h2, _, h4⟩ := hfacts g hg
    rw [pzWeight_matOf_red t g h1 h4 h2]; push_cast; ring
  have hM : ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2),
      (pzWeight (matOf t (negF g)) : ℂ) = -(hurwitzWeight g.1 g.2.1 g.2.2 : ℂ) := by
    intro g hg
    obtain ⟨h1, h2, _, h4⟩ := hfacts g hg
    rw [pzWeight_matOf_neg t g h1 h4 h2]; push_cast; ring
  by_cases ht : t = 0
  · rw [ellR, ite_eq_left ht, Finset.sum_image (ell_hinjp n t h)]
    simp only [ite_eq_left ht, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hP g hg]; ring
  · rw [ellR, ite_eq_right ht, Finset.sum_union (ell_disj n t h),
      Finset.sum_image (ell_hinjp n t h), Finset.sum_image (ell_hinjm n t h)]
    simp only [ite_eq_right ht, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hP g hg, hM g hg]; ring

end RamanujanPeterssonGeneral
