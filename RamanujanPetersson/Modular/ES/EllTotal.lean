module

public import RamanujanPetersson.Modular.ES.EllAux

/-!
# Elliptic classes

Matrices of determinant `n` and trace `±t` with `t² < 4n` form finitely many `±`-conjugacy classes,
with total weight `-2 H(4n - t²)` (`t ≠ 0`), `-H(4n)` (`t = 0`).

## Main results

* `ell_total`: a set of class representatives with this total weight.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- If `t² < 4n`, every `M` with `det M = n` and `tr M = t` is `±`-conjugate to `matOf t g` or to
`matOf t (negF g)` for some `g ∈ redForms (4n - t²)`. -/
lemma exists_rep (n t : ℕ) (hlt : (t : ℤ) ^ 2 < 4 * n) (M : Mat2) (hdet : M.det = n)
    (htr : M.trace = t) :
    (∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t g) M) ∨
      (∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t (negF g)) M) := by
  have hne : M 1 0 ≠ 0 := by
    intro h0
    have := disc_formOf M
    rw [hdet, htr] at this
    simp only [formOf, h0] at this
    nlinarith [sq_nonneg (M 1 1 - M 0 0)]
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (core_neg n t M hdet htr h hlt)
  · exact Or.inl (core_pos n t M hdet htr h hlt)

/-- `r` and `-r` are `±`-conjugate. -/
lemma pm_neg (r : Mat2) : PMConj r (-r) := ⟨1, Or.inr (by simp)⟩

/-- `matOf 0 (negF g) = -matOf 0 g` when `B` is even. -/
lemma matOf_zero_neg (g : QF) (h : (0 - g.2.1) % 2 = 0) : matOf 0 (negF g) = -(matOf 0 g) := by
  apply mat2_eq_of_entries <;>
    simp only [matOf, negF, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one] <;> omega

/-- For `n ≥ 1` and `t² < 4n`, there is a finite set `R` of pairwise non-`±`-conjugate matrices of
determinant `n` and trace `±t` meeting every `±`-conjugacy class of such matrices, with
`∑_{r ∈ R} pzWeight r = -H(4n)` if `t = 0` and `-2 H(4n - t²)` otherwise. -/
theorem ell_total (n t : ℕ) (_hn : 1 ≤ n) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∃ R : Finset Mat2, (∀ r ∈ R, r.det = n ∧ r.trace.natAbs = t) ∧
      (∀ M : Mat2, M.det = n → M.trace.natAbs = t → ∃ r ∈ R, PMConj r M) ∧
      (∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') ∧
      ∑ r ∈ R, pzWeight r =
        if t = 0 then -hurwitz (4 * n) else -2 * hurwitz (4 * n - (t : ℤ) ^ 2) := by
  set N : ℤ := 4 * n - (t : ℤ) ^ 2 with hNdef
  have hN : 0 < N := by omega
  have hfacts : ∀ g ∈ redForms N, IsReducedForm g.1 g.2.1 g.2.2 ∧
      g.2.1 ^ 2 - 4 * g.1 * g.2.2 < 0 ∧ 4 * g.1 * g.2.2 - g.2.1 ^ 2 = 4 * n - t ^ 2 ∧
      (t - g.2.1) % 2 = 0 := by
    intro g hg
    rw [mem_redForms N hN] at hg
    exact ⟨hg.1, by linarith [hg.2], hg.2, parity_of_disc _ _ _ t n hg.2⟩
  have hdetp : ∀ g ∈ redForms N, (matOf t g).det = n := by
    intro g hg
    obtain ⟨_, _, h3, h4⟩ := hfacts g hg
    have := det_matOf t g h4
    linarith
  have hdetm : ∀ g ∈ redForms N, (matOf t (negF g)).det = n := by
    intro g hg
    obtain ⟨_, _, h3, h4⟩ := hfacts g hg
    have h5 : (t - (negF g).2.1) % 2 = 0 := by simp only [negF]; omega
    have := det_matOf t (negF g) h5
    have e : (negF g).2.1 ^ 2 - 4 * (negF g).1 * (negF g).2.2 = g.2.1 ^ 2 - 4 * g.1 * g.2.2 := by
      simp only [negF]; ring
    rw [e] at this
    linarith
  have htrp : ∀ g ∈ redForms N, (matOf t g).trace = t := fun g hg =>
    trace_matOf t g (hfacts g hg).2.2.2
  have htrm : ∀ g ∈ redForms N, (matOf t (negF g)).trace = t := by
    intro g hg
    have h4 := (hfacts g hg).2.2.2
    exact trace_matOf t (negF g) (by simp only [negF]; omega)
  have hinjp : Set.InjOn (matOf t) (redForms N : Set QF) := by
    intro g hg g' hg' heq
    have h1 := (hfacts g hg).2.2.2
    have h2 := (hfacts g' hg').2.2.2
    have := congrArg formOf heq
    rwa [formOf_matOf t g h1, formOf_matOf t g' h2] at this
  have hinjm : Set.InjOn (fun g => matOf t (negF g)) (redForms N : Set QF) := by
    intro g hg g' hg' heq
    have h1 := (hfacts g hg).2.2.2
    have h2 := (hfacts g' hg').2.2.2
    have := congrArg formOf heq
    simp only at this
    rw [formOf_matOf t _ (by simp only [negF]; omega),
      formOf_matOf t _ (by simp only [negF]; omega)] at this
    have := congrArg negF this
    simpa [negF] using this
  have hsump : ∑ r ∈ (redForms N).image (matOf t), pzWeight r = -hurwitz N := by
    rw [Finset.sum_image hinjp, hurwitz_eq_sum N hN.ne', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨h1, h2, _, h4⟩ := hfacts g hg
    exact pzWeight_matOf_red t g h1 h4 h2
  have hsumm : ∑ r ∈ (redForms N).image (fun g => matOf t (negF g)), pzWeight r = -hurwitz N := by
    rw [Finset.sum_image hinjm, hurwitz_eq_sum N hN.ne', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨h1, h2, _, h4⟩ := hfacts g hg
    exact pzWeight_matOf_neg t g h1 h4 h2
  by_cases ht : t = 0
  · subst ht
    simp only [Nat.cast_zero] at hfacts hdetp hdetm htrp htrm hinjp hinjm hsump hsumm h hNdef
    refine ⟨(redForms N).image (matOf 0), ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      refine ⟨hdetp g hg, ?_⟩
      rw [htrp g hg]; simp
    · intro M hdet htr
      have htr0 : M.trace = ((0 : ℕ) : ℤ) := by simpa using htr
      have key : ∀ M : Mat2, M.det = n → M.trace = ((0 : ℕ) : ℤ) →
          ∃ g ∈ redForms N, PMConj (matOf 0 g) M := by
        intro M hdet htr0
        rcases exists_rep n 0 (by simpa using h) M hdet htr0 with ⟨g, hg, hc⟩ | ⟨g, hg, hc⟩
        · exact ⟨g, hg, by simpa using hc⟩
        · refine ⟨g, hg, ?_⟩
          have h4 := (hfacts g hg).2.2.2
          have := matOf_zero_neg g h4
          have hc' : PMConj (matOf 0 g) (matOf 0 (negF g)) := by
            rw [this]; exact pm_neg _
          exact hc'.trans (by simpa using hc)
      obtain ⟨g, hg, hc⟩ := key M hdet htr0
      exact ⟨matOf 0 g, Finset.mem_image.2 ⟨g, hg, rfl⟩, hc⟩
    · intro r hr r' hr' hconj
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
      have := inj_pp 0 g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
        (hfacts g' hg').2.2.2 hconj
      rw [this]
    · simp only [ite_true]
      rw [hsump, hNdef]; norm_num
  · have hdisj : Disjoint ((redForms N).image (matOf t))
        ((redForms N).image (fun g => matOf t (negF g))) := by
      rw [Finset.disjoint_left]
      intro r hr hr'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨g', hg', hgg⟩ := Finset.mem_image.1 hr'
      have h1 := congrArg (fun X : Mat2 => X 1 0) hgg
      simp only [matOf, negF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h1
      have a1 := ((isReducedForm_iff _ _ _).1 (hfacts g hg).1).1
      have a2 := ((isReducedForm_iff _ _ _).1 (hfacts g' hg').1).1
      omega
    refine ⟨(redForms N).image (matOf t) ∪ (redForms N).image (fun g => matOf t (negF g)),
      ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_union.1 hr with hr | hr
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨hdetp g hg, by rw [htrp g hg]; simp⟩
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨hdetm g hg, by rw [htrm g hg]; simp⟩
    · intro M hdet htr
      have key : ∀ M : Mat2, M.det = n → M.trace = t → ∃ r ∈ (redForms N).image (matOf t) ∪
          (redForms N).image (fun g => matOf t (negF g)), PMConj r M := by
        intro M hdet htr
        rcases exists_rep n t h M hdet htr with ⟨g, hg, hc⟩ | ⟨g, hg, hc⟩
        · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.2 ⟨g, hg, rfl⟩), hc⟩
        · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, rfl⟩), hc⟩
      rcases Int.natAbs_eq_iff.1 htr with h1 | h1
      · exact key M hdet h1
      · obtain ⟨r, hr, hc⟩ := key (-M) (by rw [Matrix.det_neg]; simpa using hdet)
          (by rw [Matrix.trace_neg, h1]; simp)
        exact ⟨r, hr, by simpa using hc.neg_right⟩
    · intro r hr r' hr' hconj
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
    · simp only [ht, ite_false]
      rw [Finset.sum_union hdisj, hsump, hsumm]
      ring

end RamanujanPetersson
