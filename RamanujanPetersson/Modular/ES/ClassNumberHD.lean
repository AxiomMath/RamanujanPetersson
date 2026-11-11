module

public import RamanujanPetersson.Modular.ES.Basic
public import RamanujanPetersson.Modular.ES.ClassGlue
public import RamanujanPetersson.Modular.ES.HypTotal
public import RamanujanPetersson.Modular.ES.EllTotal

/-!
# The class number identity of Popa–Zagier

For a finite set `S` of matrices of determinant `n` with weights `c` such that the `c`-sum over
every `±`-conjugacy class (intersected with `S`) is Popa–Zagier's class weight `pzWeight`, the
`c`-sum over the matrices of trace `±t` is `-2 H(4n - t²)` (`t ≠ 0`), `-H(4n)` (`t = 0`). This is
equation (2) of Popa–Zagier (arXiv:1711.00327).

## Main results

* `classSum_hurwitzExt`: this identity, with `H = hurwitzExt`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- `hurwitzExt D = hurwitz D` for `D ≥ 0`. -/
lemma hurwitzExt_of_nonneg {D : ℤ} (h : 0 ≤ D) : hurwitzExt D = hurwitz D := by
  simp [hurwitzExt, h]

/-- If `pzWeight M ≠ 0`, then `M` is scalar, or `tr(M)² - 4 det M < 0`, or `tr(M)² - 4 det M` is a
positive square. -/
lemma pzWeight_ne_zero_cases (M : Mat2) (h : pzWeight M ≠ 0) :
    (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) ∨ M.trace ^ 2 - 4 * M.det < 0 ∨
      (0 < M.trace ^ 2 - 4 * M.det ∧ IsSquare (M.trace ^ 2 - 4 * M.det)) := by
  simp only [pzWeight] at h
  by_cases h1 : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1
  · exact Or.inl h1
  rw [ite_eq_right h1] at h
  by_cases h2 : M.trace ^ 2 - 4 * M.det < 0
  · exact Or.inr (Or.inl h2)
  rw [ite_eq_right h2] at h
  by_cases h3 : 0 < M.trace ^ 2 - 4 * M.det ∧ IsSquare (M.trace ^ 2 - 4 * M.det)
  · exact Or.inr (Or.inr h3)
  rw [ite_eq_right h3] at h
  exact absurd rfl h

open Classical in
/-- The class number identity of Popa–Zagier: if `S` is a finite set of matrices of determinant
`n ≥ 1` whose coefficients `c` sum to `pzWeight M₀` over each class `{M ∈ S | PMConj M₀ M}`, then
the sum of `c` over the `M ∈ S` with `|tr M| = t` is `-hurwitzExt (4n)` for `t = 0` and
`-2 hurwitzExt (4n - t²)` for `t ≠ 0`. -/
theorem classSum_hurwitzExt (n : ℕ) (hn : 1 ≤ n) (S : Finset Mat2) (c : Mat2 → ℚ)
    (hS : ∀ M ∈ S, M.det = n)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀) (t : ℕ) :
    ∑ M ∈ S with M.trace.natAbs = t, c M =
      if t = 0 then -hurwitzExt (4 * n) else -2 * hurwitzExt (4 * n - (t : ℤ) ^ 2) := by
  obtain ⟨T, hT⟩ : ∃ T : Mat2 → Prop, T = fun M => M.det = (n : ℤ) ∧ M.trace.natAbs = t := ⟨_, rfl⟩
  have hTc : ∀ M N, T M → PMConj M N → T N := fun M N hM hMN => by
    subst hT
    exact ⟨by rw [hMN.det_eq, hM.1], by rw [hMN.trace_natAbs_eq, hM.2]⟩
  have hfilt : S.filter (fun M => M.trace.natAbs = t) = S.filter T := by
    ext M
    simp only [Finset.mem_filter, hT]
    exact ⟨fun h => ⟨h.1, hS M h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hD : ∀ M, T M → M.trace ^ 2 - 4 * M.det = (t : ℤ) ^ 2 - 4 * n := by
    intro M hM
    subst hT
    rw [hM.1, ← hM.2, Int.natAbs_sq]
  rw [hfilt]
  rcases lt_trichotomy ((t : ℤ) ^ 2 - 4 * n) 0 with hneg | hzero | hpos
  · obtain ⟨R, hR1, hR2, hR3, hR4⟩ := ell_total n t hn (by linarith)
    refine (glue_sum n S c hS hC T (fun M hM => by subst hT; exact hM.1) hTc R
      (fun r hr => by subst hT; exact hR1 r hr)
      (fun M hM _ => by subst hT; exact hR2 M hM.1 hM.2) hR3).trans ?_
    rw [hR4]
    by_cases ht : t = 0
    · subst ht; simp [hurwitzExt_of_nonneg (show (0 : ℤ) ≤ 4 * n by omega)]
    · simp only [ht, ite_false]
      rw [hurwitzExt_of_nonneg (by linarith)]
  · have ht0 : t ≠ 0 := by
      rintro rfl
      have : (n : ℤ) = 0 := by simpa using hzero
      omega
    have h2 : (2 : ℕ) ∣ t := by
      apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two (n := 2)
      have : t ^ 2 = 4 * n := by exact_mod_cast (by linarith : (t : ℤ) ^ 2 = 4 * n)
      rw [this]; exact ⟨2 * n, by ring⟩
    obtain ⟨s, rfl⟩ := h2
    have hns : (n : ℤ) = (s : ℤ) * s := by push_cast at hzero; nlinarith
    set r : Mat2 := !![(s : ℤ), 0; 0, s] with hr
    have hrw : pzWeight r = 1 / 6 := by simp [pzWeight, hr]
    have hrT : T r := by
      subst hT
      refine ⟨?_, ?_⟩
      · simp [hr, Matrix.det_fin_two, hns]
      · simp [hr, Matrix.trace_fin_two]; omega
    have key := glue_sum n S c hS hC T (fun M hM => by subst hT; exact hM.1) hTc {r}
      (by simpa using hrT) (by
        intro M hM hw
        refine ⟨r, by simp, ?_⟩
        rcases pzWeight_ne_zero_cases M hw with hsc | hlt | hgt
        · obtain ⟨h01, h10, h00⟩ := hsc
          have hdet : M.det = (n : ℤ) := by subst hT; exact hM.1
          have hM' : M = !![M 0 0, 0; 0, M 0 0] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
          rw [Matrix.det_fin_two, h01, h10] at hdet
          have hm : M 0 0 * M 0 0 = (s : ℤ) * s := by
            rw [← hns, ← hdet, ← h00]; ring
          generalize M 0 0 = m at hM' hm
          subst hM'
          rcases mul_self_eq_mul_self_iff.1 hm with hm | hm
          · exact ⟨1, Or.inl (by simp [hr, hm])⟩
          · refine ⟨1, Or.inr ?_⟩
            simp [hr, hm]
        · rw [hD M hM] at hlt; linarith
        · rw [hD M hM] at hgt; linarith [hgt.1])
      (by simp)
    rw [key]
    simp only [Finset.sum_singleton, hrw, ht0, ite_false]
    have : (4 * (n : ℤ) - ((2 * s : ℕ) : ℤ) ^ 2) = 0 := by linarith
    rw [this, hurwitzExt_of_nonneg le_rfl]
    simp [hurwitz]
    norm_num
  · have ht0 : t ≠ 0 := by
      rintro rfl
      simp at hpos; omega
    by_cases hsq : IsSquare ((t : ℤ) ^ 2 - 4 * n)
    · obtain ⟨r, hr⟩ := hsq
      have hu : 0 < r.natAbs := by
        rcases Nat.eq_zero_or_pos r.natAbs with h | h
        · exfalso
          have : r = 0 := Int.natAbs_eq_zero.1 h
          subst this; simp at hr; linarith
        · exact h
      have hu2 : (t : ℤ) ^ 2 - 4 * n = (r.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, hr]; ring
      obtain ⟨R, hR1, hR2, hR3, hR4⟩ := hyp_total n t r.natAbs hn hu hu2
      have key := glue_sum n S c hS hC T (fun M hM => by subst hT; exact hM.1) hTc R
        (fun r hr => by subst hT; exact hR1 r hr)
        (fun M hM _ => by subst hT; exact hR2 M hM.1 hM.2) hR3
      rw [key, hR4]
      simp only [ht0, ite_false]
      have h1 : ¬ (0 : ℤ) ≤ 4 * n - (t : ℤ) ^ 2 := by linarith
      have h2 : IsSquare (-(4 * (n : ℤ) - (t : ℤ) ^ 2)) := ⟨r, by rw [← hr]; ring⟩
      have h3 : -(4 * (n : ℤ) - (t : ℤ) ^ 2) = r * r := by rw [← hr]; ring
      rw [hurwitzExt, ite_eq_right h1, ite_eq_left h2, h3, Int.sqrt_eq]
      have h4 : ((r.natAbs : ℕ) : ℚ) = |(r : ℚ)| := by
        simp [Nat.cast_natAbs]
      push_cast
      rw [← h4]
      ring
    · have key := glue_sum n S c hS hC T (fun M hM => by subst hT; exact hM.1) hTc ∅
        (by simp) (by
          intro M hM hw
          exfalso
          rcases pzWeight_ne_zero_cases M hw with hsc | hlt | hgt
          · obtain ⟨h01, h10, h00⟩ := hsc
            have : M.trace ^ 2 - 4 * M.det = 0 := by
              rw [Matrix.trace_fin_two, Matrix.det_fin_two, h01, h10, h00]; ring
            rw [hD M hM] at this; linarith
          · rw [hD M hM] at hlt; linarith
          · rw [hD M hM] at hgt; exact hsq hgt.2) (by simp)
      rw [key]
      simp only [ht0, ite_false, Finset.sum_empty]
      have h1 : ¬ (0 : ℤ) ≤ 4 * n - (t : ℤ) ^ 2 := by linarith
      have h2 : ¬ IsSquare (-(4 * (n : ℤ) - (t : ℤ) ^ 2)) := by
        rwa [show -(4 * (n : ℤ) - (t : ℤ) ^ 2) = (t : ℤ) ^ 2 - 4 * n by ring]
      rw [hurwitzExt, ite_eq_right h1, ite_eq_right h2]; ring

end RamanujanPetersson
