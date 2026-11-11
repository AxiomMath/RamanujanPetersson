module

public import RamanujanPetersson.Modular.ES.HypTotal

/-!
# Explicit representatives of the split hyperbolic `±`-classes

For `0 < d < e` with `d e = n`, the `±SL₂(ℤ)`-conjugacy classes (`PMConj`) of integer matrices of
trace `±(e + d)` and determinant `n` are represented, each exactly once, by the matrices
`[[e, b], [0, d]]` with `0 ≤ b < e - d`. The Popa–Zagier weight `pzWeight` is `1` on each of them.

## Main definitions

* `hypR d e`: the matrices `hypRep e d b = [[e, b], [0, d]]`, `0 ≤ b < e - d`.

## Main results

* `hypR_spec`: for `0 < d < e`, `hypR d e` is a system of representatives of the `PMConj`-classes
  of integer matrices of determinant `d e` and `|trace| = e + d`.
* `hypR_sum`: for `d < e`,
  `∑ r ∈ hypR d e, pzWeight r * Φ r = ∑ b ∈ range (e - d), Φ (hypRep e d b)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- The matrices `hypRep e d b = [[e, b], [0, d]]` for `0 ≤ b < e - d`. -/
def hypR (d e : ℕ) : Finset Mat2 :=
  (Finset.range (e - d)).image (fun b : ℕ => hypRep (e : ℤ) (d : ℤ) b)

/-- For `0 < d < e` with `d * e = n`, `hypR d e` is a system of representatives of the
`PMConj`-classes of integer matrices of determinant `n` and `|trace| = e + d`: its elements have
this determinant and trace, every such matrix is `PMConj` to one of them, and two `PMConj` elements
of `hypR d e` are equal. -/
theorem hypR_spec (n d e : ℕ) (hd : 0 < d) (hde : d < e) (hn : d * e = n) :
    (∀ r ∈ hypR d e, r.det = n ∧ r.trace.natAbs = e + d) ∧
      (∀ M : Mat2, M.det = n → M.trace.natAbs = e + d → ∃ r ∈ hypR d e, PMConj r M) ∧
      (∀ r ∈ hypR d e, ∀ r' ∈ hypR d e, PMConj r r' → r = r') := by
  have hlm : (d : ℤ) < e := by exact_mod_cast hde
  have hdet : (e : ℤ) * d = n := by rw [← hn]; push_cast; ring
  have hsub : ((e - d : ℕ) : ℤ) = (e : ℤ) - d := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hr
    refine ⟨by simp [hypRep, Matrix.det_fin_two, hdet], ?_⟩
    simp [hypRep, Matrix.trace_fin_two]; omega
  · intro M hdetM htr
    have hex : ∀ M : Mat2, M.det = n → M.trace = ((e + d : ℕ) : ℤ) → ∃ r ∈ hypR d e, PMConj r M := by
      intro M hdetM htr
      obtain ⟨γ, b, hb0, hb1, h⟩ := exists_conj_rep (e : ℤ) (d : ℤ) hlm M
        (by rw [hdetM, hdet]) (by rw [htr]; push_cast; ring)
      have hm : hypRep (e : ℤ) (d : ℤ) b ∈ hypR d e := by
        refine Finset.mem_image.2 ⟨b.toNat, Finset.mem_range.2 (by omega), ?_⟩
        rw [Int.toNat_of_nonneg hb0]
      exact ⟨_, hm, PMConj_of_mul_eq γ h⟩
    rcases Int.natAbs_eq M.trace with h1 | h1
    · exact hex M hdetM (by rw [h1, htr])
    · obtain ⟨r, hr, hconj⟩ := hex (-M) (by rw [Matrix.det_neg]; simpa using hdetM)
        (by rw [Matrix.trace_neg, h1, htr]; simp)
      exact ⟨r, hr, by simpa using hconj.neg_right⟩
  · intro r hr r' hr' hconj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hr'
    rw [Finset.mem_range] at hb hb'
    obtain ⟨δ, h | h⟩ := hconj
    · have := hypRep_inj (e : ℤ) (d : ℤ) b b' hlm (by positivity) (by omega) (by positivity)
        (by omega) δ (mul_eq_of_conj δ h).symm
      have hbb : b = b' := by exact_mod_cast this
      rw [hbb]
    · exfalso
      have := congrArg Matrix.trace h
      rw [Matrix.trace_neg, trace_conj'] at this
      simp [hypRep, Matrix.trace_fin_two] at this
      omega

/-- For `d < e` and `Φ : Mat2 → ℂ`,
`∑ r ∈ hypR d e, pzWeight r * Φ r = ∑ b ∈ range (e - d), Φ (hypRep e d b)`: every element of
`hypR d e` has Popa–Zagier weight `1`. -/
theorem hypR_sum (d e : ℕ) (hde : d < e) (Φ : Mat2 → ℂ) :
    ∑ r ∈ hypR d e, (pzWeight r : ℂ) * Φ r = ∑ b ∈ Finset.range (e - d), Φ (hypRep (e : ℤ) (d : ℤ) b) := by
  have hlm : (d : ℤ) < e := by exact_mod_cast hde
  rw [hypR, Finset.sum_image]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [pzWeight_hypRep _ _ _ hlm]; simp
  · intro b _ b' _ hbb
    have := congrFun (congrFun hbb 0) 1
    simpa [hypRep] using this

end RamanujanPeterssonGeneral
