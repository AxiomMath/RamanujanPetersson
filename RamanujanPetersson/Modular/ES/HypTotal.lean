module

public import RamanujanPetersson.Modular.ES.ClassGlue
public import RamanujanPetersson.Modular.ES.HypAux

/-!
# Split hyperbolic classes

Matrices of determinant `n` and trace `±t` with `t² - 4n = u² > 0` form `u` classes modulo `±`
conjugacy, each of weight `1`.

## Main results

* `hyp_total`: a set of class representatives of total weight `u`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- For `n ≥ 1` and `t² - 4n = u²` with `u > 0`, there is a finite set `R` of pairwise
non-`±`-conjugate matrices of determinant `n` and trace `±t` meeting every `±`-conjugacy class of
such matrices, with `∑_{r ∈ R} pzWeight r = u`. -/
theorem hyp_total (n t u : ℕ) (hn : 1 ≤ n) (hu : 0 < u) (h : (t : ℤ) ^ 2 - 4 * n = (u : ℤ) ^ 2) :
    ∃ R : Finset Mat2, (∀ r ∈ R, r.det = n ∧ r.trace.natAbs = t) ∧
      (∀ M : Mat2, M.det = n → M.trace.natAbs = t → ∃ r ∈ R, PMConj r M) ∧
      (∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') ∧ ∑ r ∈ R, pzWeight r = u := by
  have hab : ((t : ℤ) - u) * ((t : ℤ) + u) = 4 * n := by linear_combination h
  have heven : Even ((t : ℤ) - u) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have h2 : Odd ((t : ℤ) + u) := by
      have : (t : ℤ) + u = ((t : ℤ) - u) + 2 * u := by ring
      rw [this]; exact hodd.add_even (even_two_mul _)
    have h3 := hodd.mul h2
    rw [hab] at h3
    exact (Int.not_even_iff_odd.2 h3) ⟨2 * n, by ring⟩
  obtain ⟨m, hm⟩ := heven
  set l : ℤ := m + u with hl
  have htlm : (t : ℤ) = l + m := by omega
  have hlm : m < l := by omega
  have hlmn : l * m = n := by
    have : (t : ℤ) = 2 * m + u := by omega
    rw [this] at h
    nlinarith
  have hmpos : 0 < m := by
    by_contra hm0
    push Not at hm0
    have : (0 : ℤ) ≤ l + m := by rw [← htlm]; positivity
    have : 0 < l * m := by rw [hlmn]; exact_mod_cast hn
    nlinarith
  have hupos : (0 : ℤ) < u := by exact_mod_cast hu
  have hlmu : l - m = u := by omega
  refine ⟨(Finset.range u).image (fun b : ℕ => hypRep l m b), ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hr
    refine ⟨by simp [hypRep, Matrix.det_fin_two, hlmn], ?_⟩
    simp [hypRep, Matrix.trace_fin_two]; omega
  · intro M hdet htr
    have hex : ∀ M : Mat2, M.det = n → M.trace = t → ∃ r ∈ (Finset.range u).image
        (fun b : ℕ => hypRep l m b), PMConj r M := by
      intro M hdet htr
      obtain ⟨γ, b, hb0, hb1, h⟩ :=
        exists_conj_rep l m hlm M (by rw [hdet, hlmn]) (by rw [htr, htlm])
      refine ⟨hypRep l m b, Finset.mem_image.2 ⟨b.toNat, Finset.mem_range.2 (by omega), ?_⟩,
        PMConj_of_mul_eq γ h⟩
      rw [Int.toNat_of_nonneg hb0]
    rcases Int.natAbs_eq M.trace with h1 | h1
    · exact hex M hdet (by rw [h1, htr])
    · obtain ⟨r, hr, hconj⟩ := hex (-M) (by rw [Matrix.det_neg]; simpa using hdet)
        (by rw [Matrix.trace_neg, h1, htr]; simp)
      exact ⟨r, hr, by simpa using hconj.neg_right⟩
  · intro r hr r' hr' hconj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hr'
    rw [Finset.mem_range] at hb hb'
    obtain ⟨δ, h | h⟩ := hconj
    · have := hypRep_inj l m b b' hlm (by positivity) (by omega) (by positivity) (by omega) δ
        (mul_eq_of_conj δ h).symm
      rw [this]
    · exfalso
      have := congrArg Matrix.trace h
      rw [Matrix.trace_neg, trace_conj'] at this
      simp [hypRep, Matrix.trace_fin_two] at this
      omega
  · rw [Finset.sum_image]
    · simp only [pzWeight_hypRep l m _ hlm]
      simp
    · intro b _ b' _ hbb
      have := congrFun (congrFun hbb 0) 1
      simpa [hypRep] using this

end RamanujanPetersson
