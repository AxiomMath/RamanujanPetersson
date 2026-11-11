module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.HeckeSum

/-!
# The Hecke identity

`∑_{Q ∈ R_{p²N}} w(Q) · #{j : p² ∣ Q ∘ V_j} = (p + 1) ∑_{Q' ∈ R_N} w(Q')`, where `R_D` is the set
of reduced forms of discriminant `D` (`4ac - b² = D`), `w` the weight in the Hurwitz class number,
and `V_j` the coset representatives of the matrices of determinant `p` modulo `SL₂(ℤ)`. Both sides
count the pairs `(Q, Q')` with `Q ∘ X = p² Q'`, `det X = p`, matched by `X ↦ adj X`.

## Main definitions

* `adjEquiv`: `X ↦ adj X` on the integer matrices of determinant `p`.

## Main results

* `E1`, `E2`: the two pointwise identities expressing each side as a sum over pairs.
* `hecke_identity`: the Hecke identity.
-/

@[expose] public section

namespace RamanujanPetersson

open Matrix Function Finset

/-- `det (adj X) = det X` for `2 × 2` matrices. -/
theorem det_adj2 (X : M2) : X.adjugate.det = X.det := by
  rw [Matrix.det_adjugate]; simp

/-- `adj (adj X) = X` for `2 × 2` matrices. -/
theorem adj_adj2 (X : M2) : X.adjugate.adjugate = X := by
  rw [Matrix.adjugate_adjugate X (by simp)]; simp

/-- `X ↦ adj X` on the integer matrices of determinant `p`, an involution. -/
def adjEquiv (p : ℕ) : MDet p ≃ MDet p where
  toFun X := ⟨X.1.adjugate, by rw [det_adj2]; exact X.2⟩
  invFun X := ⟨X.1.adjugate, by rw [det_adj2]; exact X.2⟩
  left_inv X := Subtype.ext (adj_adj2 X.1)
  right_inv X := Subtype.ext (adj_adj2 X.1)

/-- The weight `w(Q)` is nonnegative. -/
theorem wt_nonneg (Q : QForm) : 0 ≤ wt Q := by
  unfold wt hurwitzWeight; split_ifs <;> norm_num

/-- `redW Q` is nonnegative. -/
theorem redW_nonneg (Q : QForm) : 0 ≤ redW Q := by
  unfold redW; split_ifs
  · exact wt_nonneg Q
  · exact le_rfl

variable (p : ℕ) (N : ℤ)

/-- Pointwise identity, `Q` side: for a reduced `Q` of discriminant `p²N` and `det X = p`,
`w(Q) · Tdiv p Q X = ∑_{Q' ∈ R_N} [Q ∘ X = p² Q'] w(Q) w(Q')`. -/
theorem E1 (hp : p.Prime) (hN : 0 < N) {Q : QForm} (hQ : Q ∈ redForms_hz ((p : ℤ) ^ 2 * N))
    (X : MDet p) :
    wt Q * Tdiv p Q X.1 = ∑ Q' ∈ redForms_hz N,
      if Q.comp X.1 = Q'.smul ((p : ℤ) ^ 2) then wt Q * wt Q' else 0 := by
  have hp0 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have hpos : 0 < (p : ℤ) ^ 2 * N := by
    have : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
    positivity
  have hQd : Q.disc = (p : ℤ) ^ 2 * N := ((mem_redForms_hz hpos).1 hQ).2
  by_cases hd : QForm.Dvd ((p : ℤ) ^ 2) (Q.comp X.1)
  · set Q0 := (Q.comp X.1).div ((p : ℤ) ^ 2) with hQ0
    have hs : Q0.smul ((p : ℤ) ^ 2) = Q.comp X.1 := QForm.smul_div hd
    have hiff : ∀ Q' : QForm, Q.comp X.1 = Q'.smul ((p : ℤ) ^ 2) ↔ Q0 = Q' := by
      intro Q'
      rw [← hs]
      exact ⟨fun h => QForm.smul_injective hp0 h, fun h => by rw [h]⟩
    simp_rw [hiff]
    rw [Finset.sum_ite_eq]
    have hdisc : Q0.disc = N := by
      have h1 := QForm.smul_disc ((p : ℤ) ^ 2) Q0
      rw [hs, QForm.disc_comp, X.2, hQd] at h1
      have h4 : ((p : ℤ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
      have : ((p : ℤ) ^ 2) ^ 2 * Q0.disc = ((p : ℤ) ^ 2) ^ 2 * N := by rw [← h1]; ring
      exact mul_left_cancel₀ h4 this
    rw [Tdiv, ite_eq_left hd, redW_eq, ← hQ0]
    by_cases hr : IsReducedForm Q0.1 Q0.2.1 Q0.2.2
    · rw [ite_eq_left hr, ite_eq_left ((mem_redForms_hz hN).2 ⟨hr, hdisc⟩)]
    · rw [ite_eq_right hr, ite_eq_right (fun h => hr ((mem_redForms_hz hN).1 h).1)]; simp
  · rw [Tdiv, ite_eq_right hd, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro Q' _
    rw [ite_eq_right]
    intro h
    exact hd (QForm.dvd_iff.2 ⟨Q', h⟩)

/-- Pointwise identity, `Q'` side: for a reduced `Q'` of discriminant `N` and `det Y = p`,
`w(Q') · redW (Q' ∘ Y) = ∑_{Q ∈ R_{p²N}} [Q = Q' ∘ Y] w(Q) w(Q')`. -/
theorem E2 (hp : p.Prime) (hN : 0 < N) {Q' : QForm} (hQ' : Q' ∈ redForms_hz N) (Y : MDet p) :
    wt Q' * redW (Q'.comp Y.1) = ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N),
      if Q = Q'.comp Y.1 then wt Q * wt Q' else 0 := by
  have hpos : 0 < (p : ℤ) ^ 2 * N := by
    have : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
    positivity
  have hQd : Q'.disc = N := ((mem_redForms_hz hN).1 hQ').2
  rw [Finset.sum_ite_eq', redW_eq]
  have hdisc : (Q'.comp Y.1).disc = (p : ℤ) ^ 2 * N := by
    rw [QForm.disc_comp, Y.2, hQd]
  by_cases hr : IsReducedForm (Q'.comp Y.1).1 (Q'.comp Y.1).2.1 (Q'.comp Y.1).2.2
  · rw [ite_eq_left hr, ite_eq_left ((mem_redForms_hz hpos).2 ⟨hr, hdisc⟩), mul_comm]
  · rw [ite_eq_right hr, ite_eq_right (fun h => hr ((mem_redForms_hz hpos).1 h).1)]; simp


/-- **The Hecke identity.** For a prime `p` and `N > 0`,
`∑_{Q ∈ R_{p²N}} w(Q) · #{j : p² ∣ Q ∘ V_j} = (p + 1) ∑_{Q' ∈ R_N} w(Q')`. -/
theorem hecke_identity (hp : p.Prime) (hN : 0 < N) :
    ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), wt Q * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) =
      ((p : ℚ) + 1) * ∑ Q' ∈ redForms_hz N, wt Q' := by
  classical
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpos : 0 < (p : ℤ) ^ 2 * N := by
    have : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
    positivity
  have memRp : ∀ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), 0 < Q.1 ∧ 0 < Q.disc := fun Q hQ => by
    obtain ⟨hr, hd⟩ := (mem_redForms_hz hpos).1 hQ
    exact ⟨hr.1, by rw [hd]; exact hpos⟩
  have memRn : ∀ Q ∈ redForms_hz N, 0 < Q.1 ∧ 0 < Q.disc := fun Q hQ => by
    obtain ⟨hr, hd⟩ := (mem_redForms_hz hN).1 hQ
    exact ⟨hr.1, by rw [hd]; exact hN⟩
  have hA1 : ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ᶠ X : MDet p, wt Q * Tdiv p Q X.1 =
      2 * ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N),
        wt Q * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨hfin, hsum⟩ := hecke_Tdiv p hp Q (memRp Q hQ).1 (memRp Q hQ).2
    rw [← mul_finsum _ _, hsum]; ring
  have hA2 : ∑ Q' ∈ redForms_hz N, ∑ᶠ Y : MDet p, wt Q' * redW (Q'.comp Y.1) =
      2 * (((p : ℚ) + 1) * ∑ Q' ∈ redForms_hz N, wt Q') := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q' hQ' => ?_
    obtain ⟨hfin, hsum⟩ := hecke_redW p hp Q' (memRn Q' hQ').1 (memRn Q' hQ').2
    rw [← mul_finsum _ _, hsum]; ring
  let c : QForm → QForm → MDet p → ℚ := fun Q Q' X =>
    if Q.comp X.1 = Q'.smul ((p : ℤ) ^ 2) then wt Q * wt Q' else 0
  let c' : QForm → QForm → MDet p → ℚ := fun Q' Q Y =>
    if Q = Q'.comp Y.1 then wt Q * wt Q' else 0
  have hcc : ∀ Q Q' X, c Q Q' X = c' Q' Q (adjEquiv p X) := by
    intro Q Q' X
    have h := comp_adj_iff hp0 X.2 Q Q'
    by_cases h1 : Q.comp X.1 = Q'.smul ((p : ℤ) ^ 2)
    · have h2 : Q = Q'.comp (adjEquiv p X).1 := h.1 h1
      simp only [c, c', ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ Q = Q'.comp (adjEquiv p X).1 := fun h2 => h1 (h.2 h2)
      simp only [c, c', ite_eq_right h1, ite_eq_right h2]
  have hfin_c : ∀ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∀ Q' ∈ redForms_hz N,
      (support (c Q Q')).Finite := by
    intro Q hQ Q' hQ'
    obtain ⟨hfin, -⟩ := hecke_Tdiv p hp Q (memRp Q hQ).1 (memRp Q hQ).2
    refine hfin.subset ?_
    intro X hX
    simp only [Function.mem_support] at hX ⊢
    intro hT
    apply hX
    have h1 := E1 p N hp hN hQ X
    rw [hT, mul_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun Q'' _ => by
      split_ifs
      · exact mul_nonneg (wt_nonneg _) (wt_nonneg _)
      · exact le_rfl)).1 h1.symm Q' hQ'
    exact h2
  have hfin_c' : ∀ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∀ Q' ∈ redForms_hz N,
      (support (c' Q' Q)).Finite := by
    intro Q hQ Q' hQ'
    refine finite_support_of_equiv (adjEquiv p) _ ?_
    have : (c' Q' Q) ∘ (adjEquiv p) = c Q Q' := by
      ext X; exact (hcc Q Q' X).symm
    rw [this]; exact hfin_c Q hQ Q' hQ'
  have hA1' : ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ᶠ X : MDet p, wt Q * Tdiv p Q X.1 =
      ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ Q' ∈ redForms_hz N, ∑ᶠ X, c Q Q' X := by
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [← finsum_sum_comm]
    · exact finsum_congr fun X => E1 p N hp hN hQ X
    · exact fun Q' hQ' => hfin_c Q hQ Q' hQ'
  have hA2' : ∑ Q' ∈ redForms_hz N, ∑ᶠ Y : MDet p, wt Q' * redW (Q'.comp Y.1) =
      ∑ Q' ∈ redForms_hz N, ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ᶠ Y, c' Q' Q Y := by
    refine Finset.sum_congr rfl fun Q' hQ' => ?_
    rw [← finsum_sum_comm]
    · exact finsum_congr fun Y => E2 p N hp hN hQ' Y
    · exact fun Q hQ => hfin_c' Q hQ Q' hQ'
  have hswap : ∀ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∀ Q' ∈ redForms_hz N,
      ∑ᶠ X, c Q Q' X = ∑ᶠ Y, c' Q' Q Y := by
    intro Q _ Q' _
    rw [← finsum_comp_equiv (adjEquiv p) (f := c' Q' Q)]
    exact finsum_congr fun X => hcc Q Q' X
  have key : ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ Q' ∈ redForms_hz N, ∑ᶠ X, c Q Q' X =
      ∑ Q' ∈ redForms_hz N, ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ᶠ Y, c' Q' Q Y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q' hQ' => Finset.sum_congr rfl fun Q hQ => ?_
    exact hswap Q hQ Q' hQ'
  have := hA1.symm.trans (hA1'.trans (key.trans (hA2'.symm.trans hA2)))
  linarith

end RamanujanPetersson
