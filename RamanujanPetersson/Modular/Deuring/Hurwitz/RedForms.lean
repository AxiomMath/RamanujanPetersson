module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.Reduction

/-!
# The finite set of reduced forms of discriminant `D`

`redForms_hz D` is the index set in the definition of `hurwitz D`:
`hurwitz D = ∑_{Q ∈ redForms_hz D} w(Q)` for `D > 0`.

## Main definitions

* `wt`: the weight `w(Q)` of a form in the Hurwitz class number.
* `redForms_hz`: the reduced forms `[a, b, c]` with `4ac - b² = D`.

## Main results

* `hurwitz_eq_sum_hz`: `H(D) = ∑_{Q ∈ redForms_hz D} w(Q)`.
* `mem_redForms_hz`: `Q ∈ redForms_hz D` iff `Q` is reduced of discriminant `D`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- The weight `w(Q)` of a form in the Hurwitz class number: `1/3` for `a = b = c`, `1/2` for
`b = 0`, `a = c`, and `1` otherwise. -/
noncomputable def wt (Q : QForm) : ℚ := hurwitzWeight Q.1 Q.2.1 Q.2.2

/-- Reduced forms of discriminant `D` (`4ac - b² = D`). -/
def redForms_hz (D : ℤ) : Finset QForm :=
  (Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D).filter
    fun x => IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D

/-- `H(D) = ∑_{Q ∈ redForms_hz D} w(Q)` for `D > 0`. -/
theorem hurwitz_eq_sum_hz (D : ℤ) (hD : 0 < D) : hurwitz D = ∑ Q ∈ redForms_hz D, wt Q := by
  unfold hurwitz redForms_hz wt
  rw [ite_eq_right hD.ne']

/-- For `D > 0`, `Q ∈ redForms_hz D` iff `Q` is reduced with `disc Q = D`. -/
theorem mem_redForms_hz {D : ℤ} (hD : 0 < D) {Q : QForm} :
    Q ∈ redForms_hz D ↔ IsReducedForm Q.1 Q.2.1 Q.2.2 ∧ Q.disc = D := by
  obtain ⟨a, b, c⟩ := Q
  unfold redForms_hz QForm.disc
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨⟨ha, hb, hac, hbd⟩, h2⟩
    have hb' := abs_le.1 hb
    refine ⟨⟨⟨ha, ?_⟩, ⟨?_, ?_⟩, ⟨by omega, ?_⟩⟩, ⟨ha, hb, hac, hbd⟩, h2⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

/-- `redW Q` is `w(Q)` if `Q` is reduced and `0` otherwise. -/
theorem redW_eq (Q : QForm) : redW Q = if IsReducedForm Q.1 Q.2.1 Q.2.2 then wt Q else 0 := rfl

end RamanujanPetersson
