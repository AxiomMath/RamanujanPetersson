module

public import RamanujanPetersson.EllipticSums

/-!
# Fibres of `(c₄, c₆)` on coefficient vectors

In characteristic `≠ 2, 3`, for any `(C₄, C₆)` exactly `q³` coefficient vectors `a` have `c₄ = C₄`
and `c₆ = C₆`: `(a₁, a₂, a₃)` are free and determine `a₄, a₆`.

## Main results

* `card_c₄_c₆_fibre`: the fibre of `(c₄, c₆)` over any `(C₄, C₆)` has `q³` elements.
-/

@[expose] public section

namespace RamanujanPetersson

open WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- In characteristic `≠ 2, 3`, exactly `q³` coefficient vectors `a : Fin 5 → F` give a Weierstrass
curve with `c₄ = C4` and `c₆ = C6`, where `q = #F`. -/
lemma card_c₄_c₆_fibre (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (C4 C6 : F) :
    (Finset.univ.filter fun a : Fin 5 → F =>
      (weierstrassOfCoeffs a).c₄ = C4 ∧ (weierstrassOfCoeffs a).c₆ = C6).card =
      Fintype.card F ^ 3 := by
  have h24 : (24 : F) ≠ 0 := by
    have : (24 : F) = 2 ^ 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) h3
  have h216 : (216 : F) ≠ 0 := by
    have : (216 : F) = 2 ^ 3 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  let a4 : F × F × F → F := fun t =>
    (((t.1 ^ 2 + 4 * t.2.1) ^ 2 - C4) / 24 - t.1 * t.2.2) / 2
  let a6 : F × F × F → F := fun t =>
    ((-(t.1 ^ 2 + 4 * t.2.1) ^ 3 + 36 * (t.1 ^ 2 + 4 * t.2.1) *
        (2 * a4 t + t.1 * t.2.2) - C6) / 216 - t.2.2 ^ 2) / 4
  have hq : Fintype.card F ^ 3 = (Finset.univ : Finset (F × F × F)).card := by
    simp [Fintype.card_prod]; ring
  rw [hq]
  have hmem : ∀ a : Fin 5 → F, a ∈ (Finset.univ.filter fun a : Fin 5 → F =>
      (weierstrassOfCoeffs a).c₄ = C4 ∧ (weierstrassOfCoeffs a).c₆ = C6) ↔
      ((a 0 ^ 2 + 4 * a 1) ^ 2 - 24 * (2 * a 3 + a 0 * a 2) = C4 ∧
        -(a 0 ^ 2 + 4 * a 1) ^ 3 + 36 * (a 0 ^ 2 + 4 * a 1) * (2 * a 3 + a 0 * a 2) -
          216 * (a 2 ^ 2 + 4 * a 4) = C6) := by
    intro a
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact Iff.rfl
  refine Finset.card_nbij' (fun a => (a 0, a 1, a 2))
    (fun t => ![t.1, t.2.1, t.2.2, a4 t, a6 t]) ?_ ?_ ?_ ?_
  · intro a _; simp
  · intro t _
    rw [Finset.mem_coe, hmem]
    simp only [a4, a6]
    simp
    constructor <;> field_simp <;> ring
  · intro a ha
    rw [Finset.mem_coe, hmem] at ha
    obtain ⟨e4, e6⟩ := ha
    have f3 : a 3 = (((a 0 ^ 2 + 4 * a 1) ^ 2 - C4) / 24 - a 0 * a 2) / 2 := by
      rw [← e4]; field_simp; ring
    have h4' : a4 (a 0, a 1, a 2) = a 3 := f3.symm
    have f4 : a 4 = ((-(a 0 ^ 2 + 4 * a 1) ^ 3 + 36 * (a 0 ^ 2 + 4 * a 1) *
        (2 * a 3 + a 0 * a 2) - C6) / 216 - a 2 ^ 2) / 4 := by
      rw [← e6]; field_simp; ring
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact h4'
    · change a6 (a 0, a 1, a 2) = a 4
      simp only [a6, h4']
      exact f4.symm
  · intro t _; simp

end RamanujanPetersson
