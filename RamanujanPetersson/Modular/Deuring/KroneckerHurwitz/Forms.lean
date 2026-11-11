module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.FormsPw
public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Sums
public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.SqCount

/-!
# Kronecker–Hurwitz relation: `H(4N - t²)` as a sum over reduced forms

For every integer `t`, `hurwitz (4N - t²)` is the sum of `hurwitzWeight a b c` over the reduced
forms `[a, b, c]` with `4ac - b² = 4N - t²`, all of which lie in the box `BIG N`, plus `-1/12` when
`t² = 4N`.

## Main definitions

* `KH.BIG`: the box `[1, 4N] × [-4N, 4N] × [1, 4N]`.
* `KH.Pred`: `[a, b, c]` is reduced and `4ac - b² = 4N - t²`.

## Main results

* `KH.red_bounds`: the bounds `3a, 3c ≤ 4ac - b²`, `|b| ≤ a`, `0 < a ≤ c` for a reduced form.
* `KH.hurwitz_eq`: `hurwitz (4N - t²)` is the sum of `hurwitzWeight` over the forms of `BIG N`
  satisfying `Pred N t`, plus `-1/12` if `t² = 4N`.
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset

/-- A reduced form `[a, b, c]` satisfies `3a ≤ 4ac - b²`, `3c ≤ 4ac - b²`, `|b| ≤ a`, `0 < a` and
`a ≤ c`. -/
theorem red_bounds {a b c : ℤ} (h : IsReducedForm a b c) :
    3 * a ≤ 4 * a * c - b ^ 2 ∧ 3 * c ≤ 4 * a * c - b ^ 2 ∧ |b| ≤ a ∧ 0 < a ∧ a ≤ c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  have hb : b ^ 2 ≤ a ^ 2 := by
    have := sq_abs b
    nlinarith [abs_nonneg b]
  refine ⟨by nlinarith, by nlinarith, h2, h1, h3⟩

/-- The box `[1, 4N] × [-4N, 4N] × [1, 4N]`, which contains every reduced form `[a, b, c]` with
`4ac - b² ≤ 4N`. -/
def BIG (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc 1 (4 * (N : ℤ)) ×ˢ Icc (-(4 * (N : ℤ))) (4 * N) ×ˢ Icc 1 (4 * (N : ℤ))

/-- `Pred N t (a, b, c)`: `[a, b, c]` is a reduced form with `4ac - b² = 4N - t²`. -/
def Pred (N : ℕ) (t : ℤ) (y : ℤ × ℤ × ℤ) : Prop :=
  IsReducedForm y.1 y.2.1 y.2.2 ∧ 4 * y.1 * y.2.2 - y.2.1 ^ 2 = 4 * (N : ℤ) - t ^ 2

/-- `Pred N t` is decidable. -/
instance (N : ℕ) (t : ℤ) : DecidablePred (Pred N t) := fun y => by unfold Pred; infer_instance

/-- `hurwitz (4N - t²)` is the sum of `hurwitzWeight a b c` over the `(a, b, c) ∈ BIG N` with
`Pred N t (a, b, c)`, plus `-1/12` if `t² = 4N`. -/
theorem hurwitz_eq (N : ℕ) (t : ℤ) :
    hurwitz (4 * (N : ℤ) - t ^ 2) =
      (∑ y ∈ (BIG N).filter (Pred N t), hurwitzWeight y.1 y.2.1 y.2.2) +
        (if t * t = 4 * (N : ℤ) then -1 / 12 else 0) := by
  by_cases hD : 4 * (N : ℤ) - t ^ 2 = 0
  · have h0 : (BIG N).filter (Pred N t) = ∅ := by
      refine filter_eq_empty_iff.2 (fun y _ hy => ?_)
      obtain ⟨hr, he⟩ := hy
      have := (red_bounds hr).1
      have := (red_bounds hr).2.2.2.1
      omega
    rw [h0, sum_empty, zero_add, hurwitz, ite_eq_left hD, ite_eq_left (by nlinarith)]
  · have htt : ¬ t * t = 4 * (N : ℤ) := fun h => hD (by nlinarith)
    rw [ite_eq_right htt, add_zero, hurwitz, ite_eq_right hD]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [mem_filter, mem_product, mem_Icc, Pred, BIG]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, hr, he⟩
      have := sq_nonneg t
      refine ⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩, ⟨h5, by omega⟩⟩, hr, he⟩
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, hr, he⟩
      have hb := red_bounds hr
      have := abs_le.1 hb.2.2.1
      refine ⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩, ⟨h5, by omega⟩⟩, hr, he⟩

end RamanujanPetersson.KH
