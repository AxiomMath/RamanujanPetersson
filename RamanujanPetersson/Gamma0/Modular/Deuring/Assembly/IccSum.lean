module

public import RamanujanPetersson.Modular.Deuring.PrimForms

/-!
# Integer- and natural-indexed interval sums

## Main results

* `sum_Icc_int_eq_nat`: a sum over the integers `f ∈ [1, X]` equals the sum over the natural
  numbers `f ∈ [1, X.toNat]`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open Finset

/-- A sum over `f ∈ [1, X] ⊂ ℤ` equals the sum over `f ∈ [1, X.toNat] ⊂ ℕ`. -/
theorem sum_Icc_int_eq_nat {R : Type*} [AddCommMonoid R] (X : ℤ) (P : ℤ → Prop)
    [DecidablePred P] (G : ℤ → R) :
    ∑ f ∈ Icc (1 : ℤ) X with P f, G f = ∑ f ∈ (Icc 1 X.toNat).filter (fun f : ℕ => P (f : ℤ)), G (f : ℤ) := by
  refine Finset.sum_nbij' (fun z => z.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_Icc] at hz ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : ((z.toNat : ℕ) : ℤ) = z := by omega
    rw [this]; exact hz.2
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · intro z hz
    simp only [mem_filter, mem_Icc] at hz
    omega
  · intro n hn; simp
  · intro z hz
    simp only [mem_filter, mem_Icc] at hz
    have : ((z.toNat : ℕ) : ℤ) = z := by omega
    simp [this]

end RamanujanPeterssonGeneral
