module

public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import RamanujanPetersson.Modular.Deuring.ClassGroup.Count
public import Mathlib.RingTheory.ClassGroup.Basic

/-!
# Class numbers of imaginary quadratic orders as numbers of reduced forms

Let `O` be a domain, free over `ℤ` with basis `{1, ω}`, `ω² = sω - m`, discriminant
`d = s² - 4m < 0`. Then `#Cl(O) = h(d)`, the number of primitive reduced forms of discriminant `d`
(`4ac - b² = -d`). Classical correspondence (Cox, *Primes of the form x² + ny²*, Thm 7.7 for
orders; Buell, *Binary quadratic forms*, §6): an invertible ideal `𝔞` with oriented basis `(α, β)`
gives `N(xα + yβ)/N(𝔞)`; invertible ideals of a quadratic order are the proper ones; reduction
picks one form per class.

## Main results

* `card_classGroup_eq_primFormCount`: `#Cl(O) = h(d)`, the number of primitive reduced forms
  `[a, b, c]` with `4ac - b² = -d`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- `#Cl(O) = h(d)` for an imaginary quadratic order `O = ℤ[ω]`: if `O` is a domain with `ℤ`-basis
`{1, ω}`, `ω² = sω - m` and `d = s² - 4m < 0`, then `#ClassGroup O` is `primFormCount (4m - s²)`.
-/
theorem card_classGroup_eq_primFormCount (O : Type*) [CommRing O] [IsDomain O] (ω : O)
    (s m : ℤ) (hbasis : ∀ z : O, ∃! uv : ℤ × ℤ, z = (uv.1 : O) + (uv.2 : O) * ω)
    (hω : ω ^ 2 = (s : O) * ω - (m : O)) (hd : s ^ 2 - 4 * m < 0) :
    Nat.card (ClassGroup O) = primFormCount (4 * m - s ^ 2) := by
  let Q : QOrd O := ⟨ω, s, m, hbasis, hω, hd⟩
  have h1 := Q.card_classGroup_eq_redPrim
  rw [h1]
  unfold QOrd.redPrim primFormCount redForms_hz
  rw [Finset.filter_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, and_assoc]
  exact Iff.rfl

end RamanujanPetersson
