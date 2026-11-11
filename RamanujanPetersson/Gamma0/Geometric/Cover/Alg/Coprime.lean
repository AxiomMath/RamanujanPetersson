module

public import Mathlib

/-!
# Comaximality and units can be tested on fields

## Main results

* `isCoprime_of_forall_field`: two polynomials over `R` with no common root in any field receiving
  `R` are comaximal.
* `isUnit_of_forall_field`: an element of `R` that is nonzero in every field receiving `R` is a
  unit.
-/

@[expose] public noncomputable section

open Polynomial

namespace RamanujanPeterssonGeneral

/-- Two polynomials with no common root in any field receiving `R` are comaximal. -/
theorem isCoprime_of_forall_field {R : Type} [CommRing R] (f g : R[X])
    (h : ∀ (L : Type) [Field L] (ν : R →+* L) (x : L), eval₂ ν x f = 0 → eval₂ ν x g = 0 → False) :
    IsCoprime f g := by
  by_contra hc
  have hne : Ideal.span {f, g} ≠ ⊤ := by
    intro htop
    have : (1 : R[X]) ∈ Ideal.span {f, g} := htop ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp this
    exact hc ⟨a, b, hab⟩
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  letI := Ideal.Quotient.field m
  have hf : f ∈ m := hle (Ideal.subset_span (by simp))
  have hg : g ∈ m := hle (Ideal.subset_span (by simp))
  let ν : R →+* R[X] ⧸ m := (Ideal.Quotient.mk m).comp C
  have key : ∀ q : R[X], Ideal.Quotient.mk m q = eval₂ ν (Ideal.Quotient.mk m X) q := fun q => by
    have := Polynomial.hom_eval₂ q C (Ideal.Quotient.mk m) X
    rwa [Polynomial.eval₂_C_X] at this
  exact h (R[X] ⧸ m) ν (Ideal.Quotient.mk m X)
    ((key f).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hf))
    ((key g).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hg))

/-- An element that is nonzero in every field receiving `R` is a unit. -/
theorem isUnit_of_forall_field {R : Type} [CommRing R] (r : R)
    (h : ∀ (L : Type) [Field L] (ν : R →+* L), ν r ≠ 0) : IsUnit r := by
  by_contra hr
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {r}) (by
    rwa [Ne, Ideal.span_singleton_eq_top])
  letI := Ideal.Quotient.field m
  exact h (R ⧸ m) (Ideal.Quotient.mk m)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_span_singleton_self r)))

end RamanujanPeterssonGeneral
