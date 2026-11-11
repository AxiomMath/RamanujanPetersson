module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.Invertible

/-!
# Class groups: classes of invertible integral ideals

An integral ideal `I` of a domain `O` is invertible when `I J = (x)` for some integral ideal `J`
and some `x ≠ 0`. Such an ideal is a unit fractional ideal, so it has a class in `ClassGroup O`.

## Main definitions

* `Invt`: `I J = (x)` for some integral ideal `J` and some `x ≠ 0`.
* `Invt.cls`: the class of an invertible integral ideal in `ClassGroup O`.

## Main results

* `Invt.isUnit`: an invertible integral ideal is a unit fractional ideal.
* `Invt.cls_eq_iff`: `I`, `I'` have the same class iff `(x) I = (y) I'` for some `x, y ≠ 0`.
-/

@[expose] public section

namespace RamanujanPetersson

open FractionalIdeal

variable {O : Type*} [CommRing O] [IsDomain O]

/-- An integral ideal is invertible if some multiple of it by an ideal is principal and nonzero:
`I J = (x)` for some integral ideal `J` and some `x ≠ 0`. -/
def Invt (I : Ideal O) : Prop := ∃ (J : Ideal O) (x : O), x ≠ 0 ∧ I * J = Ideal.span {x}

/-- An invertible integral ideal is a unit in the fractional ideals of `O`. -/
theorem Invt.isUnit {I : Ideal O} (h : Invt I) :
    IsUnit (I : FractionalIdeal (nonZeroDivisors O) (FractionRing O)) := by
  obtain ⟨J, x, hx, hIJ⟩ := h
  refine IsUnit.of_mul_eq_one
    (spanSingleton (nonZeroDivisors O) (algebraMap O (FractionRing O) x)⁻¹ *
      (J : FractionalIdeal (nonZeroDivisors O) (FractionRing O))) ?_
  have hx' : algebraMap O (FractionRing O) x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 hx
  rw [mul_left_comm, ← coeIdeal_mul, hIJ, coeIdeal_span_singleton,
    spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hx', spanSingleton_one]

/-- The class in `ClassGroup O` of an invertible integral ideal. -/
noncomputable def Invt.cls {I : Ideal O} (h : Invt I) : ClassGroup O :=
  ClassGroup.mk (FractionRing O) h.isUnit.unit

/-- Invertible integral ideals `I`, `I'` have the same class iff `(x) I = (y) I'` for some nonzero
`x, y ∈ O`. -/
theorem Invt.cls_eq_iff {I I' : Ideal O} (h : Invt I) (h' : Invt I') :
    h.cls = h'.cls ↔ ∃ x y : O, x ≠ 0 ∧ y ≠ 0 ∧ Ideal.span {x} * I = Ideal.span {y} * I' :=
  ClassGroup.mk_eq_mk_of_coe_ideal h.isUnit.unit_spec h'.isUnit.unit_spec

end RamanujanPetersson
