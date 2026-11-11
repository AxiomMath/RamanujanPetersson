module
public import RamanujanPetersson.Modular.Deuring.ClassGroup.Cls
/-!
# Class groups: every class contains an invertible integral ideal

For a domain `O`, every unit fractional ideal `J` has the class in `ClassGroup O` of an integral
ideal `I` that is invertible: `I I' = (b)` for an integral ideal `I'` and some `b ≠ 0`.

## Main results

* `exists_invt_cls`: the class of a unit fractional ideal is the class of an invertible integral
  ideal.
-/

@[expose] public section

namespace RamanujanPetersson

open FractionalIdeal

variable {O : Type*} [CommRing O] [IsDomain O]

/-- For a unit fractional ideal `J` of a domain `O`, there is an invertible integral ideal `I`
whose class in `ClassGroup O` is the class of `J`. -/
theorem exists_invt_cls (J : (FractionalIdeal (nonZeroDivisors O) (FractionRing O))ˣ) :
    ∃ (I : Ideal O) (hI : Invt I), ClassGroup.mk (FractionRing O) J = hI.cls := by
  obtain ⟨a, aI, ha, hJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
    (J : FractionalIdeal (nonZeroDivisors O) (FractionRing O))
  have ha' : algebraMap O (FractionRing O) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 ha
  have hunit : IsUnit (algebraMap O (FractionRing O) a) := isUnit_iff_ne_zero.2 ha'
  set U : (FractionalIdeal (nonZeroDivisors O) (FractionRing O))ˣ :=
    J * toPrincipalIdeal O (FractionRing O) hunit.unit with hU
  have hUc : (U : FractionalIdeal (nonZeroDivisors O) (FractionRing O)) = aI := by
    rw [hU, Units.val_mul, coe_toPrincipalIdeal, hJ, mul_comm, ← mul_assoc,
      spanSingleton_mul_spanSingleton, hunit.unit_spec, mul_inv_cancel₀ ha', spanSingleton_one,
      one_mul]
  obtain ⟨b, bI, hb, hUi⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
    ((U⁻¹ : (FractionalIdeal (nonZeroDivisors O) (FractionRing O))ˣ) :
      FractionalIdeal (nonZeroDivisors O) (FractionRing O))
  have hb' : algebraMap O (FractionRing O) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 hb
  have hprod : aI * bI = Ideal.span {b} := by
    apply FractionalIdeal.coeIdeal_injective (K := FractionRing O)
    have h1 := U.mul_inv
    rw [hUi, hUc, mul_left_comm, ← coeIdeal_mul] at h1
    beta_reduce
    rw [coeIdeal_span_singleton]
    have h2 := congrArg (spanSingleton (nonZeroDivisors O) (algebraMap O (FractionRing O) b) * ·) h1
    rw [← mul_assoc, spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hb', spanSingleton_one,
      one_mul, mul_one] at h2
    exact h2
  have hI : Invt aI := ⟨bI, b, hb, hprod⟩
  refine ⟨aI, hI, ?_⟩
  have hUeq : hI.isUnit.unit = U := Units.ext (by rw [hI.isUnit.unit_spec, hUc])
  rw [Invt.cls, hUeq, ClassGroup.mk_eq_mk]
  refine ⟨hunit.unit, rfl⟩

end RamanujanPetersson
