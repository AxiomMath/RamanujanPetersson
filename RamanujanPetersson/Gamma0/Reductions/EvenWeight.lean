module

public import RamanujanPetersson.Gamma0.Defs
public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Cusp forms of odd weight on `Γ₀(N)` vanish

Since `-1 ∈ Γ₀(N)`, every cusp form of odd weight on `Γ₀(N)` is zero.

## Main results

* `even_of_ne_zero`: a nonzero cusp form on `Γ₀(N)` has even weight.
* `ne_zero_of_coeff_one`: a cusp form with `coeff f 1 = 1` is nonzero.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open CongruenceSubgroup

/-- A nonzero cusp form of weight `k` on `Γ₀(N)` has `k` even. -/
theorem even_of_ne_zero {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (hf : f ≠ 0) : Even k := by
  by_contra hk
  have hodd : Odd k := Int.not_even_iff_odd.mp hk
  have hneg : (-1 : GL (Fin 2) ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
    refine ⟨-1, ?_, ?_⟩
    · simp [Gamma0_mem]
    · ext <;> simp
  apply hf
  have h := ModularForm.eq_zero_of_neg_one_mem hneg hodd (f : ModularForm (Gamma0 N) k)
  ext z
  have := congrArg (fun g : ModularForm (Gamma0 N) k => g z) h
  simpa using this

/-- A cusp form on `Γ₀(N)` with `coeff f 1 = 1` is nonzero. -/
theorem ne_zero_of_coeff_one {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (h₁ : coeff f 1 = 1) :
    f ≠ 0 := by
  rintro rfl
  simp [coeff, UpperHalfPlane.qExpansion_zero] at h₁

end RamanujanPeterssonGeneral
