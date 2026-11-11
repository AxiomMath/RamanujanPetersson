module

public import RamanujanPetersson.Nebentypus.BranchBasic
public import RamanujanPetersson.Nebentypus.Parity
public import RamanujanPetersson.Nebentypus.ParitySymbols

/-!
# The value at `-1` of the nebentypus of a nonzero cusp form

If `f` is a nonzero cusp form of weight `k` with nebentypus `χ`, the action of `-1 ∈ Γ₀(N)` on `f`
forces `χ(-1) = (-1)^k`. In weight `k = w + 2` this is the scalar `centralScalar w = (-1)^w` by
which `-1` acts on polynomials of degree at most `w`.

## Main results

* `character_neg_one_eq_weight_sign`: `χ (-1) = (-1) ^ (-k)` for a nonzero cusp form of weight `k`
  with nebentypus `χ`.
* `character_neg_one_eq_centralScalar`: `χ (-1) = centralScalar w` in weight `w + 2`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- If a cusp form of weight `k` with nebentypus `χ` is nonzero, then `χ (-1) = (-1) ^ (-k)`. -/
theorem character_neg_one_eq_weight_sign
    {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ)
    (hf : f.toCuspForm ≠ 0) :
    χ (-1) = ((-1 : ℂ) ^ (-k)) := by
  have hex : ∃ z : UpperHalfPlane, f.toCuspForm z ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    ext z
    simpa using h z
  obtain ⟨z, hz⟩ := hex
  have hneb :=
    congrFun (f.nebentypus (-1) (by simp [Gamma0])) z
  rw [neg_one_slash] at hneb
  simp only [Pi.smul_apply, smul_eq_mul] at hneb
  simpa using (mul_right_cancel₀ hz hneb).symm

/-- If a cusp form of weight `w + 2` with nebentypus `χ` is nonzero, then
`χ (-1) = centralScalar w`. -/
theorem character_neg_one_eq_centralScalar
    {N : ℕ} {χ : DirichletCharacter ℂ N}
    (w : ℕ)
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hf : f.toCuspForm ≠ 0) :
    χ (-1) = centralScalar w := by
  rw [character_neg_one_eq_weight_sign f hf]
  unfold centralScalar
  rw [neg_one_zpow_eq_ite, neg_one_pow_eq_ite]
  congr 1
  apply propext
  constructor
  · rintro ⟨a, ha⟩
    have hi : Even (w : ℤ) := by
      refine ⟨-a - 1, ?_⟩
      omega
    exact_mod_cast hi
  · rintro ⟨a, rfl⟩
    refine ⟨-(a : ℤ) - 1, ?_⟩
    push_cast
    ring

end RamanujanPeterssonNebentypus
