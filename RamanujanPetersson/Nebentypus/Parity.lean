module

public import RamanujanPetersson.CuspFormCoeff

/-!
# The weight and the nebentypus have the same parity

The matrix `-1 ∈ SL(2, ℤ)` acts in weight `k` by the scalar `(-1)^(-k)`. For a cusp form `f` with
nebentypus `χ` and `a₁(f) = 1`, comparing this with `f ∣[k] (-1) = χ(-1) f` gives
`(-1)^(-k) = χ(-1)`: an even character forces an even weight, an odd character an odd weight.

## Main results

* `neg_one_slash`: `f ∣[k] (-1) = (-1) ^ (-k) • f`.
* `parity_scalar_eq`: `(-1) ^ (-k) = χ (-1)` for a `HolomorphicNewform` of weight `k` and
  nebentypus `χ`.
* `even_weight_of_even_character`, `odd_weight_of_odd_character`: the weight has the parity of the
  character.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

open ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- The weight `k` slash action of `-1 ∈ SL(2, ℤ)` is multiplication by `(-1) ^ (-k)`. -/
lemma neg_one_slash (f : UpperHalfPlane → ℂ) (k : ℤ) :
    (f ∣[k] (-1 : SL(2, ℤ))) = ((-1 : ℂ) ^ (-k)) • f := by
  ext z
  simp [ModularForm.SL_slash_apply, UpperHalfPlane.denom, mul_comm]

/-- For a `HolomorphicNewform` `f` of weight `k` and nebentypus `χ`, `(-1) ^ (-k) = χ (-1)`. -/
lemma parity_scalar_eq {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : HolomorphicNewform N k χ) :
    ((-1 : ℂ) ^ (-k)) = χ (-1) := by
  have hf0 : f.toCuspForm ≠ 0 := by
    intro hf
    have h1 := f.normalized
    rw [hf] at h1
    change (qExpansion 1 (0 : UpperHalfPlane → ℂ)).coeff 1 = 1 at h1
    simp [UpperHalfPlane.qExpansion_zero] at h1
  have hex : ∃ z : UpperHalfPlane, f.toCuspForm z ≠ 0 := by
    by_contra h
    push Not at h
    apply hf0
    ext z
    simpa using h z
  obtain ⟨z, hz⟩ := hex
  have hneb := congrFun (f.nebentypus (-1) (by simp [Gamma0])) z
  rw [neg_one_slash] at hneb
  simp only [Pi.smul_apply, smul_eq_mul] at hneb
  simpa [mul_left_cancel₀ hz] using (mul_right_cancel₀ hz hneb)

/-- If a `HolomorphicNewform` of weight `k` has an even nebentypus, then `k` is even. -/
lemma even_weight_of_even_character {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : HolomorphicNewform N k χ) (hχ : χ.Even) : Even k := by
  rcases Int.even_or_odd k with hk | hk
  · exact hk
  · have h := parity_scalar_eq f
    rw [hχ, hk.neg.neg_one_zpow] at h
    norm_num at h

/-- If a `HolomorphicNewform` of weight `k` has an odd nebentypus, then `k` is odd. -/
lemma odd_weight_of_odd_character {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : HolomorphicNewform N k χ) (hχ : χ.Odd) : Odd k := by
  rcases Int.even_or_odd k with hk | hk
  · have h := parity_scalar_eq f
    rw [hχ, hk.neg.neg_one_zpow] at h
    norm_num at h
  · exact hk

end RamanujanPeterssonNebentypus
