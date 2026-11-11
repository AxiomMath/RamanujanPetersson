module

public import RamanujanPetersson.Modular.Deuring.SupersingularMass.J
public import RamanujanPetersson.EllipticCurve.QuadraticTwistTrace

/-!
# The quadratic twist negates the trace and keeps `j`

Over a finite field of odd characteristic, the quadratic twist `y² = x³ + d²a x + d³b` of
`y² = x³ + ax + b` by a non-square `d` has the same `j`-invariant and the opposite trace of
Frobenius.

## Main results

* `SS3.exists_quadratic_twist`: every nonsingular `(a, b)` has a nonsingular `x` with
  `jShort x.1 x.2 = jShort a b` and `traceFrob (shortW x.1 x.2) = -traceFrob (shortW a b)`.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

/-- Over a finite field `F` with `2 ≠ 0`, for every nonsingular `y² = x³ + ax + b` there is a
nonsingular `shortW x.1 x.2` with the same `jShort` and trace of Frobenius
`-traceFrob (shortW a b)`. -/
theorem exists_quadratic_twist {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ jShort x.1 x.2 = jShort a b ∧
      traceFrob (shortW x.1 x.2) = -traceFrob (shortW a b) := by
  classical
  have hF : ringChar F ≠ 2 := by
    intro h0
    apply h2
    have : ((2 : ℕ) : F) = 0 := by
      rw [← h0]; exact ringChar.Nat.cast_ringChar
    simpa using this
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hF
  have hd0 : d ≠ 0 := by rintro rfl; exact hd ⟨0, by simp⟩
  have hD : 4 * (d ^ 2 * a) ^ 3 + 27 * (d ^ 3 * b) ^ 2 = d ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hD' : 4 * (d ^ 2 * a) ^ 3 + 27 * (d ^ 3 * b) ^ 2 ≠ 0 := by
    rw [hD]; exact mul_ne_zero (pow_ne_zero _ hd0) h
  refine ⟨(d ^ 2 * a, d ^ 3 * b), hD', ?_, ?_⟩
  · simp only [jShort]
    rw [hD]
    have e : 6912 * (d ^ 2 * a) ^ 3 = d ^ 6 * (6912 * a ^ 3) := by ring
    rw [e, mul_div_mul_left _ _ (pow_ne_zero _ hd0)]
  · have : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).IsElliptic := shortW_isElliptic h2 a b h
    have : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve F).IsElliptic :=
      shortW_isElliptic h2 _ _ hD'
    exact traceFrob_twist_short hF a b d hd

end RamanujanPetersson.SS3
