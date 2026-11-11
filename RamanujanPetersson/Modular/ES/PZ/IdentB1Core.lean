module

public import RamanujanPetersson.Modular.ES.PZ.SignHat

/-!
# Property (B), first half, in sign-vector form

For `N = [[a, b], [c, d]]`, the identity
`pzHat pzFun (U⁻¹N) + pzHat pzFun (U⁻¹NS⁻¹) = pzHat pzFun N + pzHat pzFun (NS⁻¹)` with each term
written as `pzFunH` of the sign vector `sgOf` of the entries of the matrix, for all integers
`a, b, c, d`.

## Main results

* `pzFun_B1_core`: this identity.
-/

@[expose] public section

namespace RamanujanPetersson

set_option maxHeartbeats 1000000 in
-- the case split over the signs of the twelve linear forms below needs more than the default
/-- The identity `pzHat pzFun (U⁻¹N) + pzHat pzFun (U⁻¹NS⁻¹) = pzHat pzFun N + pzHat pzFun (NS⁻¹)`
for `N = [[a, b], [c, d]]`, with each term written as `pzFunH` of the sign vector of the entries of
the matrix. -/
theorem pzFun_B1_core (a b c d : ℤ) :
    pzFunH ⟨Int.sign ((1) * c), Int.sign ((1) * d), (-Int.sign ((1) * a + (-1) * c)),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a),
        Int.sign ((1) * b + (1) * c + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * b)),
        Int.sign ((1) * a + (1) * b + (-1) * d)⟩ +
        pzFunH ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c), Int.sign ((1) * b + (-1) * d),
        (-Int.sign ((1) * a + (-1) * c)), (-Int.sign ((1) * b)),
        Int.sign ((1) * a + (-1) * c + (-1) * d), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * b + (1) * c + (-1) * d), (-Int.sign ((1) * a)),
        Int.sign ((1) * a + (-1) * b + (-1) * c)⟩
      = pzFunH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ +
          pzFunH ⟨(-Int.sign ((1) * b)), Int.sign ((1) * a), (-Int.sign ((1) * d)),
          Int.sign ((1) * c), (-Int.sign ((1) * b + (-1) * d)), (-Int.sign ((1) * b + (1) * c)),
          Int.sign ((1) * a + (-1) * b + (-1) * c), Int.sign ((1) * a + (-1) * d),
          (-Int.sign ((1) * a + (-1) * c)), (-Int.sign ((1) * b + (1) * c + (-1) * d))⟩ := by
  rcases lt_trichotomy (((1) * c : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy (((1) * d : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c + (-1) * d : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * b + (-1) * c : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)

end RamanujanPetersson
