module

public import RamanujanPetersson.Modular.ES.PZ.SignHat

/-!
# Lemma 5(b) of Popa–Zagier on sign vectors

The identity `pzFun_twelve_main` at `N = [[a, b], [c, d]]`, with each symmetrised coefficient
function `pzHat f M` replaced by its sign-vector form (`pzFunH`, `pzEH`, `pzHH`, `pzXH`, `pzYH`,
`pzZH`) at the sign vector of `M`, written out as signs of linear forms in `a, b, c, d`.

## Main results

* `pzFun_twelve_core`: the sign-vector form of `pzFun_twelve_main`.
-/

@[expose] public section

namespace RamanujanPetersson

set_option maxHeartbeats 20000000 in
-- the case split over the signs of the eighteen linear forms below needs more than the default
/-- For all `a b c d : ℤ` and `N = [[a, b], [c, d]]`, with each function evaluated at the sign
vector of the indicated matrix: `pzFunH (N)` is the sum of `-pzEH (N) + pzHH (N)`,
`pzXH (N) - pzXH (S⁻¹NS⁻¹)`, `pzYH (N) - pzYH (U⁻²NU⁻¹)` and `pzZH (N) - pzZH (U⁻²NU⁻¹)`. Each sign
vector is written out as the signs `Int.sign` (or their negatives) of the ten linear forms of
`sgOf` in `a, b, c, d`. -/
theorem pzFun_twelve_core (a b c d : ℤ) :
    pzFunH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
        Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ =
        -pzEH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
        Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ +
        pzHH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
        Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩
      + (pzXH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)),
          Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzXH ⟨(-Int.sign ((1) * d)),
          Int.sign ((1) * c), Int.sign ((1) * b), (-Int.sign ((1) * a)),
          (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * c + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * a + (1) * c)), Int.sign ((1) * a + (-1) * b + (-1) * d)⟩)
      + (pzYH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)),
          Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzYH ⟨Int.sign ((1) * b + (-1) * d),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), Int.sign ((1) * b),
          (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)),
          Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)),
          Int.sign ((1) * a + (1) * b + (-1) * d)⟩)
      + (pzZH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)),
          Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzZH ⟨Int.sign ((1) * b + (-1) * d),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), Int.sign ((1) * b),
          (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)),
          Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)),
          Int.sign ((1) * a + (1) * b + (-1) * d)⟩) := by
  rcases lt_trichotomy (((1) * a : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy (((1) * b : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy (((1) * c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * d : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c + (-1) * d : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * b + (-1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (2) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)

end RamanujanPetersson
