module

public import RamanujanPetersson.Modular.ES.PZ.IdentTwelveCore

/-!
# Lemma 5(b) of Popa–Zagier

Popa–Zagier (arXiv:1711.00327), Lemma 5(b): eq. (12) and eq. (13) define the same function on
`±`-classes of integer matrices, `T̃ = -E + H + (X - SXS) + (Y - U²YU) + (Z - U²ZU)` with
`T̃ = T₁ - T₂ - T₃ - T₄`.

## Main results

* `pzFun_twelve_main`: the identity, as an identity of symmetrised coefficient functions.
-/

@[expose] public section

namespace RamanujanPetersson

/-- For every `N : Mat2`, `pzHat pzFun N` is the sum of `-pzHat pzE N + pzHat pzH N`,
`pzHat pzX N - pzHat pzX (S⁻¹NS⁻¹)`, `pzHat pzY N - pzHat pzY (U⁻²NU⁻¹)` and
`pzHat pzZ N - pzHat pzZ (U⁻²NU⁻¹)`. -/
theorem pzFun_twelve_main (N : Mat2) :
    pzHat pzFun (N) = -pzHat pzE (N) + pzHat pzH (N)
      + (pzHat pzX (N) - pzHat pzX (matSinv * N * matSinv))
      + (pzHat pzY (N) - pzHat pzY (matUinv * matUinv * N * matUinv))
      + (pzHat pzZ (N) - pzHat pzZ (matUinv * matUinv * N * matUinv)) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, N = !![a, b; c, d] := ⟨_, _, _, _, mat_mk N⟩
  have e0 : (matUinv * matUinv * !![a, b; c, d] * matUinv : Mat2) =
      !![(1) * b + (-1) * d, (-1) * a + (-1) * b + (1) * c + (1) * d; (1) * b,
      (-1) * a + (-1) * b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring
  have e1 : (matSinv * !![a, b; c, d] * matSinv : Mat2) =
      !![(-1) * d, (1) * c; (1) * b, (-1) * a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e2 : (!![a, b; c, d] : Mat2) = !![(1) * a, (1) * b; (1) * c, (1) * d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp []
  rw [e0, e1, e2]
  simp only [pzHat_pzFun_mk, pzHat_pzE_mk, pzHat_pzH_mk, pzHat_pzX_mk, pzHat_pzY_mk, pzHat_pzZ_mk]
  have s0 : sgOf ((1) * b + (-1) * d) ((-1) * a + (-1) * b + (1) * c +
      (1) * d) ((1) * b) ((-1) * a + (-1) * b) =
      ⟨Int.sign ((1) * b + (-1) * d), (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)),
      Int.sign ((1) * b), (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)),
      Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)),
      Int.sign ((1) * a + (1) * b + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | rfl | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s1 : sgOf ((-1) * d) ((1) * c) ((1) * b) ((-1) * a) =
      ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c), Int.sign ((1) * b), (-Int.sign ((1) * a)),
      (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * a + (1) * c + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * a + (1) * c)), Int.sign ((1) * a + (-1) * b + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | rfl | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s2 : sgOf ((1) * a) ((1) * b) ((1) * c) ((1) * d) =
      ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
      Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | rfl | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  rw [s0, s1, s2]
  exact pzFun_twelve_core a b c d

end RamanujanPetersson
