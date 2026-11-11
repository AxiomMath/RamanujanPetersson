module

public import RamanujanPetersson.Modular.ES.PZ.IdentB2Core

/-!
# Property (B), second half, pointwise

The coefficients of `T̃ (1 + U + U²)` modulo `±1` are invariant under left multiplication by `S`
(Popa–Zagier, Theorem 4(a)): with `T̃̂ = pzHat pzFun`,
`T̃̂(S⁻¹N) + T̃̂(S⁻¹NU⁻¹) + T̃̂(S⁻¹NU⁻²) = T̃̂(N) + T̃̂(NU⁻¹) + T̃̂(NU⁻²)` for every integer matrix
`N`.

## Main results

* `pzFun_B2_main`: this identity.
-/

@[expose] public section

namespace RamanujanPetersson

/-- `T̃̂(S⁻¹N) + T̃̂(S⁻¹NU⁻¹) + T̃̂(S⁻¹NU⁻²) = T̃̂(N) + T̃̂(NU⁻¹) + T̃̂(NU⁻²)` for every integer
matrix `N`, where `T̃̂ = pzHat pzFun`. -/
theorem pzFun_B2_main (N : Mat2) :
    pzHat pzFun (matSinv * N) + pzHat pzFun (matSinv * N * matUinv)
        + pzHat pzFun (matSinv * N * (matUinv * matUinv))
      = pzHat pzFun (N) + pzHat pzFun (N * matUinv) + pzHat pzFun (N * (matUinv * matUinv)) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, N = !![a, b; c, d] := ⟨_, _, _, _, mat_mk N⟩
  have e0 : (matSinv * !![a, b; c, d] * (matUinv * matUinv) : Mat2) =
      !![(-1) * c + (-1) * d, (1) * c; (1) * a + (1) * b, (-1) * a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matSinv, matU, matS, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  have e1 : (!![a, b; c, d] * (matUinv * matUinv) : Mat2) =
      !![(-1) * a + (-1) * b, (1) * a; (-1) * c + (-1) * d, (1) * c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e2 : (matSinv * !![a, b; c, d] * matUinv : Mat2) =
      !![(-1) * d, (1) * c + (1) * d; (1) * b, (-1) * a + (-1) * b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matSinv, matU, matS, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : (matSinv * !![a, b; c, d] : Mat2) = !![(1) * c, (1) * d; (-1) * a, (-1) * b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e4 : (!![a, b; c, d] * matUinv : Mat2) =
      !![(-1) * b, (1) * a + (1) * b; (-1) * d, (1) * c + (1) * d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e5 : (!![a, b; c, d] : Mat2) = !![(1) * a, (1) * b; (1) * c, (1) * d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp []
  rw [e0, e1, e2, e3, e4, e5]
  simp only [pzHat_pzFun_mk]
  have s0 : sgOf ((-1) * c + (-1) * d) ((1) * c) ((1) * a + (1) * b) ((-1) * a) =
      ⟨(-Int.sign ((1) * c + (1) * d)), Int.sign ((1) * c), Int.sign ((1) * a + (1) * b),
      (-Int.sign ((1) * a)), (-Int.sign ((1) * a + (1) * b + (1) * c + (1) * d)),
      Int.sign ((1) * a + (-1) * c + (-1) * d), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * a + (1) * b + (1) * c), (-Int.sign ((1) * a + (1) * c)),
      (-Int.sign ((1) * b + (1) * c + (1) * d))⟩ := by
    unfold sgOf
    congr 1 <;> first | rfl | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s1 : sgOf ((-1) * a + (-1) * b) ((1) * a) ((-1) * c + (-1) * d) ((1) * c) =
      ⟨(-Int.sign ((1) * a + (1) * b)), Int.sign ((1) * a), (-Int.sign ((1) * c + (1) * d)),
      Int.sign ((1) * c), (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)),
      (-Int.sign ((1) * a + (1) * b + (1) * c)), (-Int.sign ((1) * b + (1) * c)),
      Int.sign ((1) * a + (-1) * c + (-1) * d), (-Int.sign ((1) * a + (-1) * c)),
      (-Int.sign ((1) * a + (1) * b + (-1) * d))⟩ := by
    unfold sgOf
    congr 1 <;> first | rfl | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s2 : sgOf ((-1) * d) ((1) * c + (1) * d) ((1) * b) ((-1) * a + (-1) * b) =
      ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c + (1) * d), Int.sign ((1) * b),
      (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * b + (1) * d)),
      Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * a + (1) * b + (1) * c),
      Int.sign ((1) * b + (1) * c + (1) * d), (-Int.sign ((1) * a + (1) * b + (1) * c + (1) * d)),
      Int.sign ((1) * a + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | rfl | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s3 : sgOf ((1) * c) ((1) * d) ((-1) * a) ((-1) * b) =
      ⟨Int.sign ((1) * c), Int.sign ((1) * d), (-Int.sign ((1) * a)), (-Int.sign ((1) * b)),
      Int.sign ((1) * a + (1) * c), Int.sign ((1) * b + (1) * c),
      Int.sign ((1) * b + (1) * c + (1) * d), (-Int.sign ((1) * a + (-1) * d)),
      (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (1) * b + (1) * c)⟩ := by
    unfold sgOf
    congr 1 <;> first | rfl | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s4 : sgOf ((-1) * b) ((1) * a + (1) * b) ((-1) * d) ((1) * c + (1) * d) =
      ⟨(-Int.sign ((1) * b)), Int.sign ((1) * a + (1) * b), (-Int.sign ((1) * d)),
      Int.sign ((1) * c + (1) * d), (-Int.sign ((1) * b + (-1) * d)),
      (-Int.sign ((1) * b + (1) * c + (1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d),
      Int.sign ((1) * a + (1) * b + (-1) * d),
      (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), (-Int.sign ((1) * b + (1) * c))⟩ := by
    unfold sgOf
    congr 1 <;> first | rfl | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s5 : sgOf ((1) * a) ((1) * b) ((1) * c) ((1) * d) =
      ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
      Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | rfl | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  rw [s0, s1, s2, s3, s4, s5]
  exact pzFun_B2_core a b c d

end RamanujanPetersson
