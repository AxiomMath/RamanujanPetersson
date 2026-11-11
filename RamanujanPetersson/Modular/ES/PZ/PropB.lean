module

public import RamanujanPetersson.Modular.ES.PZ.Element

/-!
# Property (B) for `T̃_n`

In `R = ℚ[M₂(ℤ)]` modulo `±1`, `ξ (1 + S) ∈ (1 + U + U²) R` iff `ξ (1 + S)` is invariant under left
multiplication by `U` (`U³ = ±1`), and `ξ (1 + U + U²) ∈ (1 + S) R` iff it is invariant under `S`.
Hence (B) for `T̃_n` is the pair of pointwise identities `pzFun_B1`, `pzFun_B2`.

## Main results

* `propB_of_pointwise`: property (B) for `ξ` from the two invariances of its coefficients.
* `pzElem_propB`: the Popa–Zagier element `pzElem n hn` satisfies property (B).
-/

@[expose] public section

namespace RamanujanPetersson

/-- Property (B) holds for `ξ` if, written in terms of `hcFun ξ`, the coefficients of `ξ (1 + S)`
are invariant under left multiplication by `U` (`h1`) and those of `ξ (1 + U + U²)` under left
multiplication by `S` (`h2`). -/
theorem propB_of_pointwise (ξ : HeckeAlg)
    (h1 : ∀ N, hcFun ξ (matUinv * N) + hcFun ξ (matUinv * N * matSinv)
      = hcFun ξ N + hcFun ξ (N * matSinv))
    (h2 : ∀ N, hcFun ξ (matSinv * N) + hcFun ξ (matSinv * N * matUinv)
        + hcFun ξ (matSinv * N * (matUinv * matUinv))
      = hcFun ξ N + hcFun ξ (N * matUinv) + hcFun ξ (N * (matUinv * matUinv))) :
    PropB ξ := by
  have hS := det_matS
  have hU := det_matU
  have hUU : (matU * matU).det = 1 := by rw [Matrix.det_mul, hU]; simp
  have aUU : (matU * matU).adjugate = matUinv * matUinv := by
    rw [Matrix.adjugate_mul_distrib]
  have hsm : ∀ (c : ℚ) (x : HeckeAlg) (M : Mat2), hcFun (c • x) M = c * hcFun x M := by
    intro c x M
    simp only [hcFun, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; ring
  have hone : ∀ (x : HeckeAlg) (M : Mat2), hcFun (1 * x) M = hcFun x M := by
    intro x M; rw [one_mul]
  constructor
  · refine ⟨(1/3 : ℚ) • (ξ * (1 + hk matS)), ?_⟩
    rw [pmEq_iff]
    intro N
    have hg : ∀ M, hcFun (ξ * (1 + hk matS)) M = hcFun ξ M + hcFun ξ (M * matSinv) := by
      intro M
      rw [mul_add, mul_one, hcFun_add, hcFun_mul_hk _ hS]
    have hi := h1
    have e1 := hi N
    have e2 := hi (matUinv * N)
    simp only [← hg] at e1 e2
    rw [← Matrix.mul_assoc] at e2
    have ex : (1 + hk matU + hk (matU * matU)) * ((1/3 : ℚ) • (ξ * (1 + hk matS)))
        = (1/3 : ℚ) • (ξ * (1 + hk matS)) + hk matU * ((1/3 : ℚ) • (ξ * (1 + hk matS)))
          + hk (matU * matU) * ((1/3 : ℚ) • (ξ * (1 + hk matS))) := by
      rw [add_mul, add_mul, one_mul]
    rw [ex, hcFun_add, hcFun_add, hcFun_hk_mul _ hU, hcFun_hk_mul _ hUU, aUU, hsm, hsm, hsm]
    linarith
  · refine ⟨(1/2 : ℚ) • (ξ * (1 + hk matU + hk (matU * matU))), ?_⟩
    rw [pmEq_iff]
    intro N
    have hg : ∀ M, hcFun (ξ * (1 + hk matU + hk (matU * matU))) M
        = hcFun ξ M + hcFun ξ (M * matUinv) + hcFun ξ (M * (matUinv * matUinv)) := by
      intro M
      rw [mul_add, mul_add, mul_one, hcFun_add, hcFun_add, hcFun_mul_hk _ hU,
        hcFun_mul_hk _ hUU, aUU]
    have e1 := h2 N
    simp only [← hg] at e1
    have ex : (1 + hk matS) * ((1/2 : ℚ) • (ξ * (1 + hk matU + hk (matU * matU))))
        = (1/2 : ℚ) • (ξ * (1 + hk matU + hk (matU * matU)))
          + hk matS * ((1/2 : ℚ) • (ξ * (1 + hk matU + hk (matU * matU)))) := by
      rw [add_mul, one_mul]
    rw [ex, hcFun_add, hcFun_hk_mul _ hS, hsm, hsm]
    linarith

/-- The Popa–Zagier element `T̃_n = pzElem n hn` satisfies property (B). -/
theorem pzElem_propB (n : ℕ) (hn : 1 ≤ n) : PropB (pzElem n hn) := by
  have dU : matUinv.det = 1 := by rw [Matrix.det_adjugate]; simp [det_matU]
  have dS : matSinv.det = 1 := by rw [Matrix.det_adjugate]; simp [det_matS]
  refine propB_of_pointwise _ (fun N => ?_) (fun N => ?_)
  · simp only [hcFun_pzElem, Matrix.det_mul, dU, dS, one_mul, mul_one]
    split_ifs
    · exact pzFun_B1 N
    · simp
  · simp only [hcFun_pzElem, Matrix.det_mul, dU, dS, one_mul, mul_one]
    split_ifs
    · exact pzFun_B2 N
    · simp

end RamanujanPetersson
