module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs

/-!
# Multiplication by a scalar matrix `[sI]`

For `s ≥ 1`, the coefficient of `[sI] ξ` at `s • M` is the coefficient of `ξ` at `M`, and `[sI] ξ`
vanishes at matrices not divisible by `s`. Hence the support of `[sI] ξ` is `s` times the support
of `ξ`, and if `ξ` is supported on determinant `m`, then `[sI] ξ` is supported on determinant
`s² m`.

## Main results

* `support_hk_pScal_mul`: the support of `[sI] ξ` is the image of that of `ξ` under `M ↦ s • M`.
* `supportedDet_hk_pScal_mul`: `[sI] ξ` is supported on determinant `s² m`.
* `sum_support_hk_pScal_mul`: reindexing a sum over the support of `[sI] ξ`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- `(s·I) M = s • M`. -/
lemma pScal_mul (s : ℕ) (M : Mat2) : pScal s * M = (s : ℤ) • M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two]

/-- For `s ≥ 1`, the coefficient of `[sI] ξ` at `s • M` is the coefficient of `ξ` at `M`. -/
lemma coeff_hk_pScal_mul_smul (s : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) (M : Mat2) :
    (hk (pScal s) * ξ).coeff ((s : ℤ) • M) = ξ.coeff M := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_eq_mul_coeff M, one_mul]
  intro m' _
  rw [pScal_mul]
  exact ⟨fun h => smul_right_injective _ hs0 h, fun h => by rw [h]⟩

/-- The coefficient of `[sI] ξ` at a matrix not of the form `s • M` is `0`. -/
lemma coeff_hk_pScal_mul_of_not (s : ℕ) (ξ : HeckeAlg) (M' : Mat2)
    (h : ¬ ∃ M : Mat2, M' = (s : ℤ) • M) : (hk (pScal s) * ξ).coeff M' = 0 := by
  rw [hk, MonoidAlgebra.of_apply]
  exact MonoidAlgebra.single_mul_apply_of_not_exists_mul _ _ (by
    rintro ⟨d, hd⟩; exact h ⟨d, by rw [hd, pScal_mul]⟩)

/-- For `s ≥ 1`, the support of `[sI] ξ` is the image of the support of `ξ` under `M ↦ s • M`. -/
lemma support_hk_pScal_mul (s : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) :
    (hk (pScal s) * ξ).coeff.support = ξ.coeff.support.image (fun M => (s : ℤ) • M) := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  ext M'
  simp only [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro h
    by_cases hex : ∃ M : Mat2, M' = (s : ℤ) • M
    · obtain ⟨M, rfl⟩ := hex
      exact ⟨M, by rwa [← coeff_hk_pScal_mul_smul s hs], rfl⟩
    · exact absurd (coeff_hk_pScal_mul_of_not s ξ M' hex) h
  · rintro ⟨M, hM, rfl⟩
    rwa [coeff_hk_pScal_mul_smul s hs]

/-- For `s ≥ 1`, if `ξ` is supported on determinant `m`, then `[sI] ξ` is supported on determinant
`s² m`. -/
lemma supportedDet_hk_pScal_mul (s m : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) (h : SupportedDet m ξ) :
    SupportedDet (s ^ 2 * m) (hk (pScal s) * ξ) := by
  intro M' hM'
  rw [support_hk_pScal_mul s hs, Finset.mem_image] at hM'
  obtain ⟨M, hM, rfl⟩ := hM'
  rw [Matrix.det_fin_two] at *
  have := h M hM
  rw [Matrix.det_fin_two] at this
  push_cast
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← this]; ring

/-- For `s ≥ 1`: `∑_{M' ∈ supp([sI] ξ)} f M' (([sI] ξ)(M')) = ∑_{M ∈ supp ξ} f (s • M) (ξ(M))`. -/
lemma sum_support_hk_pScal_mul (s : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) {α : Type*} [AddCommMonoid α]
    (f : Mat2 → ℚ → α) :
    ∑ M' ∈ (hk (pScal s) * ξ).coeff.support, f M' ((hk (pScal s) * ξ).coeff M') =
      ∑ M ∈ ξ.coeff.support, f ((s : ℤ) • M) (ξ.coeff M) := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [support_hk_pScal_mul s hs, Finset.sum_image (fun a _ b _ h => smul_right_injective _ hs0 h)]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [coeff_hk_pScal_mul_smul s hs]

end RamanujanPeterssonGeneral
