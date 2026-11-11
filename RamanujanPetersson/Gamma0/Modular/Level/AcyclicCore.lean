module

public import RamanujanPetersson.Gamma0.Modular.Level.PMQuot

/-!
# Acyclicity of `ℚ[ℳ_m]` for the left action of `PSL₂(ℤ)`

Let `ℳ_m` be the set of integer matrices of determinant `m`. Popa–Zagier, Lemma 2: for `m ≥ 1`, if
`z ∈ ℚ[ℳ_m]` is killed modulo `±1` by left multiplication with `1 + S` and with `1 + U + U²`, then
`z ≡ 0` modulo `±1`. For `m ≠ 0`, a function `a` on `ℳ_m` with finitely many nonzero values and
`a(M) = a(TM) + a(T'M)`, `T' = [[1, 0], [1, 1]]`, vanishes.

## Main definitions

* `matL`: the matrix `T' = [[1, 0], [1, 1]]`.
* `entSum g`: the sum of the entries of `g`.

## Main results

* `descent`: for `m ≠ 0`, a function `a` on the integer matrices that has finitely many nonzero
  values on `ℳ_m` and satisfies `a(M) = a(TM) + a(T'M)` on `ℳ_m` vanishes on `ℳ_m`.
* `acyc_aux`: Popa–Zagier, Lemma 2, as stated above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- The matrix `T' = [[1, 0], [1, 1]]`. -/
def matL : Mat2 := !![1, 0; 1, 1]

/-- The sum of the entries of `g`. -/
def entSum (g : Mat2) : ℤ := g 0 0 + g 0 1 + g 1 0 + g 1 1

/-- `entSum (T * g) = entSum g + g 1 0 + g 1 1`. -/
theorem entSum_T_mul (g : Mat2) : entSum (matT * g) = entSum g + g 1 0 + g 1 1 := by
  simp [entSum, matT, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `entSum (T' * g) = entSum g + g 0 0 + g 0 1`. -/
theorem entSum_L_mul (g : Mat2) : entSum (matL * g) = entSum g + g 0 0 + g 0 1 := by
  simp [entSum, matL, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- If `g` has nonnegative entries, then so does `T * g`. -/
theorem T_mul_nonneg {g : Mat2} (hg : ∀ i j, 0 ≤ g i j) : ∀ i j, 0 ≤ (matT * g) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matT, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [hg 0 0, hg 0 1, hg 1 0, hg 1 1]

/-- If `g` has nonnegative entries, then so does `T' * g`. -/
theorem L_mul_nonneg {g : Mat2} (hg : ∀ i j, 0 ≤ g i j) : ∀ i j, 0 ≤ (matL * g) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matL, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [hg 0 0, hg 0 1, hg 1 0, hg 1 1]

/-- `det T' = 1`. -/
theorem det_matL : matL.det = 1 := by simp [matL, Matrix.det_fin_two]

/-- If `det M0 = m ≠ 0`, then `g1 * M0 = g2 * M0` implies `g1 = g2`. -/
theorem mul_right_inj_of_det_ne {M0 : Mat2} {m : ℤ} (hM0 : M0.det = m) (hm : m ≠ 0)
    {g1 g2 : Mat2} (h : g1 * M0 = g2 * M0) : g1 = g2 := by
  have h1 : (g1 * M0) * M0.adjugate = (g2 * M0) * M0.adjugate := by rw [h]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, hM0] at h1
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one] at h1
  exact smul_right_injective _ hm h1

/-- For `m ≠ 0`: if `a : M₂(ℤ) → ℚ` has finitely many nonzero values on `ℳ_m = {M | det M = m}` and
`a M = a (T * M) + a (T' * M)` on `ℳ_m`, then `a` vanishes on `ℳ_m`. -/
theorem descent (m : ℤ) (hm : m ≠ 0) (a : Mat2 → ℚ)
    (hfin : {M : Mat2 | M.det = m ∧ a M ≠ 0}.Finite)
    (hsplit : ∀ M : Mat2, M.det = m → a M = a (matT * M) + a (matL * M)) :
    ∀ M : Mat2, M.det = m → a M = 0 := by
  intro M0 hM0
  by_contra hne
  set K := {M : Mat2 | M.det = m ∧ a M ≠ 0} with hK
  have key : ∀ n : ℕ, ∃ g : Mat2, (∀ i j, 0 ≤ g i j) ∧ g.det = 1 ∧ (n : ℤ) ≤ entSum g ∧
      g * M0 ∈ K := by
    intro n
    induction n with
    | zero =>
      exact ⟨1, by intro i j; fin_cases i <;> fin_cases j <;> simp, by simp,
        by simp [entSum], by simpa [hK] using ⟨hM0, hne⟩⟩
    | succ n ih =>
      obtain ⟨g, hg0, hgd, hgn, hd, hne'⟩ := ih
      have hs := hsplit _ hd
      have hp1 : 1 ≤ g 1 0 + g 1 1 := by
        by_contra hc
        have h10 : g 1 0 = 0 := by linarith [hg0 1 0, hg0 1 1]
        have h11 : g 1 1 = 0 := by linarith [hg0 1 0, hg0 1 1]
        rw [Matrix.det_fin_two, h10, h11] at hgd; simp at hgd
      have hp2 : 1 ≤ g 0 0 + g 0 1 := by
        by_contra hc
        have h10 : g 0 0 = 0 := by linarith [hg0 0 0, hg0 0 1]
        have h11 : g 0 1 = 0 := by linarith [hg0 0 0, hg0 0 1]
        rw [Matrix.det_fin_two, h10, h11] at hgd; simp at hgd
      by_cases hT : a (matT * (g * M0)) = 0
      · have hL : a (matL * (g * M0)) ≠ 0 := by
          intro h; apply hne'; rw [hs, hT, h]; simp
        refine ⟨matL * g, L_mul_nonneg hg0, ?_, ?_, ?_⟩
        · rw [Matrix.det_mul, det_matL, hgd]; simp
        · rw [entSum_L_mul]; push_cast; linarith
        · refine ⟨?_, ?_⟩
          · rw [Matrix.mul_assoc, Matrix.det_mul, det_matL, hd]; simp
          · rw [Matrix.mul_assoc]; exact hL
      · refine ⟨matT * g, T_mul_nonneg hg0, ?_, ?_, ?_⟩
        · rw [Matrix.det_mul, det_matT, hgd]; simp
        · rw [entSum_T_mul]; push_cast; linarith
        · refine ⟨?_, ?_⟩
          · rw [Matrix.mul_assoc, Matrix.det_mul, det_matT, hd]; simp
          · rw [Matrix.mul_assoc]; exact hT
  have hfinG : {g : Mat2 | g * M0 ∈ K}.Finite :=
    Set.Finite.preimage (f := fun g : Mat2 => g * M0) (fun g1 _ g2 _ h => mul_right_inj_of_det_ne hM0 hm h) hfin
  obtain ⟨B, hB⟩ := (hfinG.image entSum).bddAbove
  obtain ⟨g, -, -, hgn, hgK⟩ := key (B.toNat + 1)
  have := hB ⟨g, hgK, rfl⟩
  omega

/-- The folded coefficients of `0` vanish: `hcFun 0 M = 0`. -/
theorem hcFun_zero (M : Mat2) : hcFun 0 M = 0 := by simp [hcFun]

/-- If `ζ` is supported on determinant `n` and `hcFun ζ N ≠ 0`, then `det N = n`. -/
theorem det_of_hcFun_ne' {n : ℕ} {ζ : HeckeAlg} (hζ : SupportedDet n ζ) {N : Mat2}
    (h : hcFun ζ N ≠ 0) : N.det = n := by
  unfold hcFun at h
  by_cases h1 : ζ.coeff N = 0
  · rw [h1, zero_add] at h
    have := hζ (-N) (Finsupp.mem_support_iff.2 h)
    rwa [Matrix.det_neg, show (-1 : ℤ) ^ Fintype.card (Fin 2) = 1 by simp, one_mul] at this
  · exact hζ N (Finsupp.mem_support_iff.2 h1)

/-- `det (U * U) = 1`. -/
theorem det_matUU : (matU * matU).det = 1 := by rw [Matrix.det_mul, det_matU]; norm_num

/-- Popa–Zagier, Lemma 2: if `z` is supported on determinant `m ≥ 1`, `(1 + S) z ≡ 0` and
`(1 + U + U²) z ≡ 0` modulo `±1`, then `z ≡ 0` modulo `±1`. -/
theorem acyc_aux (m : ℕ) (hm : 1 ≤ m) (z : HeckeAlg) (hz : SupportedDet m z)
    (h1 : PMEq ((1 + hk matS) * z) 0)
    (h2 : PMEq ((1 + hk matU + hk (matU * matU)) * z) 0) : PMEq z 0 := by
  rw [pmEq_iff] at h1 h2 ⊢
  have hS : ∀ M, hcFun z M + hcFun z (matS.adjugate * M) = 0 := by
    intro M
    have := h1 M
    rwa [add_mul, one_mul, hcFun_add, hcFun_hk_mul _ det_matS, hcFun_zero] at this
  have hU : ∀ M, hcFun z M + hcFun z (matU.adjugate * M) +
      hcFun z ((matU * matU).adjugate * M) = 0 := by
    intro M
    have := h2 M
    rwa [add_mul, add_mul, one_mul, hcFun_add, hcFun_add, hcFun_hk_mul _ det_matU,
      hcFun_hk_mul _ det_matUU, hcFun_zero] at this
  have e1 : ∀ M, matS.adjugate * M = -(matS * M) := by
    intro M
    have : matS.adjugate = -matS := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.adjugate_fin_two]
    rw [this, Matrix.neg_mul]
  have e2 : matU.adjugate * matS = matL := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matU, matS, matL, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : (matU * matU).adjugate * matS = matT := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matU, matS, matT, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hsplit : ∀ M : Mat2, hcFun z M = hcFun z (matT * M) + hcFun z (matL * M) := by
    intro M
    have a1 := hS M
    rw [e1, hcFun_neg] at a1
    have a2 := hU (matS * M)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, e3] at a2
    linarith
  have hfin : {M : Mat2 | M.det = (m : ℤ) ∧ hcFun z M ≠ 0}.Finite := by
    refine Set.Finite.subset (Finset.finite_toSet (z.coeff.support ∪ z.coeff.support.image Neg.neg)) ?_
    rintro M ⟨-, hM⟩
    simp only [hcFun] at hM
    by_cases h : z.coeff M = 0
    · rw [h, zero_add] at hM
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finsupp.mem_support_iff]
      exact Or.inr ⟨-M, hM, neg_neg M⟩
    · simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finsupp.mem_support_iff]
      exact Or.inl h
  intro M
  rw [hcFun_zero]
  by_cases hdet : M.det = (m : ℤ)
  · exact descent (m : ℤ) (by exact_mod_cast (by omega : m ≠ 0)) (hcFun z) hfin (fun M _ => hsplit M) M hdet
  · by_contra hne
    exact hdet (by exact_mod_cast det_of_hcFun_ne' hz hne)

end RamanujanPeterssonGeneral
