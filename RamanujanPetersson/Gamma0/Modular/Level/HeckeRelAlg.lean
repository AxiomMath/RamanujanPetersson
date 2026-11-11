module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeInfty
public import RamanujanPetersson.Modular.ES.PZElement

/-!
# Algebraic part of the Hecke relations

`PMEq` (equality modulo the span of the `[M] - [-M]`) is compatible with the ring operations of
`ℚ[M₂(ℤ)]`, the scalar matrices `[sI]` are central, and the product of two elements satisfying
property (A) satisfies (A) with the product of their `T^∞`'s. As a consequence,
`ξ = T̃_{p^(m+1)} T̃_p - T̃_{p^(m+2)} - p [pI] T̃_{p^m}` is supported on determinant `p^(m+2)` and
`(1 - S) ξ ∈ (1 - T) ℚ[M₂(ℤ)]` modulo `±1`.

## Main results

* `hk_pScal_comm`: `[sI]` is central in `ℚ[M₂(ℤ)]`.
* `propA_iff`: property (A) as a congruence modulo `±1`.
* `propA_mul_aux`: property (A) for products.
* `pzT_pow_zeta`: the support and the congruence for `ξ` above.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- `[A] [B] = [AB]`. -/
theorem hk_mul_hk_hr (A B : Mat2) : hk A * hk B = hk (A * B) := by
  simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]

/-- `pmSpan` is closed under left multiplication: `x ∈ pmSpan → a * x ∈ pmSpan`. -/
theorem pmSpan_mul_left_hr (a : HeckeAlg) {x : HeckeAlg} (hx : x ∈ pmSpan) : a * x ∈ pmSpan := by
  induction a using MonoidAlgebra.induction_on with
  | of A =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨M, rfl⟩ := hy
      rw [mul_sub, hk_mul_hk_hr, hk_mul_hk_hr, Matrix.mul_neg]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | add a b ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

/-- `pmSpan` is closed under right multiplication: `x ∈ pmSpan → x * a ∈ pmSpan`. -/
theorem pmSpan_mul_right_hr (a : HeckeAlg) {x : HeckeAlg} (hx : x ∈ pmSpan) : x * a ∈ pmSpan := by
  induction a using MonoidAlgebra.induction_on with
  | of A =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨M, rfl⟩ := hy
      rw [sub_mul, hk_mul_hk_hr, hk_mul_hk_hr, Matrix.neg_mul]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hy
  | add a b ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

/-- `PMEq` is reflexive. -/
theorem PMEq.refl' (x : HeckeAlg) : PMEq x x := by simp [PMEq]
/-- Equal elements are `PMEq`. -/
theorem PMEq.of_eq {x y : HeckeAlg} (h : x = y) : PMEq x y := by simp [PMEq, h]
/-- `PMEq` is symmetric. -/
theorem PMEq.symm' {x y : HeckeAlg} (h : PMEq x y) : PMEq y x := by
  have := neg_mem h; simpa [PMEq] using this
/-- `PMEq` is transitive. -/
theorem PMEq.trans' {x y z : HeckeAlg} (h : PMEq x y) (h' : PMEq y z) : PMEq x z := by
  have := add_mem h h'; simpa [PMEq] using this
/-- `PMEq` is compatible with addition. -/
theorem PMEq.add' {x y x' y' : HeckeAlg} (h : PMEq x y) (h' : PMEq x' y') :
    PMEq (x + x') (y + y') := by
  have := add_mem h h'; unfold PMEq; convert this using 1; abel
/-- `PMEq` is compatible with subtraction. -/
theorem PMEq.sub' {x y x' y' : HeckeAlg} (h : PMEq x y) (h' : PMEq x' y') :
    PMEq (x - x') (y - y') := by
  have := sub_mem h h'; unfold PMEq; convert this using 1; abel
/-- `PMEq` is compatible with left multiplication. -/
theorem PMEq.mul_left' (a : HeckeAlg) {x y : HeckeAlg} (h : PMEq x y) : PMEq (a * x) (a * y) := by
  have := pmSpan_mul_left_hr a h; simpa [PMEq, mul_sub] using this
/-- `PMEq` is compatible with right multiplication. -/
theorem PMEq.mul_right' (a : HeckeAlg) {x y : HeckeAlg} (h : PMEq x y) : PMEq (x * a) (y * a) := by
  have := pmSpan_mul_right_hr a h; simpa [PMEq, sub_mul] using this
/-- `PMEq` is compatible with scalar multiplication by `ℚ`. -/
theorem PMEq.smul' (c : ℚ) {x y : HeckeAlg} (h : PMEq x y) : PMEq (c • x) (c • y) := by
  have := Submodule.smul_mem _ c h; simpa [PMEq, smul_sub] using this

/-- The scalar matrix `s·I` commutes with every integer matrix. -/
theorem pScal_mul_comm (s : ℕ) (M : Mat2) : pScal s * M = M * pScal s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `[sI]` is central in `ℚ[M₂(ℤ)]`. -/
theorem hk_pScal_comm (s : ℕ) (x : HeckeAlg) : hk (pScal s) * x = x * hk (pScal s) := by
  induction x using MonoidAlgebra.induction_on with
  | of A => rw [hk_mul_hk_hr, hk_mul_hk_hr, pScal_mul_comm]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul c a ha => rw [mul_smul_comm, smul_mul_assoc, ha]

/-- Property (A) for `ξ` as a congruence: `(1 - S) ξ ≡ T_n^∞ (1 - S) + (1 - T) η` modulo `±1`, for
some `η`. -/
theorem propA_iff (n : ℕ) (ξ : HeckeAlg) :
    PropA n ξ ↔ ∃ η : HeckeAlg,
      PMEq ((1 - hk matS) * ξ) (heckeInfty n * (1 - hk matS) + (1 - hk matT) * η) := by
  unfold PropA PMEq
  refine exists_congr fun η => ?_
  have : (1 - hk matS) * ξ - (heckeInfty n * (1 - hk matS) + (1 - hk matT) * η) =
      (1 - hk matS) * ξ - heckeInfty n * (1 - hk matS) - (1 - hk matT) * η := by abel
  rw [this]

/-- If `(1 - S) ξᵢ ≡ Tᵢ (1 - S) + (1 - T) ηᵢ` modulo `±1` for `i = 1, 2` and
`T₁ (1 - T) ≡ (1 - T) θ` modulo `±1`, then `(1 - S) ξ₁ ξ₂ ≡ T₁ T₂ (1 - S) + (1 - T) η` modulo `±1`
for some `η`. -/
theorem propA_mul_aux {T₁ T₂ ξ₁ ξ₂ : HeckeAlg}
    (h₁ : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ₁) (T₁ * (1 - hk matS) + (1 - hk matT) * η))
    (h₂ : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ₂) (T₂ * (1 - hk matS) + (1 - hk matT) * η))
    (hT : ∃ θ : HeckeAlg, PMEq (T₁ * (1 - hk matT)) ((1 - hk matT) * θ)) :
    ∃ η : HeckeAlg, PMEq ((1 - hk matS) * (ξ₁ * ξ₂))
      (T₁ * T₂ * (1 - hk matS) + (1 - hk matT) * η) := by
  obtain ⟨η₁, h₁⟩ := h₁
  obtain ⟨η₂, h₂⟩ := h₂
  obtain ⟨θ, hθ⟩ := hT
  refine ⟨θ * η₂ + η₁ * ξ₂, ?_⟩
  have e1 := PMEq.mul_right' ξ₂ h₁
  have e2 := (PMEq.mul_left' T₁ h₂)
  have e3 := PMEq.mul_right' η₂ hθ
  refine PMEq.trans' (PMEq.of_eq (y := (1 - hk matS) * ξ₁ * ξ₂) (by noncomm_ring)) ?_
  refine PMEq.trans' e1 ?_
  refine PMEq.trans' (PMEq.of_eq (y := T₁ * ((1 - hk matS) * ξ₂) + (1 - hk matT) * (η₁ * ξ₂))
    (by noncomm_ring)) ?_
  refine PMEq.trans' (PMEq.add' e2 (PMEq.refl' _)) ?_
  refine PMEq.trans' (PMEq.of_eq (y := T₁ * T₂ * (1 - hk matS) + T₁ * (1 - hk matT) * η₂
    + (1 - hk matT) * (η₁ * ξ₂)) (by noncomm_ring)) ?_
  refine PMEq.trans' (PMEq.add' (PMEq.add' (PMEq.refl' _) e3) (PMEq.refl' _)) ?_
  exact PMEq.of_eq (by noncomm_ring)

/-- For `n ≥ 1`, `pzT n = pzElem n`. -/
theorem pzT_of_pos {n : ℕ} (hn : 1 ≤ n) : pzT n = pzElem n hn := by simp [pzT, hn]

/-- For `n ≥ 1`, `T̃_n` is supported on matrices of determinant `n`. -/
theorem pzT_supported {n : ℕ} (hn : 1 ≤ n) : SupportedDet n (pzT n) := by
  rw [pzT_of_pos hn]; exact pzElem_supported n hn

/-- For `n ≥ 1`, `T̃_n` satisfies property (A). -/
theorem pzT_propA {n : ℕ} (hn : 1 ≤ n) : PropA n (pzT n) := by
  rw [pzT_of_pos hn]; exact pzElem_propA n hn

/-- For `n ≥ 1`, `T̃_n` satisfies property (B). -/
theorem pzT_propB {n : ℕ} (hn : 1 ≤ n) : PropB (pzT n) := by
  rw [pzT_of_pos hn]; exact pzElem_propB n hn

/-- If `x` is supported on determinant `a` and `y` on determinant `b`, then `x y` is supported on
determinant `ab`. -/
theorem supportedDet_mul {a b : ℕ} {x y : HeckeAlg} (hx : SupportedDet a x)
    (hy : SupportedDet b y) : SupportedDet (a * b) (x * y) := by
  classical
  intro M hM
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hM
  unfold Finsupp.sum at hM
  obtain ⟨A, hA, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  obtain ⟨B, hB, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  by_cases hAB : A * B = M
  · subst hAB
    rw [Matrix.det_mul, hx A hA, hy B hB]; push_cast; rfl
  · simp [hAB] at h3

/-- The elements supported on determinant `a` are closed under subtraction. -/
theorem supportedDet_sub_hr {a : ℕ} {x y : HeckeAlg} (hx : SupportedDet a x)
    (hy : SupportedDet a y) : SupportedDet a (x - y) := by
  classical
  intro M hM
  rw [MonoidAlgebra.coeff_sub] at hM
  rcases Finset.mem_union.1 (Finsupp.support_sub hM) with h | h
  exacts [hx M h, hy M h]

/-- The elements supported on determinant `a` are closed under scalar multiplication. -/
theorem supportedDet_smul {a : ℕ} (c : ℚ) {x : HeckeAlg} (hx : SupportedDet a x) :
    SupportedDet a (c • x) := fun M hM => hx M (by rw [MonoidAlgebra.coeff_smul] at hM; exact Finsupp.support_smul hM)

/-- `[sI]` is supported on determinant `s²`. -/
theorem supportedDet_hk_pScal (s : ℕ) : SupportedDet (s * s) (hk (pScal s)) := by
  intro M hM
  have : M = pScal s := by
    simpa [hk, MonoidAlgebra.of_apply, Finsupp.mem_support_iff, MonoidAlgebra.single_apply,
      Finsupp.single_apply] using hM
  subst this
  simp [pScal, Matrix.det_fin_two]

/-- `ξ = T̃_{p^(m+1)} T̃_p - T̃_{p^(m+2)} - p [pI] T̃_{p^m}` is supported on determinant `p^(m+2)`,
and `(1 - S) ξ ≡ (1 - T) η` modulo `±1` for some `η`. -/
theorem pzT_pow_zeta (p : ℕ) [Fact p.Prime] (m : ℕ) :
    SupportedDet (p ^ (m + 2)) (pzT (p ^ (m + 1)) * pzT p - pzT (p ^ (m + 2)) -
      (p : ℚ) • (hk (pScal p) * pzT (p ^ m))) ∧
    ∃ η : HeckeAlg, PMEq ((1 - hk matS) * (pzT (p ^ (m + 1)) * pzT p - pzT (p ^ (m + 2)) -
      (p : ℚ) • (hk (pScal p) * pzT (p ^ m)))) ((1 - hk matT) * η) := by
  have hp := (Fact.out : p.Prime)
  have h1 : ∀ k, 1 ≤ p ^ k := fun k => Nat.one_le_pow _ _ hp.pos
  have hp1 : 1 ≤ p := hp.one_lt.le
  refine ⟨?_, ?_⟩
  · refine supportedDet_sub_hr (supportedDet_sub_hr ?_ (pzT_supported (h1 _))) ?_
    · have := supportedDet_mul (pzT_supported (h1 (m + 1))) (pzT_supported hp1)
      convert this using 1; ring
    · refine supportedDet_smul _ ?_
      have := supportedDet_mul (supportedDet_hk_pScal p) (pzT_supported (h1 m))
      convert this using 1; ring
  · obtain ⟨a1, hA1⟩ := (propA_iff _ _).1 (pzT_propA (h1 (m + 1)))
    obtain ⟨a2, hA2⟩ := (propA_iff _ _).1 (pzT_propA hp1)
    obtain ⟨a3, hA3⟩ := (propA_iff _ _).1 (pzT_propA (h1 (m + 2)))
    obtain ⟨a4, hA4⟩ := (propA_iff _ _).1 (pzT_propA (h1 m))
    obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T (p ^ (m + 1)) (h1 _)
    obtain ⟨b, hb⟩ := propA_mul_aux ⟨a1, hA1⟩ ⟨a2, hA2⟩ ⟨θ, hθ⟩
    obtain ⟨c, hc⟩ := heckeInfty_prime_pow_mul p m
    have hb' := PMEq.mul_right' (1 - hk matS) hc
    have hcen : (1 - hk matS) * (hk (pScal p) * pzT (p ^ m)) =
        hk (pScal p) * ((1 - hk matS) * pzT (p ^ m)) := by
      have hc1 : (1 - hk matS) * hk (pScal p) = hk (pScal p) * (1 - hk matS) := by
        rw [mul_sub, sub_mul, mul_one, one_mul, hk_pScal_comm]
      rw [← mul_assoc, hc1, mul_assoc]
    have e4 := PMEq.mul_left' (hk (pScal p)) hA4
    refine ⟨b - a3 - (p : ℚ) • (hk (pScal p) * a4) + c * (1 - hk matS), ?_⟩
    have f1 := PMEq.sub' (PMEq.sub' hb hA3) (PMEq.smul' (p : ℚ) (PMEq.trans' (PMEq.of_eq hcen) e4))
    have hv : hk (pScal p) * (1 - hk matT) = (1 - hk matT) * hk (pScal p) := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hk_pScal_comm]
    refine PMEq.trans' (PMEq.of_eq (y := (1 - hk matS) * (pzT (p ^ (m + 1)) * pzT p) -
      (1 - hk matS) * pzT (p ^ (m + 2)) - (p : ℚ) • ((1 - hk matS) * (hk (pScal p) * pzT (p ^ m))))
      (by rw [mul_sub, mul_sub, mul_smul_comm])) ?_
    refine PMEq.trans' f1 ?_
    have g1 := PMEq.mul_right' (1 - hk matS) hc
    have g2 := PMEq.sub' (PMEq.sub' (PMEq.add' g1 (PMEq.refl' ((1 - hk matT) * b)))
      (PMEq.refl' (heckeInfty (p ^ (m + 2)) * (1 - hk matS) + (1 - hk matT) * a3)))
      (PMEq.refl' ((p : ℚ) • (hk (pScal p) * (heckeInfty (p ^ m) * (1 - hk matS) +
        (1 - hk matT) * a4))))
    refine PMEq.trans' g2 (PMEq.of_eq ?_)
    have hh : hk (pScal p) * ((1 - hk matT) * a4) = (1 - hk matT) * (hk (pScal p) * a4) := by
      rw [← mul_assoc, hv, mul_assoc]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_sub, ← mul_assoc, mul_one, one_mul] at hh ⊢
    rw [sub_right_inj.1 hh]
    abel

end RamanujanPeterssonGeneral
