module

public import RamanujanPetersson.Gamma0.Modular.Level.Action
public import RamanujanPetersson.Gamma0.Modular.Level.Preserve
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWLinAlg

/-!
# Algebra of the action on `VN`

Elementary properties of the action `algActN` of `ℚ[M₂(ℤ)]` on families: compatibility with `PMEq`,
centrality of `[sI]`, stability of `VN`, the augmentation `ξ ↦ ∑_M ξ(M)`, and the functional
`λ(Φ) = ∑ₓ Φ(x)(0)`, on which `ξ` acts in weight `0` by its augmentation.

## Main definitions

* `coeffSum_trw ξ`: the sum of the coefficients of `ξ`.
* `epsHom_trw`: the augmentation `ℚ[M₂(ℤ)] →ₐ[ℚ] ℚ`, `[M] ↦ 1`.
* `lamN_trw N`: the functional `Φ ↦ ∑ₓ Φ(x)(0)`.

## Main results

* `epsHom_eq_trw`: the augmentation of `ξ` is `coeffSum_trw ξ`.
* `lamN_algActN_trw`: in weight `0`, `λ(algActN N 0 ξ Φ) = (∑_M ξ(M)) · λ(Φ)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

section PM

/-- `pmSpan` is closed under left multiplication. -/
theorem mul_mem_pmSpan_trw (c x : HeckeAlg) (hx : x ∈ pmSpan) : c * x ∈ pmSpan := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, rfl⟩ := hx
    induction c using MonoidAlgebra.induction_on with
    | of L =>
      refine Submodule.subset_span ⟨L * M, ?_⟩
      rw [mul_sub, ← map_mul, ← map_mul, mul_neg]
    | add a b ha hb => rw [add_mul]; exact add_mem ha hb
    | smul r a ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- `PMEq` is compatible with left multiplication. -/
theorem PMEq.mul_left_trw {x y : HeckeAlg} (c : HeckeAlg) (h : PMEq x y) : PMEq (c * x) (c * y) := by
  unfold PMEq at *
  rw [← mul_sub]
  exact mul_mem_pmSpan_trw c _ h

/-- The scalar matrix `s·I` commutes with every integer matrix. -/
theorem pScal_mul_comm_trw (s : ℕ) (M : Mat2) : pScal s * M = M * pScal s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `[sI]` is central in `ℚ[M₂(ℤ)]`. -/
theorem hk_pScal_mul_comm_trw (s : ℕ) (ξ : HeckeAlg) : hk (pScal s) * ξ = ξ * hk (pScal s) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M => rw [← map_mul, ← map_mul, pScal_mul_comm_trw]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]

end PM

section Alg

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- `algActN N w 0 = 0`. -/
theorem algActN_zero_trw : algActN N w 0 = 0 := by
  simp [algActN]

/-- `algActN N w (-ξ) = -algActN N w ξ`. -/
theorem algActN_neg_trw (ξ : HeckeAlg) : algActN N w (-ξ) = -algActN N w ξ := by
  have : -ξ = (-1 : ℚ) • ξ := by simp
  rw [this, algActN_smul]; simp

/-- `algActN N w (ξ - η) = algActN N w ξ - algActN N w η`. -/
theorem algActN_sub_trw (ξ η : HeckeAlg) :
    algActN N w (ξ - η) = algActN N w ξ - algActN N w η := by
  rw [sub_eq_add_neg, algActN_add, algActN_neg_trw, sub_eq_add_neg]

/-- For `w` even, an element `ξ ≡ 0` modulo `±1` acts as `0` on `VN`. -/
theorem algActN_of_pmEq_zero_trw (hw : Even w) {ξ : HeckeAlg} (h : PMEq ξ 0) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : algActN N w ξ Φ = 0 := by
  rw [algActN_pmEq N w hw h Φ hΦ, algActN_zero_trw]; rfl

/-- On `VN`, `1 - [M]` acts as `Φ ↦ Φ - actN N w M Φ`. -/
theorem algActN_one_sub_trw (Φ : FunN N) (hΦ : Φ ∈ VN N w) (M : Mat2) :
    algActN N w (1 - hk M) Φ = Φ - actN N w M Φ := by
  rw [algActN_sub_trw, LinearMap.sub_apply, algActN_one N w Φ hΦ, algActN_hk]

/-- For `w` even, an element supported on a determinant `m` prime to `N` maps `VN` into `VN`. -/
theorem algActN_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) : algActN N w ξ Φ ∈ VN N w := by
  unfold algActN
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun M hM => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (actN_mem_VN N w hw M ?_ Φ hΦ)
  rw [hS M hM]
  simpa using (ZMod.isUnit_iff_coprime m N).2 hm

/-- For `w` even and `s` prime to `N`, `s·I` maps `VN` into `VN`. -/
theorem actN_pScal_mem_VN_trw (hw : Even w) (s : ℕ) (hs : s.Coprime N) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : actN N w (pScal s) Φ ∈ VN N w := by
  refine actN_mem_VN N w hw _ ?_ Φ hΦ
  have : (pScal s).det = (s : ℤ) * s := by simp [pScal, Matrix.det_fin_two]
  rw [this]
  have hu := (ZMod.isUnit_iff_coprime s N).2 hs
  simpa using hu.mul hu

/-- On `VN`, `[sI] ξ` acts as `Φ ↦ algActN N w ξ (actN N w (s·I) Φ)`. -/
theorem algActN_scal_mul_trw (s : ℕ) (ξ : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (hk (pScal s) * ξ) Φ = algActN N w ξ (actN N w (pScal s) Φ) := by
  rw [algActN_mul N w _ _ Φ hΦ, algActN_hk]

end Alg


/-- The sum `∑_M ξ(M)` of the coefficients of `ξ`. -/
def coeffSum_trw (ξ : HeckeAlg) : ℚ := ∑ M ∈ ξ.coeff.support, ξ.coeff M

/-- The augmentation `ℚ[M₂(ℤ)] →ₐ[ℚ] ℚ`, sending every `[M]` to `1`. -/
noncomputable def epsHom_trw : HeckeAlg →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ Mat2 1

/-- The augmentation of `ξ` is the sum of its coefficients. -/
theorem epsHom_eq_trw (ξ : HeckeAlg) : epsHom_trw ξ = coeffSum_trw ξ := by
  unfold epsHom_trw coeffSum_trw
  rw [MonoidAlgebra.lift_apply]
  simp [Finsupp.sum]

/-- In weight `0`, `polyActW 0 M P` is the constant term of `P`. -/
theorem polyActW_zero_coeff_trw (M : Mat2) (P : ℂ[X]) :
    polyActW 0 M P = C (P.coeff 0) := by
  simp [polyActW]

/-- The functional `λ(Φ) = ∑ₓ Φ(x)(0)` on families: the sum of the constant terms. -/
noncomputable def lamN_trw (N : ℕ) [NeZero N] : FunN N →ₗ[ℂ] ℂ where
  toFun Φ := ∑ x : PVec N, (Φ x).coeff 0
  map_add' Φ Ψ := by simp [Finset.sum_add_distrib]
  map_smul' c Φ := by simp [Finset.mul_sum]

/-- In weight `0`, `λ(actN N 0 M Φ) = λ(Φ)`. -/
theorem lamN_actN_trw (N : ℕ) [NeZero N] (M : Mat2) (Φ : FunN N) :
    lamN_trw N (actN N 0 M Φ) = lamN_trw N Φ := by
  simp only [lamN_trw, LinearMap.coe_mk, AddHom.coe_mk, actN, finset_sum_coeff, polyActW_zero_coeff_trw,
    coeff_C_zero]
  exact Finset.sum_fiberwise (Finset.univ) (fun x => rowAct N x M) (fun x => (Φ x).coeff 0)

/-- In weight `0`, `λ(algActN N 0 ξ Φ) = (∑_M ξ(M)) · λ(Φ)`. -/
theorem lamN_algActN_trw (N : ℕ) [NeZero N] (ξ : HeckeAlg) (Φ : FunN N) :
    lamN_trw N (algActN N 0 ξ Φ) = (coeffSum_trw ξ : ℂ) * lamN_trw N Φ := by
  unfold algActN
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_smul, lamN_actN_trw, smul_eq_mul, coeffSum_trw]
  push_cast
  rw [Finset.sum_mul]


end RamanujanPeterssonGeneral
