module

public import RamanujanPetersson.Gamma0.Modular.Level.AcyclicCore

/-!
# The Choie–Zagier criterion modulo `±1`

If `ξ ∈ ℚ[M₂(ℤ)]` is supported on determinant `m ≥ 1` and `(1 - S) ξ ≡ (1 - T) η` modulo `±1` for
some `η`, then `ξ ≡ (1 + S) η₁ + (1 + U + U²) η₂` modulo `±1` for some `η₁`, `η₂` (the Choie–Zagier
criterion; Popa–Zagier, Lemmas 1 and 2). In the quotient ring `PMQ` of `ℚ[M₂(ℤ)]` by `PMEq`
(equality modulo `±1`), `S² = 1`, `U³ = 1` and `T = U S`.

## Main definitions

* `detProj m η`: the part of `η` supported on determinant `m`.

## Main results

* `pmπ_S_sq`, `pmπ_U_cube`, `pmπ_T`: `S² = 1`, `U³ = 1` and `T = U S` in `PMQ`.
* `criterion_Q`: in `PMQ`, if `s² = 1`, `u³ = 1`, `(1 - s)(X - E) = 0` and `(1 - u)(s E) = 0`, then
  `X = (1 + s)((X - E)/2 + E) + (1 + u + u²)(-(s E)/3)`.
* `exists_mem_ideal`: the Choie–Zagier criterion, as stated above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- The projection `pmπ` is `ℚ`-linear: `pmπ (c • y) = c • pmπ y`. -/
theorem pmπ_smul (c : ℚ) (y : HeckeAlg) : pmπ (c • y) = c • pmπ y := by
  rfl

/-- `[-M]` and `[M]` have the same image in `PMQ`. -/
theorem pmπ_hk_neg (M : Mat2) : pmπ (hk (-M)) = pmπ (hk M) := by
  rw [pmπ_eq_iff]
  unfold PMEq
  rw [← neg_sub]
  exact neg_mem (Submodule.subset_span ⟨M, rfl⟩)

/-- The basis element `[1]` is the unit of `ℚ[M₂(ℤ)]`. -/
theorem hk_one' : hk (1 : Mat2) = 1 := map_one (MonoidAlgebra.of ℚ Mat2)

/-- The image of `[-1]` in `PMQ` is `1`. -/
theorem pmπ_hk_neg_one : pmπ (hk (-1)) = 1 := by
  rw [pmπ_hk_neg, hk_one', map_one]

/-- `S² = -1`. -/
theorem matS_sq : matS * matS = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]

/-- `U³ = -1`. -/
theorem matU_cube : matU * matU * matU = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matU, Matrix.mul_apply, Fin.sum_univ_two]

/-- `U S = -T`. -/
theorem matU_S : matU * matS = -matT := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matU, matS, matT, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S² = 1` in `PMQ`. -/
theorem pmπ_S_sq : pmπ (hk matS) * pmπ (hk matS) = 1 := by
  rw [← map_mul, hk_mul', matS_sq, pmπ_hk_neg_one]

/-- `U³ = 1` in `PMQ`. -/
theorem pmπ_U_cube : pmπ (hk matU) * pmπ (hk matU) * pmπ (hk matU) = 1 := by
  rw [← map_mul, ← map_mul, hk_mul', hk_mul', matU_cube, pmπ_hk_neg_one]

/-- `T = U S` in `PMQ`. -/
theorem pmπ_T : pmπ (hk matT) = pmπ (hk matU) * pmπ (hk matS) := by
  rw [← map_mul, hk_mul', matU_S, pmπ_hk_neg]

/-- In `PMQ`, if `s² = 1`, `u³ = 1`, `(1 - s)(X - E) = 0` and `(1 - u)(s E) = 0`, then
`X = (1 + s)((X - E)/2 + E) + (1 + u + u²)(-(s E)/3)`. -/
theorem criterion_Q (s u X E : PMQ) (hs : s * s = 1) (hu : u * u * u = 1)
    (E1 : (1 - s) * (X - E) = 0) (E2 : (1 - u) * (s * E) = 0) :
    X = (1 + s) * ((1 / 2 : ℚ) • (X - E) + E) + (1 + u + u * u) * ((-(1 / 3) : ℚ) • (s * E)) := by
  have e1 : s * (X - E) = X - E := by
    rw [sub_mul, one_mul, sub_eq_zero] at E1; exact E1.symm
  have e2 : u * (s * E) = s * E := by
    rw [sub_mul, one_mul, sub_eq_zero] at E2; exact E2.symm
  have a1 : (1 + s) * (X - E) = (2 : ℚ) • (X - E) := by
    rw [add_mul, one_mul, e1, two_smul]
  have a2 : (1 + u + u * u) * (s * E) = (3 : ℚ) • (s * E) := by
    have e3 : u * u * (s * E) = s * E := by rw [mul_assoc, e2, e2]
    rw [add_mul, add_mul, one_mul, e2, e3]
    module
  rw [mul_add, mul_smul_comm, a1, mul_smul_comm, a2, add_mul, one_mul]
  module

/-- The part of `η` supported on determinant `m`. -/
def detProj (m : ℕ) (η : HeckeAlg) : HeckeAlg :=
  MonoidAlgebra.ofCoeff (Finsupp.filter (fun M : Mat2 => M.det = (m : ℤ)) η.coeff)

/-- `det (-M) = det M` for `2 × 2` integer matrices. -/
theorem det_neg2 (M : Mat2) : (-M).det = M.det := by simp [Matrix.det_fin_two]

/-- The coefficient of `detProj m η` at `M` is `η(M)` if `det M = m`, and `0` otherwise. -/
theorem coeff_detProj (m : ℕ) (η : HeckeAlg) (M : Mat2) :
    (detProj m η).coeff M = if M.det = (m : ℤ) then η.coeff M else 0 := by
  unfold detProj
  rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

/-- `detProj m η` is supported on determinant `m`. -/
theorem supportedDet_detProj (m : ℕ) (η : HeckeAlg) : SupportedDet m (detProj m η) := by
  intro M hM
  have := Finsupp.mem_support_iff.1 hM
  rw [coeff_detProj] at this
  by_contra hne
  exact this (ite_eq_right hne)

/-- The folded coefficient `hcFun (detProj m η) N` is `hcFun η N` if `det N = m`, and `0`
otherwise. -/
theorem hcFun_detProj (m : ℕ) (η : HeckeAlg) (N : Mat2) :
    hcFun (detProj m η) N = if N.det = (m : ℤ) then hcFun η N else 0 := by
  unfold hcFun
  rw [coeff_detProj, coeff_detProj, det_neg2]
  split_ifs <;> simp

/-- If `ζ` is supported on determinant `m` and `det N ≠ m`, then `hcFun ζ N = 0`. -/
theorem hcFun_eq_zero_of_det {m : ℕ} {ζ : HeckeAlg} (hζ : SupportedDet m ζ) {N : Mat2}
    (h : N.det ≠ (m : ℤ)) : hcFun ζ N = 0 :=
  by_contra fun hne => h (det_of_hcFun_ne' hζ hne)

/-- If `det P = 1`, then `det (adjugate P * M) = det M`. -/
theorem det_adj_mul {P : Mat2} (hP : P.det = 1) (M : Mat2) : (P.adjugate * M).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_adjugate, hP]; simp

/-- If `det P = 1` and `x` is supported on determinant `m`, then so is `[P] x`. -/
theorem supportedDet_hk_mul {P : Mat2} (hP : P.det = 1) {m : ℕ} {x : HeckeAlg}
    (hx : SupportedDet m x) : SupportedDet m (hk P * x) := by
  intro M hM
  have h1 := Finsupp.mem_support_iff.1 hM
  rw [coeff_hk_mul P hP] at h1
  have := hx _ (Finsupp.mem_support_iff.2 h1)
  rwa [det_adj_mul hP] at this

/-- If `x` and `y` are supported on determinant `m`, then so is `x - y`. -/
theorem supportedDet_sub {m : ℕ} {x y : HeckeAlg} (hx : SupportedDet m x) (hy : SupportedDet m y) :
    SupportedDet m (x - y) := by
  intro M hM
  have h1 := Finsupp.mem_support_iff.1 hM
  by_cases hxM : x.coeff M = 0
  · by_cases hyM : y.coeff M = 0
    · exfalso; apply h1; simp [MonoidAlgebra.coeff_sub, hxM, hyM]
    · exact hy M (Finsupp.mem_support_iff.2 hyM)
  · exact hx M (Finsupp.mem_support_iff.2 hxM)

/-- The Choie–Zagier criterion modulo `±1`: for `ξ` supported on determinant `m ≥ 1`,
`(1 - S) ξ ≡ (1 - T) η` implies `ξ ≡ (1 + S) η₁ + (1 + U + U²) η₂` for some `η₁`, `η₂`. -/
theorem exists_mem_ideal (m : ℕ) (hm1 : 1 ≤ m) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (h : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * η)) :
    ∃ η1 η2 : HeckeAlg,
      PMEq ξ ((1 + hk matS) * η1 + (1 + hk matU + hk (matU * matU)) * η2) := by
  obtain ⟨η, hη⟩ := h
  have hη'S : SupportedDet m (detProj m η) := supportedDet_detProj m η
  have hη' : PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * detProj m η) := by
    rw [pmEq_iff] at hη ⊢
    intro M
    simp only [sub_mul, one_mul, hcFun_sub, hcFun_hk_mul _ det_matS, hcFun_hk_mul _ det_matT]
      at hη ⊢
    by_cases hd : M.det = (m : ℤ)
    · rw [hcFun_detProj, hcFun_detProj, ite_eq_left hd, ite_eq_left (by rw [det_adj_mul det_matT]; exact hd)]
      exact hη M
    · have h1 : (matS.adjugate * M).det ≠ (m : ℤ) := by rwa [det_adj_mul det_matS]
      have h2 : (matT.adjugate * M).det ≠ (m : ℤ) := by rwa [det_adj_mul det_matT]
      rw [hcFun_eq_zero_of_det hS hd, hcFun_eq_zero_of_det hS h1, hcFun_detProj, hcFun_detProj,
        ite_eq_right hd, ite_eq_right h2]
  set η' := detProj m η with hη'def
  set z : HeckeAlg := (ξ - η') - hk matS * (ξ - η') with hzdef
  have hz : SupportedDet m z :=
    supportedDet_sub (supportedDet_sub hS hη'S) (supportedDet_hk_mul det_matS
      (supportedDet_sub hS hη'S))
  set s := pmπ (hk matS) with hsdef
  set u := pmπ (hk matU) with hudef
  set X := pmπ ξ with hXdef
  set E := pmπ η' with hEdef
  have hs := pmπ_S_sq
  have hu := pmπ_U_cube
  have hE : (1 - s) * X = (1 - u * s) * E := by
    have := (pmπ_eq_iff.2 hη')
    rw [map_mul, map_mul, map_sub, map_sub, map_one, pmπ_T] at this
    exact this
  have hzq : pmπ z = (1 - s) * (X - E) := by
    simp only [hzdef, map_sub, map_mul]; noncomm_ring
  have hzq' : (1 - s) * (X - E) = (1 - u) * (s * E) := by
    linear_combination (norm := noncomm_ring) hE
  have h1 : PMEq ((1 + hk matS) * z) 0 := by
    rw [← pmπ_eq_iff, map_mul, map_add, map_one, hzq, map_zero]
    have : (1 + s) * ((1 - s) * (X - E)) = (1 - s * s) * (X - E) := by noncomm_ring
    rw [this, hs]; simp
  have h2 : PMEq ((1 + hk matU + hk (matU * matU)) * z) 0 := by
    rw [← pmπ_eq_iff, map_mul, map_add, map_add, map_one, ← hk_mul', map_mul, hzq, hzq', map_zero]
    have : (1 + u + u * u) * ((1 - u) * (s * E)) = (1 - u * u * u) * (s * E) := by noncomm_ring
    rw [this, hu]; simp
  have hz0 := pmπ_eq_iff.2 (acyc_aux m hm1 z hz h1 h2)
  rw [hzq, map_zero] at hz0
  have hz0' : (1 - u) * (s * E) = 0 := by rw [← hzq']; exact hz0
  refine ⟨(1 / 2 : ℚ) • (ξ - η') + η', (-(1 / 3) : ℚ) • (hk matS * η'), ?_⟩
  rw [← pmπ_eq_iff]
  simp only [map_add, map_mul, map_one, pmπ_smul, map_sub]
  exact criterion_Q s u X E hs hu hz0 hz0'

end RamanujanPeterssonGeneral
