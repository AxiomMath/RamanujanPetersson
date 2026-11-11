module

public import RamanujanPetersson.Gamma0.Modular.Level.TraceWInd

/-!
# The kernel of `Q ↦ Q|(S - 1)` on `IndT`

A `T`-invariant family `Q ∈ IndT` with `Q|(S - 1) = 0` is `SL₂(ℤ)`-invariant, since `S` and `T`
generate `SL₂(ℤ)`. Hence the kernel of `Q ↦ Q|(S - 1)` on `IndT N w` is zero for `w > 0` even, and
consists of the multiples of the indicator `uPrim_trw N` of the primitive vectors for `w = 0`.

## Main definitions

* `uPrim_trw N`: the indicator of the primitive vectors, as a family of constant polynomials.

## Main results

* `actN_eq_of_phi_zero_trw`: a `T`-invariant family fixed by `S` is `SL₂(ℤ)`-invariant.
* `IndT_ker_zero_trw`: for `w > 0` even, the kernel is zero.
* `IndT_ker_zero_const_trw`: for `w = 0`, the kernel consists of the multiples of `uPrim_trw N`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

section

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- On `IndT`, `Q|(S - 1) = Q|S - Q`. -/
theorem IndT_phi_eq_trw (Q : FunN N) (hQ : Q ∈ IndT N w) :
    algActN N w (hk matS - 1) Q = actN N w matS Q - Q := by
  rw [algActN_sub_trw, LinearMap.sub_apply, algActN_hk, algActN_one N w Q hQ.1]

/-- For `w` even, a `T`-invariant family `Q ∈ IndT` with `Q|(S - 1) = 0` is fixed by every
`g ∈ SL₂(ℤ)`. -/
theorem actN_eq_of_phi_zero_trw (hw : Even w) (Q : FunN N) (hQ : Q ∈ IndT N w)
    (h : algActN N w (hk matS - 1) Q = 0) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    actN N w (g : Mat2) Q = Q := by
  rw [IndT_phi_eq_trw N w Q hQ, sub_eq_zero] at h
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact h
    · exact IndT_actN_T_trw N w Q hQ
  | one => exact actN_one_trw N w Q hQ.1
  | mul x y _ _ hx hy => rw [Matrix.SpecialLinearGroup.coe_mul, actN_mul_trw N w _ _ Q hQ.1, hx, hy]
  | inv x _ hx =>
    calc actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q
        = actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) (actN N w (x : Mat2) Q) := by
          rw [hx]
      _ = actN N w ((x * x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q := by
          rw [Matrix.SpecialLinearGroup.coe_mul, actN_mul_trw N w _ _ Q hQ.1]
      _ = Q := by
          rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]; exact actN_one_trw N w Q hQ.1

/-- `det [[1, N], [0, 1]] = 1`. -/
theorem det_matTN_trw (N : ℕ) : (matTN_trw N).det = 1 := by simp [matTN_trw, Matrix.det_fin_two]
/-- `det [[1, 0], [N, 1]] = 1`. -/
theorem det_matLN_trw (N : ℕ) : (matLN_trw N).det = 1 := by simp [matLN_trw, Matrix.det_fin_two]

/-- For `w > 0` even, a family `Q ∈ IndT` with `Q|(S - 1) = 0` is `0`. -/
theorem IndT_ker_zero_trw (hw : Even w) (hw0 : 0 < w) (Q : FunN N) (hQ : Q ∈ IndT N w)
    (h : algActN N w (hk matS - 1) Q = 0) : Q = 0 := by
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matTN_trw N, det_matTN_trw N⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matLN_trw N, det_matLN_trw N⟩
  have h1 := actN_eq_of_phi_zero_trw N w hw Q hQ h gT
  have h2 := actN_eq_of_phi_zero_trw N w hw Q hQ h gL
  funext y
  have e1 := actN_apply_of_eq_trw w (M := matTN_trw N) (by rw [det_matTN_trw]; simp) Q y y
    (rowAct_matTN_trw N y)
  have e2 := actN_apply_of_eq_trw w (M := matLN_trw N) (by rw [det_matLN_trw]; simp) Q y y
    (rowAct_matLN_trw N y)
  have h1' : actN N w (matTN_trw N) Q = Q := h1
  have h2' : actN N w (matLN_trw N) Q = Q := h2
  rw [h1'] at e1
  rw [h2'] at e2
  exact fixed_zero_trw N w (NeZero.ne N) hw0 (Q y) (hQ.1 y).1 e1.symm e2.symm

open Classical in
/-- The indicator of the primitive vectors (as constant polynomials). -/
noncomputable def uPrim_trw : FunN N := fun y => if addOrderOf y = N then 1 else 0

/-- `uPrim_trw N ∈ VN N w`. -/
theorem uPrim_mem_VN_trw : uPrim_trw N ∈ VN N w := by
  intro v
  refine ⟨?_, ?_, ?_⟩
  · unfold uPrim_trw
    split_ifs
    · rw [mem_degreeLT]; simp; exact_mod_cast Nat.succ_pos w
    · exact zero_mem _
  · intro h; simp [uPrim_trw, h]
  · simp [uPrim_trw]

/-- In weight `0`, `uPrim_trw N` is fixed by every `M` with `det M` a unit mod `N`. -/
theorem actN_uPrim_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    actN N 0 M (uPrim_trw N) = uPrim_trw N := by
  funext y
  rw [actN_apply_of_eq_trw 0 hM (uPrim_trw N) (Matrix.vecMul y (matN N M)⁻¹) y (rowAct_inv_trw hM y),
    polyActW_zero_coeff_trw]
  have hord := addOrderOf_rowAct_trw hM (Matrix.vecMul y (matN N M)⁻¹)
  rw [rowAct_inv_trw hM y] at hord
  have : uPrim_trw N (Matrix.vecMul y (matN N M)⁻¹) = uPrim_trw N y := by
    simp only [uPrim_trw, hord]
  rw [this]
  unfold uPrim_trw
  split_ifs <;> simp

/-- `uPrim_trw N ∈ IndT N 0`. -/
theorem uPrim_mem_IndT_trw : uPrim_trw N ∈ IndT N 0 := by
  refine ⟨uPrim_mem_VN_trw N 0, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact actN_uPrim_trw N (M := matT) (by simp [matT, Matrix.det_fin_two])

/-- In weight `0`, `uPrim_trw N|(S - 1) = 0`. -/
theorem uPrim_phi_trw : algActN N 0 (hk matS - 1) (uPrim_trw N) = 0 := by
  rw [IndT_phi_eq_trw N 0 _ (uPrim_mem_IndT_trw N), sub_eq_zero]
  exact actN_uPrim_trw N (M := matS) (by simp [matS, Matrix.det_fin_two])

/-- `uPrim_trw N ≠ 0`. -/
theorem uPrim_ne_zero_trw : uPrim_trw N ≠ 0 := by
  intro h
  have := congrFun h ![0, 1]
  simp [uPrim_trw, addOrderOf_zero_one_trw N] at this

/-- In weight `0`, a family `Q ∈ IndT` with `Q|(S - 1) = 0` is a multiple of `uPrim_trw N`. -/
theorem IndT_ker_zero_const_trw (Q : FunN N) (hQ : Q ∈ IndT N 0)
    (h : algActN N 0 (hk matS - 1) Q = 0) : ∃ c : ℂ, Q = c • uPrim_trw N := by
  refine ⟨(Q ![0, 1]).coeff 0, ?_⟩
  funext y
  by_cases hy : addOrderOf y = N
  · obtain ⟨g, hg⟩ := exists_sl2_rowAct_trw N y hy
    have hg1 := actN_eq_of_phi_zero_trw N 0 ⟨0, rfl⟩ Q hQ h g
    have e := actN_apply_of_eq_trw 0 (M := (g : Mat2)) (by rw [Matrix.SpecialLinearGroup.det_coe]; simp) Q ![0, 1] y hg
    rw [hg1, polyActW_zero_coeff_trw] at e
    rw [e]
    simp [uPrim_trw, hy, smul_eq_C_mul]
  · rw [(hQ.1 y).2.1 hy]
    simp [uPrim_trw, hy]

end

end RamanujanPeterssonGeneral
