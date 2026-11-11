module

public import RamanujanPetersson.Nebentypus.ParityTraceWInd
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWKer

/-!
# The kernel of `Q ↦ Q | (S - 1)` on `IndTParity`

An element of `IndTParity N w` killed by `S - 1` is invariant under all of `SL₂(ℤ)`. For `w > 0`
such an element is `0`; for `w = 0` it is a multiple of the family `uPrim_trw N` equal to `1` on
the primitive vectors and `0` elsewhere.

## Main results

* `actN_eq_of_phi_zero_parity`: an element of `IndTParity N w` killed by `S - 1` is fixed by every
  `g ∈ SL(2, ℤ)`.
* `IndTParity_ker_zero`: for `w > 0`, the kernel of `S - 1` on `IndTParity N w` is `0`.
* `IndTParity_ker_zero_const`: for `w = 0`, the kernel consists of the multiples of `uPrim_trw N`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- For `Q ∈ IndTParity N w`, `algActN N w (hk matS - 1) Q = actN N w matS Q - Q`. -/
theorem IndTParity_phi_eq (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    algActN N w (hk matS - 1) Q = actN N w matS Q - Q := by
  rw [algActN_sub_trw, LinearMap.sub_apply, algActN_hk,
    algActN_one_parity N w Q hQ.1]

/-- If `Q ∈ IndTParity N w` is killed by `S - 1`, then `actN N w g Q = Q` for every
`g ∈ SL(2, ℤ)`. -/
theorem actN_eq_of_phi_zero_parity (Q : FunN N)
    (hQ : Q ∈ IndTParity N w)
    (h : algActN N w (hk matS - 1) Q = 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    actN N w (g : Mat2) Q = Q := by
  rw [IndTParity_phi_eq N w Q hQ, sub_eq_zero] at h
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact h
    · exact IndTParity_actN_T N w Q hQ
  | one =>
    exact actN_one_parity N w Q hQ.1
  | mul x y _ _ hx hy =>
    rw [Matrix.SpecialLinearGroup.coe_mul,
      actN_mul_parity N w _ _ Q hQ.1, hx, hy]
  | inv x _ hx =>
    calc
      actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q =
          actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2)
            (actN N w (x : Mat2) Q) := by rw [hx]
      _ = actN N w
          ((x * x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q := by
        rw [Matrix.SpecialLinearGroup.coe_mul,
          actN_mul_parity N w _ _ Q hQ.1]
      _ = Q := by
        rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
        exact actN_one_parity N w Q hQ.1

/-- For `w > 0`, an element of `IndTParity N w` killed by `S - 1` is `0`. -/
theorem IndTParity_ker_zero (hw0 : 0 < w) (Q : FunN N)
    (hQ : Q ∈ IndTParity N w)
    (h : algActN N w (hk matS - 1) Q = 0) : Q = 0 := by
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨matTN_trw N, det_matTN_trw N⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨matLN_trw N, det_matLN_trw N⟩
  have h1 := actN_eq_of_phi_zero_parity N w Q hQ h gT
  have h2 := actN_eq_of_phi_zero_parity N w Q hQ h gL
  funext y
  have e1 := actN_apply_of_eq_trw w (M := matTN_trw N)
    (by rw [det_matTN_trw]; simp) Q y y (rowAct_matTN_trw N y)
  have e2 := actN_apply_of_eq_trw w (M := matLN_trw N)
    (by rw [det_matLN_trw]; simp) Q y y (rowAct_matLN_trw N y)
  have h1' : actN N w (matTN_trw N) Q = Q := h1
  have h2' : actN N w (matLN_trw N) Q = Q := h2
  rw [h1'] at e1
  rw [h2'] at e2
  exact fixed_zero_trw N w (NeZero.ne N) hw0 (Q y) (hQ.1 y).1
    e1.symm e2.symm

/-- `uPrim_trw N ∈ VNParity N 0`. -/
theorem uPrim_mem_VNParity_zero : uPrim_trw N ∈ VNParity N 0 := by
  rw [VNParity_eq_VN N 0 ⟨0, rfl⟩]
  exact uPrim_mem_VN_trw N 0

/-- `uPrim_trw N ∈ IndTParity N 0`. -/
theorem uPrim_mem_IndTParity_zero : uPrim_trw N ∈ IndTParity N 0 := by
  rw [IndTParity_eq_IndT N 0 ⟨0, rfl⟩]
  exact uPrim_mem_IndT_trw N

/-- In weight `w = 0`, `uPrim_trw N` is killed by `S - 1`. -/
theorem uPrim_phi_parity_zero :
    algActN N 0 (hk matS - 1) (uPrim_trw N) = 0 :=
  uPrim_phi_trw N

/-- An element of `IndTParity N 0` killed by `S - 1` is a scalar multiple of `uPrim_trw N`. -/
theorem IndTParity_ker_zero_const (Q : FunN N)
    (hQ : Q ∈ IndTParity N 0)
    (h : algActN N 0 (hk matS - 1) Q = 0) :
    ∃ c : ℂ, Q = c • uPrim_trw N := by
  have hQ' : Q ∈ IndT N 0 := by
    rw [← IndTParity_eq_IndT N 0 ⟨0, rfl⟩]
    exact hQ
  exact IndT_ker_zero_const_trw N Q hQ' h

end RamanujanPeterssonNebentypus
