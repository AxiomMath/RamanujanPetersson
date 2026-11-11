module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeAux

/-!
# Integer matrices as elements of `GL₂(ℝ)`, and their slash action

`glM_an2 M` is the image in `GL₂(ℝ)` of an integer matrix `M` with `det M ≠ 0` (and `1` if
`det M = 0`). It is multiplicative on matrices of nonzero determinant, agrees with the canonical
map on `SL₂(ℤ)`, and for `det M > 0` acts on the upper half plane by `τ ↦ (aτ + b)/(cτ + d)`, so
that the slash action of Mathlib reads
`(g ∣[k] glM_an2 M)(τ) = g(glM_an2 M • τ) (det M)^(k-1) (cτ + d)^(-k)`.

## Main definitions

* `glM_an2 M`: the integer matrix `M` as an element of `GL₂(ℝ)`.

## Main results

* `glM_an2_mul`: `glM_an2 (A * B) = glM_an2 A * glM_an2 B` for `det A, det B ≠ 0`.
* `glM_an2_sl`: on `SL₂(ℤ)`, `glM_an2` is the canonical map to `GL₂(ℝ)`.
* `coe_smul_glM_an2`: for `det M > 0`, `glM_an2 M • τ = mob M τ`.
* `slash_glM_an2`: for `det M > 0`,
  `(g ∣[k] glM_an2 M)(τ) = g(glM_an2 M • τ) (det M)^(k-1) (cτ + d)^(-k)`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson
open scoped MatrixGroups ModularForm
open UpperHalfPlane

/-- The determinant of an integer matrix cast to `ℝ` is the cast of its determinant. -/
theorem det_map_cast_an2 (M : Mat2) : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
  simp [Matrix.det_fin_two]

open Classical in
/-- `M ∈ M₂(ℤ)` as an element of `GL₂(ℝ)` (`1` if `det M = 0`). -/
def glM_an2 (M : Mat2) : GL (Fin 2) ℝ :=
  if h : M.det ≠ 0 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero (M.map (Int.cast : ℤ → ℝ)) (by
      rw [det_map_cast_an2]
      exact_mod_cast h)
  else 1

/-- For `det M ≠ 0`, the matrix underlying `glM_an2 M` is `M` with its entries cast to `ℝ`. -/
theorem coe_glM_an2 (M : Mat2) (h : M.det ≠ 0) :
    (glM_an2 M : Matrix (Fin 2) (Fin 2) ℝ) = M.map (Int.cast : ℤ → ℝ) := by
  simp [glM_an2, h]

/-- For `det M ≠ 0`, `det (glM_an2 M) = det M`. -/
theorem det_glM_an2 (M : Mat2) (h : M.det ≠ 0) :
    ((Matrix.GeneralLinearGroup.det (glM_an2 M) : ℝˣ) : ℝ) = (M.det : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_glM_an2 M h, det_map_cast_an2]

/-- `glM_an2` is multiplicative on matrices of nonzero determinant:
`glM_an2 (A * B) = glM_an2 A * glM_an2 B`. -/
theorem glM_an2_mul (A B : Mat2) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    glM_an2 (A * B) = glM_an2 A * glM_an2 B := by
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, coe_glM_an2 _ hAB, coe_glM_an2 _ hA, coe_glM_an2 _ hB]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For `γ ∈ SL₂(ℤ)`, `glM_an2 γ` is the image of `γ` under the canonical map `SL₂(ℤ) → GL₂(ℝ)`. -/
theorem glM_an2_sl (γ : SL(2, ℤ)) :
    glM_an2 (γ : Mat2) = Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) := by
  have h : (γ : Mat2).det ≠ 0 := by simp
  ext i j
  rw [coe_glM_an2 _ h]
  rfl

/-- For `det M ≠ 0`, the denominator of `glM_an2 M` at `z` is `jj M z = cz + d`. -/
theorem denom_glM_an2 (M : Mat2) (h : M.det ≠ 0) (z : ℂ) :
    denom (glM_an2 M) z = jj M z := by
  simp [denom, jj, coe_glM_an2 M h]

/-- For `det M ≠ 0`, the numerator of `glM_an2 M` at `z` is `az + b`. -/
theorem num_glM_an2 (M : Mat2) (h : M.det ≠ 0) (z : ℂ) :
    num (glM_an2 M) z = (M 0 0 : ℂ) * z + M 0 1 := by
  simp [num, coe_glM_an2 M h]

/-- For `0 < det M` and `τ ∈ ℍ`, `glM_an2 M • τ` is the Möbius image `mob M τ = (aτ + b)/(cτ + d)`.
-/
theorem coe_smul_glM_an2 (M : Mat2) (h : 0 < M.det) (τ : ℍ) :
    ((glM_an2 M • τ : ℍ) : ℂ) = mob M τ := by
  rw [coe_smul_of_det_pos (by rw [det_glM_an2 M h.ne']; exact_mod_cast h), denom_glM_an2 M h.ne',
    num_glM_an2 M h.ne']
  rfl

/-- For `0 < det M`: `(g ∣[k] glM_an2 M) τ = g (glM_an2 M • τ) · (det M)^(k-1) · (cτ + d)^(-k)`. -/
theorem slash_glM_an2 (k : ℤ) (g : ℍ → ℂ) (M : Mat2) (h : 0 < M.det) (τ : ℍ) :
    (g ∣[k] glM_an2 M) τ = g (glM_an2 M • τ) * (M.det : ℂ) ^ (k - 1) * jj M τ ^ (-k) := by
  have hd : (0 : ℝ) < M.det := by exact_mod_cast h
  have hσ : σ (glM_an2 M) = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [σ, ite_eq_left (by rw [det_glM_an2 M h.ne']; exact hd)]
  rw [ModularForm.slash_apply, denom_glM_an2 M h.ne', det_glM_an2 M h.ne', abs_of_pos hd, hσ]
  simp

end RamanujanPeterssonGeneral
