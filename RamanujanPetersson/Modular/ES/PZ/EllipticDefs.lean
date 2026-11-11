module

public import RamanujanPetersson.Modular.ES.PZ.Element
public import Mathlib.NumberTheory.Modular
public import RamanujanPetersson.Modular.ES.ClassGlue
public import RamanujanPetersson.Modular.ES.PZ.ChiF
public import RamanujanPetersson.Modular.ES.PZ.EllipticAux

/-!
# Elliptic matrices, their fixed points and class sums

An integer matrix `M` is elliptic if `tr(M)² < 4 det M`; it then has a unique fixed point in `ℍ`.

## Main definitions

* `classSumHat`: the sum of `f N + f (-N)` over the `±`-conjugacy class of `M₀`.
* `IsElliptic`: `tr(M)² < 4 det M`.
* `ellFixedPt`: the fixed point in `ℍ` of an elliptic matrix.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane

/-- The sum of `f N + f (-N)` over the `N` with `PMConj M₀ N` (a `finsum`). -/
def classSumHat (f : Mat2 → ℚ) (M₀ : Mat2) : ℚ := ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, pzHat f N

/-- `M` is elliptic: `tr(M)² < 4 det M`. -/
def IsElliptic (M : Mat2) : Prop := M.trace ^ 2 < 4 * M.det

/-! ### Elliptic classes (the fundamental domain `F`) -/

/-- An elliptic matrix has nonzero lower-left entry. -/
theorem IsElliptic.c_ne_zero {M : Mat2} (h : IsElliptic M) : M 1 0 ≠ 0 := by
  intro hc
  simp only [IsElliptic, Matrix.trace_fin_two, Matrix.det_fin_two, hc, mul_zero, sub_zero] at h
  nlinarith [sq_nonneg (M 0 0 - M 1 1)]

/-- An elliptic matrix has positive determinant. -/
theorem IsElliptic.det_pos {M : Mat2} (h : IsElliptic M) : 0 < M.det := by
  have := sq_nonneg M.trace
  unfold IsElliptic at h
  linarith

open Classical in
/-- The fixed point `((a - d) + i sgn(c) √(4 det - t²)) / (2c)` in `ℍ` of an elliptic matrix
`[[a, b], [c, d]]` of trace `t`, and `i` for a matrix that is not elliptic. -/
def ellFixedPt (N : Mat2) : ℍ :=
  if h : IsElliptic N then
    ⟨(((N 0 0 - N 1 1 : ℤ) : ℂ) + Complex.I * (SignType.sign (N 1 0) : ℝ) *
        Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ)) / (2 * (N 1 0 : ℂ)), by
      have hD : 0 < 4 * N.det - N.trace ^ 2 := by unfold IsElliptic at h; linarith
      exact ell_pt_im_pos _ _ _ h.c_ne_zero hD⟩
  else UpperHalfPlane.I

end RamanujanPetersson
