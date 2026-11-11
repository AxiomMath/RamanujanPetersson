module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.ActF
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Families of functions invariant under `SL₂(ℤ)`

A family `Φ : PVec N → ℂ → ℂ` is invariant under `σ ∈ SL₂(ℤ)` if `actF N w σ Φ y z = Φ y z` for
every primitive `y` (of additive order `N`) and every `z` in the upper half plane. The elements of
`SL₂(ℤ)` under which `Φ` is invariant form a subgroup, so a family invariant under `S` and `T` is
invariant under `SL₂(ℤ)`. For `σ ∈ SL₂(ℤ)` and `τ ∈ ℍ`, `actF N w σ Φ (x · σ) τ = (Φ x ∣[-w] σ) τ`.

## Main definitions

* `IsPrimAn3 N x`: `x ∈ (ZMod N)²` has additive order `N`.
* `FamInvAn3 N w Φ σ`: `Φ` is invariant under `σ`, at primitive vectors and on the upper half
  plane.

## Main results

* `slash_apply_SL_an3`: `(h ∣[-w] σ) τ = h (σ • τ) * (jj σ τ) ^ w` for `σ ∈ SL₂(ℤ)`.
* `actF_fiber_an3`: `actF N w σ Φ (x · σ) z = jj σ z ^ w * Φ x (mob σ z)` for `σ ∈ SL₂(ℤ)`.
* `famInv_of_gen_an3`: a family invariant under `S` and `T` is invariant under every `σ ∈ SL₂(ℤ)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset UpperHalfPlane
open scoped MatrixGroups ModularForm

/-- For `σ ∈ SL₂(ℤ)`, the automorphy factor `denom σ τ` of `σ` viewed in `GL₂(ℝ)` is
`jj σ τ = cτ + d`. -/
theorem jj_eq_denom_an3 (σ : SL(2,ℤ)) (τ : ℂ) :
    denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) σ))
      τ = jj (σ : Mat2) τ := by
  simp [denom, jj]

/-- For `σ ∈ SL₂(ℤ)` and `τ ∈ ℍ`, the point `σ • τ` is the Möbius image `mob σ τ`. -/
theorem coe_smul_SL_an3 (σ : SL(2,ℤ)) (τ : ℍ) : ((σ • τ : ℍ) : ℂ) = mob (σ : Mat2) τ := by
  unfold mob jj
  simp [UpperHalfPlane.specialLinearGroup_apply]

/-- The slash action of weight `-w` of `σ ∈ SL₂(ℤ)`: `(h ∣[-w] σ) τ = h (σ • τ) * (jj σ τ) ^ w`. -/
theorem slash_apply_SL_an3 (w : ℕ) (h : ℍ → ℂ) (σ : SL(2,ℤ)) (τ : ℍ) :
    (h ∣[-(w:ℤ)] σ) τ = h (σ • τ) * (jj (σ : Mat2) (τ : ℂ)) ^ w := by
  rw [ModularForm.SL_slash_apply, jj_eq_denom_an3]
  simp

/-- An element of `SL₂(ℤ)` has determinant `1` as an integer matrix. -/
theorem det_SL_an3 (σ : SL(2,ℤ)) : (σ : Mat2).det = 1 := σ.2

/-- For `σ ∈ SL₂(ℤ)` and `0 < z.im`, `0 < (mob σ z).im`. -/
theorem mob_im_SL_an3 (σ : SL(2,ℤ)) {z : ℂ} (hz : 0 < z.im) : 0 < (mob (σ : Mat2) z).im :=
  mob_im (by rw [det_SL_an3]; exact one_pos) hz

/-- `x ∈ (ZMod N)²` is primitive: its additive order is `N`. -/
abbrev IsPrimAn3 (N : ℕ) (x : PVec N) : Prop := addOrderOf x = N

/-- For `σ ∈ SL₂(ℤ)`, `x · σ` is primitive when `x` is. -/
theorem isPrim_rowAct_an3 {N : ℕ} (σ : SL(2,ℤ)) {x : PVec N} (hx : IsPrimAn3 N x) :
    IsPrimAn3 N (rowAct N x (σ : Mat2)) := by
  unfold IsPrimAn3 at *
  rw [addOrderOf_rowAct_an3 N x (det_SL_an3 σ), hx]

/-- For `σ ∈ SL₂(ℤ)`, `x` is primitive when `x · σ` is. -/
theorem isPrim_of_rowAct_an3 {N : ℕ} (σ : SL(2,ℤ)) {x : PVec N}
    (hx : IsPrimAn3 N (rowAct N x (σ : Mat2))) : IsPrimAn3 N x := by
  unfold IsPrimAn3 at *
  rwa [addOrderOf_rowAct_an3 N x (det_SL_an3 σ)] at hx

/-- For `σ ∈ SL₂(ℤ)`, the sum defining `actF N w σ Φ` at `x · σ` has the single term `x`:
`actF N w σ Φ (x · σ) z = jj σ z ^ w * Φ x (mob σ z)`. -/
theorem actF_fiber_an3 (N : ℕ) [NeZero N] (w : ℕ) (σ : SL(2,ℤ)) (Φ : PVec N → ℂ → ℂ)
    (x : PVec N) (z : ℂ) :
    actF N w (σ : Mat2) Φ (rowAct N x (σ : Mat2)) z = jj (σ : Mat2) z ^ w * Φ x (mob (σ : Mat2) z) := by
  classical
  unfold actF
  have : (Finset.univ.filter fun x' : PVec N => rowAct N x' (σ : Mat2) = rowAct N x (σ : Mat2)) =
      {x} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have := congrArg (fun v => rowAct N v (σ : Mat2).adjugate) h
      simpa [rowAct_adjugate_an3 N _ (det_SL_an3 σ)] using this
    · rintro rfl; rfl
  rw [this, Finset.sum_singleton]

/-- For `σ ∈ SL₂(ℤ)`: if `Ψ` and `Ψ'` agree at primitive vectors on the upper half plane, then
`actF N w σ Ψ y z = actF N w σ Ψ' y z` for primitive `y` and `0 < z.im`. -/
theorem actF_congr_an3 (N : ℕ) [NeZero N] (w : ℕ) (σ : SL(2,ℤ)) {Ψ Ψ' : PVec N → ℂ → ℂ}
    (h : ∀ u, IsPrimAn3 N u → ∀ z : ℂ, 0 < z.im → Ψ u z = Ψ' u z)
    {y : PVec N} (hy : IsPrimAn3 N y) {z : ℂ} (hz : 0 < z.im) :
    actF N w (σ : Mat2) Ψ y z = actF N w (σ : Mat2) Ψ' y z := by
  unfold actF
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : rowAct N u (σ : Mat2) = y := by simpa using hu
  have : IsPrimAn3 N u := isPrim_of_rowAct_an3 σ (by rw [hu']; exact hy)
  rw [h u this _ (mob_im_SL_an3 σ hz)]

/-- The identity of `SL₂(ℤ)` acts trivially: `actF N w 1 Φ y z = Φ y z`. -/
theorem actF_one_an3 (N : ℕ) [NeZero N] (w : ℕ) (Φ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    actF N w (1 : SL(2,ℤ)) Φ y z = Φ y z := by
  have := actF_fiber_an3 N w (1 : SL(2,ℤ)) Φ y z
  simpa [rowAct_one_an3, jj, mob] using this

/-- `Φ` is invariant under `σ ∈ SL₂(ℤ)`: `actF N w σ Φ y z = Φ y z` for every primitive `y` and
every `z` with `0 < z.im`. -/
def FamInvAn3 (N : ℕ) [NeZero N] (w : ℕ) (Φ : PVec N → ℂ → ℂ) (σ : SL(2,ℤ)) : Prop :=
  ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w (σ : Mat2) Φ y z = Φ y z

/-- A family invariant under `σ` and under `τ` is invariant under `σ * τ`. -/
theorem FamInvAn3.mul_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ} {σ τ : SL(2,ℤ)}
    (h1 : FamInvAn3 N w Φ σ) (h2 : FamInvAn3 N w Φ τ) : FamInvAn3 N w Φ (σ * τ) := by
  intro y hy z hz
  rw [Matrix.SpecialLinearGroup.coe_mul,
    actF_mul_an3 N w (by rw [det_SL_an3]; exact one_pos) (by rw [det_SL_an3]; exact one_pos) Φ y hz,
    actF_congr_an3 N w τ (Ψ' := Φ) (fun u hu z hz => h1 u hu z hz) hy hz]
  exact h2 y hy z hz

/-- A family invariant under `σ` is invariant under `σ⁻¹`. -/
theorem FamInvAn3.inv_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ} {σ : SL(2,ℤ)}
    (h : FamInvAn3 N w Φ σ) : FamInvAn3 N w Φ σ⁻¹ := by
  intro y hy z hz
  have key := actF_mul_an3 N w (M := (σ : Mat2)) (M' := ((σ⁻¹ : SL(2,ℤ)) : Mat2))
    (by rw [det_SL_an3]; exact one_pos) (by rw [det_SL_an3]; exact one_pos) Φ y hz
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel] at key
  have := actF_one_an3 N w Φ y z
  rw [Matrix.SpecialLinearGroup.coe_one] at key
  have e : actF N w (1 : Mat2) Φ y z = Φ y z := by
    simpa using actF_one_an3 N w Φ y z
  rw [e] at key
  rw [key]
  exact (actF_congr_an3 N w σ⁻¹ (fun u hu z hz => h u hu z hz) hy hz).symm

/-- A family invariant under `matS` and `matT` (at primitive vectors, on the upper half plane) is
invariant under every `σ ∈ SL₂(ℤ)`. -/
theorem famInv_of_gen_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hS : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matS Φ y z = Φ y z)
    (hT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT Φ y z = Φ y z)
    (σ : SL(2,ℤ)) : FamInvAn3 N w Φ σ := by
  have hσ : σ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have : ((ModularGroup.S : SL(2,ℤ)) : Mat2) = matS := by
        rw [ModularGroup.coe_S]; rfl
      intro y hy z hz; rw [this]; exact hS y hy z hz
    · have : ((ModularGroup.T : SL(2,ℤ)) : Mat2) = matT := by
        rw [ModularGroup.coe_T]; rfl
      intro y hy z hz; rw [this]; exact hT y hy z hz
  | one => intro y hy z hz; exact actF_one_an3 N w Φ y z
  | mul a b _ _ ha hb => exact ha.mul_an3 hb
  | inv a _ ha => exact ha.inv_an3

end RamanujanPeterssonGeneral
