module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.FamInv
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Invariant families of nonpositive weight

Let `Φ : PVec N → ℂ → ℂ` be invariant under every `σ ∈ SL₂(ℤ)` for the weight-`(-w)` action `actF`,
with each member `Φ x`, `x` primitive, holomorphic on the upper half plane and bounded on some half
plane `Im z ≥ A`. Then each such `Φ x` vanishes on the upper half plane if `w > 0` and is constant
there if `w = 0`.

## Main results

* `slash_hfun_an3`: `Φ x ∣[-w] σ = Φ (x · σ)` on the upper half plane, for primitive `x`.
* `family_neg_an3`: `Φ x = 0` on the upper half plane if `w > 0`, and `Φ x` is constant there if
  `w = 0`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- If `Φ` is invariant under every `σ ∈ SL₂(ℤ)` and `x` is primitive, then
`(Φ x ∣[-w] σ) τ = Φ (x · σ) τ` for `τ ∈ ℍ`. -/
theorem slash_hfun_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hinv : ∀ σ, FamInvAn3 N w Φ σ) (x : PVec N) (hx : IsPrimAn3 N x) (σ : SL(2,ℤ)) (τ : ℍ) :
    ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ) τ = Φ (rowAct N x (σ : Mat2)) τ := by
  rw [slash_apply_SL_an3, coe_smul_SL_an3, mul_comm, ← actF_fiber_an3 N w σ Φ x τ]
  exact hinv σ _ (isPrim_rowAct_an3 σ hx) τ τ.2

/-- An element `σ` of `Γ(N)` fixes every `x ∈ (ZMod N)²`: `x · σ = x` (mod `N`). -/
theorem rowAct_Gamma_an3 {N : ℕ} (σ : SL(2,ℤ)) (hσ : σ ∈ Gamma N) (x : PVec N) :
    rowAct N x (σ : Mat2) = x := by
  rw [Gamma_mem] at hσ
  obtain ⟨h00, h01, h10, h11⟩ := hσ
  funext i
  fin_cases i <;> simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]

/-- If `Φ` is invariant under every `σ ∈ SL₂(ℤ)` and each `Φ x`, `x` primitive, is bounded on some
half plane `Im z ≥ A`, then `Φ x ∣[-w] σ` is bounded at `i∞` for primitive `x` and every `σ`. -/
theorem isBoundedAtImInfty_famInv_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hinv : ∀ σ, FamInvAn3 N w Φ σ)
    (hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖Φ x z‖ ≤ B)
    (x : PVec N) (hx : IsPrimAn3 N x) (σ : SL(2,ℤ)) :
    IsBoundedAtImInfty (((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ)) := by
  have : ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ) = fun τ : ℍ => Φ (rowAct N x (σ : Mat2)) τ :=
    funext (slash_hfun_an3 hinv x hx σ)
  rw [this, UpperHalfPlane.isBoundedAtImInfty_iff]
  obtain ⟨A, B, h⟩ := hbdd _ (isPrim_rowAct_an3 σ hx)
  exact ⟨B, A, fun τ hτ => h τ τ.2 hτ⟩

/-- Let `Φ` be invariant under every `σ ∈ SL₂(ℤ)`, with each `Φ x`, `x` primitive, holomorphic on
the upper half plane and bounded on some half plane `Im z ≥ A`. Then for primitive `x`, `Φ x = 0`
on the upper half plane if `0 < w`, and `Φ x` is constant there if `w = 0`. -/
theorem family_neg_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hinv : ∀ σ, FamInvAn3 N w Φ σ)
    (hhol : ∀ x, IsPrimAn3 N x → DifferentiableOn ℂ (Φ x) {z | 0 < z.im})
    (hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖Φ x z‖ ≤ B)
    (x : PVec N) (hx : IsPrimAn3 N x) :
    (0 < w → ∀ z : ℂ, 0 < z.im → Φ x z = 0) ∧
      (w = 0 → ∃ c, ∀ z : ℂ, 0 < z.im → Φ x z = c) := by
  have mk : ∀ k : ℤ, k = -(w:ℤ) →
      ∃ F : ModularForm ((Gamma N : Subgroup SL(2,ℤ)) : Subgroup (GL (Fin 2) ℝ)) k,
        ∀ τ : ℍ, F τ = Φ x τ := by
    intro k hk
    subst hk
    refine ⟨
      { toFun := fun τ : ℍ => Φ x τ
        slash_action_eq' := by
          rintro γ ⟨σ, hσ, rfl⟩
          have e : ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ σ) =
              ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ) := (ModularForm.SL_slash _ _).symm
          rw [e]
          funext τ
          rw [slash_hfun_an3 hinv x hx σ τ, rowAct_Gamma_an3 σ hσ]
        holo' := by
          rw [UpperHalfPlane.mdifferentiable_iff]
          refine (hhol x hx).congr fun z hz => ?_
          simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
        bdd_at_cusps' := by
          intro c hc
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
          rw [OnePoint.isBoundedAt_iff_exists_SL2Z hc]
          obtain ⟨g, hg⟩ := isCusp_SL2Z_iff'.mp hc
          exact ⟨g, hg.symm, isBoundedAtImInfty_famInv_an3 hinv hbdd x hx g⟩ }, fun _ => rfl⟩
  constructor
  · intro hw z hz
    obtain ⟨F, hF⟩ := mk (-(w:ℤ)) rfl
    have h0 := ModularForm.isZero_of_neg_weight (k := -(w:ℤ)) (by omega) F
    have := DFunLike.congr_fun h0 ⟨z, hz⟩
    rw [hF] at this
    simpa using this
  · intro hw
    subst hw
    obtain ⟨F, hF⟩ := mk 0 (by simp)
    obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero F
    refine ⟨c, fun z hz => ?_⟩
    have := congrFun hc ⟨z, hz⟩
    rw [hF] at this
    simpa using this

end RamanujanPeterssonGeneral
