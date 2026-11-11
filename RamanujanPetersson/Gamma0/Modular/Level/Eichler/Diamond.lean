module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Lift

/-!
# The diamond `⟨p⟩` acts trivially on the family of Eichler integrals

Let `f` be a cusp form of weight `w + 2` on `Γ₀(N)`, `F = eichFam N w f`, `p ∤ N` a prime, and
`pI = pScal p`. For `y` of additive order `N`, `F(u y) = F(y)` for every unit `u` of `ZMod N`, and
`(F|pI)(y) = p^w F(y)` on the upper half plane; that is, `Dalg p w = p^(-w) [pI]`, which acts as
the diamond operator `⟨p⟩`, fixes `F`.

## Main results

* `famF_unit_smul_an3`, `eichFam_unit_smul_an3`: for a unit `u` of `ZMod N` and `y` of additive
  order `N`, `famF N k f` and `eichFam N w f` take the same value at `u y` as at `y`.
* `actF_pScal_eichFam`: for a prime `p ∤ N` and `y` of additive order `N`,
  `actF N w (pScal p) (eichFam N w f) y z = p ^ w * eichFam N w f y z` on the upper half plane.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- A cusp form `f` of weight `k` on `Γ₀(N)` is invariant under `σ ∈ Γ₀(N)`: `f ∣[k] σ = f`. -/
theorem slash_eq_of_mem_Gamma0_an3 {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N) k)
    (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 N) : (⇑f ∣[k] σ) = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _ ⟨σ, hσ, rfl⟩

/-- Multiplying `y ∈ (ZMod N)²` by a unit `u` of `ZMod N` preserves its additive order. -/
theorem addOrderOf_unit_smul_an3 {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (y : PVec N) :
    addOrderOf (fun i => (u : ZMod N) * y i) = addOrderOf y := by
  have : (fun i => (u : ZMod N) * y i) = DistribSMul.toAddMonoidHom (PVec N) u y := by
    funext i; simp [Units.smul_def]
  rw [this]
  exact addOrderOf_injective _ (MulAction.injective u) y

/-- For a unit `u` of `ZMod N` and `y` of additive order `N`,
`famF N k f (fun i => u * y i) = famF N k f y`. -/
theorem famF_unit_smul_an3 {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N) k)
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    famF N k f (fun i => (u : ZMod N) * y i) = famF N k f y := by
  have hy' : addOrderOf (fun i => (u : ZMod N) * y i) = N := by
    rw [addOrderOf_unit_smul_an3]; exact hy
  set γ' := liftSL N (fun i => (u : ZMod N) * y i) with hγ'
  set γ := liftSL N y with hγ
  have hσ : γ' * γ⁻¹ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have e1 := liftSL_spec_an3 N _ hy' 0
    have e2 := liftSL_spec_an3 N _ hy' 1
    have e3 := liftSL_spec_an3 N y hy 0
    have e4 := liftSL_spec_an3 N y hy 1
    rw [← hγ'] at e1 e2
    rw [← hγ] at e3 e4
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg]
    rw [e1, e2, e3, e4]
    ring
  have key : γ' = (γ' * γ⁻¹) * γ := by group
  have h2 : (⇑f ∣[k] γ') = ⇑f ∣[k] γ := by
    conv_lhs => rw [key]
    rw [SlashAction.slash_mul, slash_eq_of_mem_Gamma0_an3 f _ hσ]
  funext z
  unfold famF
  split_ifs with h
  · rw [← hγ', ← hγ, h2]
  · rfl

/-- For a unit `u` of `ZMod N` and `y` of additive order `N`,
`eichFam N w f (fun i => u * y i) = eichFam N w f y`. -/
theorem eichFam_unit_smul_an3 {N : ℕ} [NeZero N] {w : ℕ} (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    eichFam N w f (fun i => (u : ZMod N) * y i) = eichFam N w f y := by
  unfold eichFam
  rw [famF_unit_smul_an3 f u y hy]

/-- For a prime `p ∤ N`, `y` of additive order `N` and `0 < z.im`, the scalar matrix `pScal p = pI`
acts on the family of Eichler integrals as multiplication by `p ^ w`:
`actF N w (pScal p) (eichFam N w f) y z = p ^ w * eichFam N w f y z`. -/
theorem actF_pScal_eichFam (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (y : PVec N) (hy : addOrderOf y = N) (z : ℂ)
    (hz : 0 < z.im) :
    actF N w (pScal p) (eichFam N w f) y z = (p : ℂ) ^ w * eichFam N w f y z := by
  have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN
  set u : (ZMod N)ˣ := (ZMod.unitOfCoprime p hcop)⁻¹ with hu
  have hup : (u : ZMod N) * p = 1 := by
    have h1 := (ZMod.unitOfCoprime p hcop).inv_mul
    simpa [hu, ZMod.coe_unitOfCoprime] using h1
  have hrow : ∀ x : PVec N, rowAct N x (pScal p) = y ↔ x = fun i => (u : ZMod N) * y i := by
    intro x
    have hx : rowAct N x (pScal p) = fun i => (p : ZMod N) * x i := by
      funext i
      fin_cases i <;> simp [rowAct, matN, pScal, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        ring
    rw [hx]
    constructor
    · intro h
      funext i
      have h' := congrFun h i
      linear_combination (u : ZMod N) * h' + (-(x i)) * hup
    · intro h
      subst h
      funext i
      linear_combination (y i) * hup
  have hfib : (Finset.univ.filter fun x : PVec N => rowAct N x (pScal p) = y) =
      {fun i => (u : ZMod N) * y i} := by
    ext x; simp [hrow]
  have hjj : jj (pScal p) z = p := by simp [jj, pScal]
  have hmob : mob (pScal p) z = z := by
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    unfold mob
    rw [hjj]
    simp [pScal]
    field_simp
  unfold actF
  rw [hfib, Finset.sum_singleton, hjj, hmob, eichFam_unit_smul_an3 f u y hy]

end RamanujanPeterssonGeneral
