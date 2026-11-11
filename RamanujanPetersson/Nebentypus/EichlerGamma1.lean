module

public import RamanujanPetersson.Nebentypus.BranchBasic
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.LiftAn1
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Diamond
public import RamanujanPetersson.Gamma0.Modular.Level.EigenMask
public import RamanujanPetersson.Nebentypus.ParitySymbols

/-!
# Eichler integrals of cusp forms for `Γ₁(N)` with nebentypus

For a cusp form `f` of weight `w + 2` for `Γ₁(N)`, the Eichler integrals of its slash translates
`f ∣ liftSL N x`, indexed by the rows `x ∈ (ℤ/Nℤ)²`, form a family `eichFam₁ N w f`. If `f` has
nebentypus `χ`, multiplying a primitive row by a unit `u` multiplies the family by `χ(u)`; in
particular `x ↦ -x` multiplies it by `χ(-1)`. The family is fixed by `T`, and for a prime `p ∤ N`
the scalar matrix `pI` acts on it by `p^w χ(p⁻¹)`.

## Main definitions

* `famF₁`: the slash translates `f ∣[k] liftSL N x` of `f`.
* `eichFam₁`: their Eichler integrals.
* `Fm₁`: the family `eichFam₁` masked to primitive rows.

## Main results

* `slash_eq_of_row_gamma1`: `f ∣ A = f ∣ B` if `A`, `B` have the same bottom row modulo `N`.
* `eichFam₁_unit_smul`: `eichFam₁ (u y) = χ(u) • eichFam₁ y` for a unit `u`.
* `Fm₁_T`, `Fm₁_pScal`: the actions of `T` and of `pI` on `Fm₁ f`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset MeasureTheory
open CongruenceSubgroup RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4
open scoped MatrixGroups ModularForm

/-- The slash translate `z ↦ (f ∣[k] liftSL N x)(z)` of a cusp form `f` for `Γ₁(N)`, where
`liftSL N x ∈ SL(2, ℤ)` has bottom row `x` modulo `N` when `x` is primitive; it is `0` off the
upper half-plane. -/
def famF₁ (N : ℕ) (k : ℤ) (f : CuspForm (Gamma1 N) k)
    (x : PVec N) (z : ℂ) : ℂ :=
  if h : 0 < z.im then
    (⇑f ∣[k] liftSL N x) (UpperHalfPlane.mk z h)
  else
    0

/-- The Eichler integrals `eich w (famF₁ N (w + 2) f x)` of the slash translates of a cusp form `f`
of weight `w + 2` for `Γ₁(N)`, indexed by `x : PVec N`. -/
def eichFam₁ (N w : ℕ) (f : CuspForm (Gamma1 N) ((w : ℤ) + 2))
    (x : PVec N) : ℂ → ℂ :=
  eich w (famF₁ N ((w : ℤ) + 2) f x)

/-- If `A, B ∈ SL(2, ℤ)` have the same bottom row modulo `N`, then `A B⁻¹ ∈ Γ₁(N)`, so
`f ∣[k] A = f ∣[k] B` for every cusp form `f` for `Γ₁(N)`. -/
theorem slash_eq_of_row_gamma1 {N : ℕ} {k : ℤ}
    (f : CuspForm (Gamma1 N) k) (A B : SL(2, ℤ))
    (h : ∀ i, ((A 1 i : ℤ) : ZMod N) = ((B 1 i : ℤ) : ZMod N)) :
    (⇑f ∣[k] A) = ⇑f ∣[k] B := by
  have hmem : A * B⁻¹ ∈ Gamma1 N := by
    rw [Gamma1_mem]
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    constructor
    · rw [← h0, ← h1]
      have hd := congrArg (fun n : ℤ => (n : ZMod N))
        (Matrix.SpecialLinearGroup.det_coe A)
      rw [Matrix.det_fin_two] at hd
      push_cast at hd
      linear_combination hd
    constructor
    · rw [h0, h1]
      have hd := congrArg (fun n : ℤ => (n : ZMod N))
        (Matrix.SpecialLinearGroup.det_coe B)
      rw [Matrix.det_fin_two] at hd
      push_cast at hd
      linear_combination hd
    · rw [h0, h1]
      ring
  have hA : A = (A * B⁻¹) * B := by group
  conv_lhs => rw [hA]
  rw [SlashAction.slash_mul]
  congr 1
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _
    (Subgroup.mem_map_of_mem (Matrix.SpecialLinearGroup.mapGL ℝ) hmem)


private lemma rowAct_matT_gamma1 {N : ℕ} (y : PVec N) :
    rowAct N y matT = ![y 0, y 0 + y 1] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matT, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma fibre_matT_gamma1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matT = x) = {![x 0, x 1 - x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matT_gamma1]
  constructor
  · intro h
    have h0 : y 0 = x 0 := by simpa using congrFun h 0
    have h1 : y 0 + y 1 = x 1 := by simpa using congrFun h 1
    ext i
    fin_cases i
    · simpa using h0
    · simp [← h1, h0]
  · intro h
    subst h
    ext i
    fin_cases i <;> simp

private lemma addOrderOf_T_gamma1 {N : ℕ} [NeZero N] {x : PVec N}
    (hx : addOrderOf x = N) :
    addOrderOf (![x 0, x 1 - x 0] : PVec N) = N := by
  let g : PVec N →+ PVec N := AddMonoidHom.mk' (fun y => ![y 0, y 1 - y 0]) (by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring)
  have hg : Function.Injective g := by
    intro a b hab
    have h0 : a 0 = b 0 := by simpa [g] using congrFun hab 0
    have h1 : a 1 - a 0 = b 1 - b 0 := by simpa [g] using congrFun hab 1
    ext i
    fin_cases i
    · exact h0
    · simp only [Fin.mk_one]
      rw [h0] at h1
      simpa using h1
  have h := addOrderOf_injective g hg x
  rw [hx] at h
  exact h

private lemma slash_T_apply_gamma1 (h : UpperHalfPlane → ℂ) (k : ℤ)
    (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.T) τ = h ((1 : ℝ) +ᵥ τ) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) (τ : ℂ) = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [UpperHalfPlane.modular_T_smul, hd]
  simp

private lemma T_row_gamma1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.T) 1 0 : ℤ) = L 1 0 ∧
      ((L * ModularGroup.T) 1 1 : ℤ) = L 1 0 + L 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    ModularGroup.coe_T]

/-- For a primitive row `x` (`addOrderOf x = N`) and `Im z > 0`, the action of `T` fixes the
Eichler family: `actF N w T (eichFam₁ N w f) x z = eichFam₁ N w f x z`. -/
theorem actF_T_eichFam₁ (N : ℕ) [NeZero N] (w : ℕ)
    (f : CuspForm (Gamma1 N) ((w : ℤ) + 2))
    (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) (hz : 0 < z.im) :
    actF N w matT (eichFam₁ N w f) x z = eichFam₁ N w f x z := by
  set x' : PVec N := ![x 0, x 1 - x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_T_gamma1 hx
  have hslash :
      ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.T) =
        ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_gamma1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := T_row_gamma1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.T) 1 0 : ℤ) : ZMod N) =
        (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.T) 1 1 : ℤ) : ZMod N) =
        (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h'', h2]
      simp [hx']
  have hfam : ∀ τ : ℂ, 0 < τ.im →
      famF₁ N ((w : ℤ) + 2) f x' (τ + 1) =
        famF₁ N ((w : ℤ) + 2) f x τ := by
    intro τ hτ
    have hτ1 : 0 < (τ + 1).im := by simpa using hτ
    simp only [famF₁, dite_eq_left hτ, dite_eq_left hτ1]
    have ht := congrFun hslash (UpperHalfPlane.mk τ hτ)
    rw [slash_T_apply_gamma1] at ht
    have e : UpperHalfPlane.mk (τ + 1) hτ1 =
        (1 : ℝ) +ᵥ UpperHalfPlane.mk τ hτ := by
      ext
      simp [UpperHalfPlane.coe_vadd, add_comm]
    rw [e]
    exact ht
  unfold actF
  rw [fibre_matT_gamma1, Finset.sum_singleton]
  have hj : jj matT z = 1 := by simp [jj, matT]
  have hm : mob matT z = z + 1 := by
    simp only [mob, hj, div_one]
    simp [matT]
  rw [hj, hm, one_pow, one_mul]
  unfold eichFam₁ eich
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hpos : 0 < (z + Complex.I * t).im := by
    have ht0 : (0 : ℝ) < t := ht
    simpa using add_pos_of_pos_of_nonneg hz (by simpa using ht0.le)
  have he := hfam _ hpos
  rw [show z + 1 + Complex.I * t = z + Complex.I * t + 1 by ring, he]


private theorem mul_inv_mem_Gamma0_gamma1 (N : ℕ) (γ γ' : SL(2, ℤ)) (u : ZMod N)
    (h0 : ((γ' 1 0 : ℤ) : ZMod N) = u * (γ 1 0 : ℤ))
    (h1 : ((γ' 1 1 : ℤ) : ZMod N) = u * (γ 1 1 : ℤ)) :
    γ' * γ⁻¹ ∈ Gamma0 N := by
  rw [Gamma0_mem]
  have he : (γ' * γ⁻¹) 1 0 = γ' 1 0 * γ 1 1 - γ' 1 1 * γ 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [he]
  push_cast
  rw [h0, h1]
  ring

private theorem mul_inv_bottom_right_gamma1 (N : ℕ) (γ γ' : SL(2, ℤ)) (u : ZMod N)
    (h0 : ((γ' 1 0 : ℤ) : ZMod N) = u * (γ 1 0 : ℤ))
    (h1 : ((γ' 1 1 : ℤ) : ZMod N) = u * (γ 1 1 : ℤ)) :
    (((γ' * γ⁻¹) 1 1 : ℤ) : ZMod N) = u := by
  have he : (γ' * γ⁻¹) 1 1 = -γ' 1 0 * γ 0 1 + γ' 1 1 * γ 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  rw [he]
  push_cast
  rw [h0, h1]
  have hdet :
      ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) -
          ((γ 0 1 : ℤ) : ZMod N) * ((γ 1 0 : ℤ) : ZMod N) = 1 := by
    have hd := congrArg (fun n : ℤ => (n : ZMod N))
      (Matrix.SpecialLinearGroup.det_coe γ)
    rw [Matrix.det_fin_two] at hd
    push_cast at hd
    exact hd
  linear_combination u * hdet

/-- For a cusp form `f` with nebentypus `χ` and a primitive row `x`,
`famF₁ N k f (-x) = χ(-1) famF₁ N k f x`. -/
theorem famF₁_neg {N : ℕ} [NeZero N] {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N k χ)
    (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) :
    famF₁ N k f.toCuspForm (-x) z = χ (-1) * famF₁ N k f.toCuspForm x z := by
  unfold famF₁
  split_ifs with hz
  · have hx' : addOrderOf (-x) = N := by
      rw [addOrderOf_neg]
      exact hx
    have r1 := liftSL_row_an1 hx
    have r2 := liftSL_row_an1 hx'
    have h0 : (((liftSL N (-x)) 1 0 : ℤ) : ZMod N) =
        (-1 : ZMod N) * ((liftSL N x) 1 0 : ℤ) := by
      rw [congrFun r2 0, congrFun r1 0]
      simp
    have h1 : (((liftSL N (-x)) 1 1 : ℤ) : ZMod N) =
        (-1 : ZMod N) * ((liftSL N x) 1 1 : ℤ) := by
      rw [congrFun r2 1, congrFun r1 1]
      simp
    let g : SL(2, ℤ) := liftSL N (-x) * (liftSL N x)⁻¹
    have hg0 : g ∈ Gamma0 N := mul_inv_mem_Gamma0_gamma1 N _ _ (-1) h0 h1
    have hgd : ((g 1 1 : ℤ) : ZMod N) = -1 :=
      mul_inv_bottom_right_gamma1 N _ _ (-1) h0 h1
    have hinv : (⇑f.toCuspForm ∣[k] g) = χ (-1) • (⇑f.toCuspForm : UpperHalfPlane → ℂ) := by
      simpa [hgd] using f.nebentypus g hg0
    have hdecomp : liftSL N (-x) = g * liftSL N x := by
      dsimp [g]
      group
    conv_lhs => rw [hdecomp, SlashAction.slash_mul, hinv]
    simp [Pi.smul_apply, smul_eq_mul]
  · simp

/-- For a cusp form `f` with nebentypus `χ` and a primitive row `x`,
`eichFam₁ N w f (-x) = χ(-1) • eichFam₁ N w f x`. -/
theorem eichFam₁_neg {N : ℕ} [NeZero N] (w : ℕ) {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (x : PVec N) (hx : addOrderOf x = N) :
    eichFam₁ N w f.toCuspForm (-x) = χ (-1) • eichFam₁ N w f.toCuspForm x := by
  funext z
  unfold eichFam₁ eich
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [famF₁_neg f x hx]
  ring

/-- If `χ(-1) = (-1)^w`, then `eichFam₁ N w f (-x) = (-1)^w • eichFam₁ N w f x` for every primitive
row `x`. -/
theorem eichFam₁_neg_of_parity {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = (-1 : ℂ) ^ w) (x : PVec N) (hx : addOrderOf x = N) :
    eichFam₁ N w f.toCuspForm (-x) =
      ((-1 : ℂ) ^ w) • eichFam₁ N w f.toCuspForm x := by
  rw [eichFam₁_neg w f x hx, hχ]


/-- If `Ψ (-x) = centralScalar w · Ψ x` for all `x`, then `actF N w (-M) Ψ = actF N w M Ψ`. -/
theorem actF_neg_of_centralParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (Ψ : PVec N → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w * Ψ x z)
    (y : PVec N) (z : ℂ) :
    actF N w (-M) Ψ y z = actF N w M Ψ y z := by
  rw [actF_def, actF_def, mob_neg, jj_neg]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [← neg_eq_iff_eq_neg.mpr hx.symm]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [hx]
    simp
  · intro x _
    rw [hΨ]
    rw [show (-jj M z) ^ w = centralScalar w * jj M z ^ w by
      unfold centralScalar
      rw [neg_eq_neg_one_mul, mul_pow]]
    ac_rfl

/-- If `ξ` and `ξ'` agree modulo `±1` (`PMEq`) and `Ψ (-x) = centralScalar w · Ψ x` for all `x`,
then `algActF N w ξ Ψ = algActF N w ξ' Ψ`. -/
theorem algActF_pmEq_of_centralParity (N : ℕ) [NeZero N] (w : ℕ)
    {ξ ξ' : HeckeAlg} (h : PMEq ξ ξ') (Ψ : PVec N → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w * Ψ x z)
    (y : PVec N) (z : ℂ) :
    algActF N w ξ Ψ y z = algActF N w ξ' Ψ y z := by
  rw [algActF_def, algActF_def]
  exact linA_pmEq _ (fun M => actF_neg_of_centralParity N w M Ψ hΨ y z) h

/-- If `Ψ (-x) = centralScalar w · Ψ x` for all `x`, then the same holds for `actF N w M Ψ`. -/
theorem actF_centralParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (Ψ : PVec N → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w * Ψ x z)
    (y : PVec N) (z : ℂ) :
    actF N w M Ψ (-y) z = centralScalar w * actF N w M Ψ y z := by
  rw [actF_def, actF_def, Finset.mul_sum]
  show
    (∑ x : PVec N with rowAct N x M = -y,
        jj M z ^ w * Ψ x (mob M z)) =
      ∑ x : PVec N with rowAct N x M = y,
        centralScalar w * (jj M z ^ w * Ψ x (mob M z))
  refine Finset.sum_nbij' (fun x : PVec N => -x) (fun x : PVec N => -x)
    ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
  · intro x _
    rw [hΨ]
    calc
      jj M z ^ w * Ψ x (mob M z) =
          jj M z ^ w * Ψ x (mob M z) *
            (centralScalar w * centralScalar w) := by
              rw [centralScalar_mul_self, mul_one]
      _ = centralScalar w *
          (jj M z ^ w * (centralScalar w * Ψ x (mob M z))) := by ring

/-- If `Ψ (-x) = centralScalar w · Ψ x` for all `x`, then the same holds for `algActF N w ξ Ψ`. -/
theorem algActF_centralParity (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg)
    (Ψ : PVec N → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w * Ψ x z)
    (y : PVec N) (z : ℂ) :
    algActF N w ξ Ψ (-y) z = centralScalar w * algActF N w ξ Ψ y z := by
  rw [algActF_def, algActF_def]
  simp only [linA, actF_centralParity N w _ Ψ hΨ y z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  ring

/-- The Eichler family `eichFam₁ N w f` of a cusp form `f` with nebentypus, masked by `msk` to
primitive rows and the upper half-plane. -/
def Fm₁ {N : ℕ} {w : ℕ} {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ) :
    PVec N → ℂ → ℂ :=
  msk N (eichFam₁ N w f.toCuspForm)

private theorem goodMat_T_gamma1 (N : ℕ) : GoodMat N matT :=
  ⟨by simp [matT, Matrix.det_fin_two], by simp [matT, Matrix.det_fin_two]⟩

/-- The action of `T` fixes the masked family: `actF N w T (Fm₁ f) = Fm₁ f`. -/
theorem Fm₁_T {N : ℕ} [NeZero N] {w : ℕ} {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (y : PVec N) (z : ℂ) :
    actF N w matT (Fm₁ f) y z = Fm₁ f y z := by
  unfold Fm₁
  rw [actF_msk N w matT (goodMat_T_gamma1 N) _ y z]
  unfold msk
  split_ifs with h
  · exact actF_T_eichFam₁ N w f.toCuspForm y h.1 z h.2
  · rfl

/-- `Fm₁ f x 0 = 0`. -/
@[simp] theorem Fm₁_zero {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (x : PVec N) : Fm₁ f x 0 = 0 := by
  simp [Fm₁, msk]

/-- If `χ(-1) = centralScalar w`, then `Fm₁ f (-x) = centralScalar w · Fm₁ f x`. -/
theorem Fm₁_centralParity {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w) (x : PVec N) (z : ℂ) :
    Fm₁ f (-x) z = centralScalar w * Fm₁ f x z := by
  unfold Fm₁ msk
  by_cases hx : addOrderOf x = N
  · have hx' : addOrderOf (-x) = N := by
      rw [addOrderOf_neg]
      exact hx
    by_cases hz : 0 < z.im
    · rw [ite_eq_left ⟨hx', hz⟩, ite_eq_left ⟨hx, hz⟩,
        eichFam₁_neg w f x hx, hχ]
      rfl
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
      simp
  · have hx' : ¬ addOrderOf (-x) = N := by
      rwa [addOrderOf_neg]
    rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
    simp


/-- For a cusp form `f` with nebentypus `χ`, a unit `u` and a primitive row `y`, multiplying the
row by `u` multiplies the slash translate by `χ(u)`: `famF₁ (u y) = χ(u) • famF₁ y`. -/
theorem famF₁_unit_smul {N : ℕ} [NeZero N] {k : ℤ}
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N k χ)
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    famF₁ N k f.toCuspForm (fun i => (u : ZMod N) * y i) =
      χ (u : ZMod N) • famF₁ N k f.toCuspForm y := by
  have hy' : addOrderOf (fun i => (u : ZMod N) * y i) = N := by
    rw [addOrderOf_unit_smul_an3]
    exact hy
  set γ' := liftSL N (fun i => (u : ZMod N) * y i) with hγ'
  set γ := liftSL N y with hγ
  have r' := liftSL_row_an1 hy'
  have r := liftSL_row_an1 hy
  have h0 : (((γ' 1 0 : ℤ) : ZMod N)) = (u : ZMod N) * (γ 1 0 : ℤ) := by
    rw [hγ', hγ, congrFun r' 0, congrFun r 0]
  have h1 : (((γ' 1 1 : ℤ) : ZMod N)) = (u : ZMod N) * (γ 1 1 : ℤ) := by
    rw [hγ', hγ, congrFun r' 1, congrFun r 1]
  let g : SL(2, ℤ) := γ' * γ⁻¹
  have hg0 : g ∈ Gamma0 N := mul_inv_mem_Gamma0_gamma1 N _ _ u h0 h1
  have hgd : ((g 1 1 : ℤ) : ZMod N) = u :=
    mul_inv_bottom_right_gamma1 N _ _ u h0 h1
  have hinv : (⇑f.toCuspForm ∣[k] g) =
      χ (u : ZMod N) • (⇑f.toCuspForm : UpperHalfPlane → ℂ) := by
    have h := f.nebentypus g hg0
    rw [hgd] at h
    exact h
  have hdecomp : γ' = g * γ := by
    dsimp [g]
    group
  have hslash : (⇑f.toCuspForm ∣[k] γ') =
      χ (u : ZMod N) • (⇑f.toCuspForm ∣[k] γ) := by
    rw [hdecomp, SlashAction.slash_mul, hinv]
    simp
  funext z
  unfold famF₁
  split_ifs with hz
  · rw [← hγ', ← hγ, hslash]
    simp [Pi.smul_apply, smul_eq_mul, hz]
  · simp [Pi.smul_apply, smul_eq_mul, hz]

/-- For a cusp form `f` with nebentypus `χ`, a unit `u` and a primitive row `y`,
`eichFam₁ (u y) = χ(u) • eichFam₁ y`. -/
theorem eichFam₁_unit_smul {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    eichFam₁ N w f.toCuspForm (fun i => (u : ZMod N) * y i) =
      χ (u : ZMod N) • eichFam₁ N w f.toCuspForm y := by
  funext z
  unfold eichFam₁ eich
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hfun := congrFun (famF₁_unit_smul f u y hy) (z + Complex.I * t)
  simp only [Pi.smul_apply, smul_eq_mul] at hfun
  rw [hfun]
  ring

/-- For a prime `p ∤ N`, the only row `x` with `x · pI = y` is `p⁻¹ y`, and the scalar matrix `pI`
acts on the Eichler family by `p^w χ(p⁻¹)`, with the convention `f ∣ γ = χ(d) f`:
`actF N w (pScal p) (eichFam₁ N w f) y z = p^w χ(p⁻¹) eichFam₁ N w f y z` for a primitive row `y`
and `Im z > 0`. -/
theorem actF_pScal_eichFam₁ (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (y : PVec N) (hy : addOrderOf y = N) (z : ℂ) (hz : 0 < z.im) :
    let u : (ZMod N)ˣ := (ZMod.unitOfCoprime p
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN))⁻¹
    actF N w (pScal p) (eichFam₁ N w f.toCuspForm) y z =
      (p : ℂ) ^ w * χ (u : ZMod N) * eichFam₁ N w f.toCuspForm y z := by
  dsimp only
  have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN
  set u : (ZMod N)ˣ := (ZMod.unitOfCoprime p hcop)⁻¹ with hu
  have hup : (u : ZMod N) * p = 1 := by
    have h1 := (ZMod.unitOfCoprime p hcop).inv_mul
    simpa [hu, ZMod.coe_unitOfCoprime] using h1
  have hrow : ∀ x : PVec N,
      rowAct N x (pScal p) = y ↔ x = fun i => (u : ZMod N) * y i := by
    intro x
    have hx : rowAct N x (pScal p) = fun i => (p : ZMod N) * x i := by
      funext i
      fin_cases i <;>
        simp [rowAct, matN, pScal, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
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
    ext x
    simp [hrow]
  have hjj : jj (pScal p) z = p := by simp [jj, pScal]
  have hmob : mob (pScal p) z = z := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    unfold mob
    rw [hjj]
    simp [pScal]
    field_simp
  unfold actF
  rw [hfib, Finset.sum_singleton, hjj, hmob,
    congrFun (eichFam₁_unit_smul f u y hy) z]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- For a prime `p ∤ N`, `actF N w (pScal p) (Fm₁ f) = p^w χ(p⁻¹) Fm₁ f`. -/
theorem Fm₁_pScal {N : ℕ} [NeZero N] {w : ℕ} (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (y : PVec N) (z : ℂ) :
    let u : (ZMod N)ˣ := (ZMod.unitOfCoprime p
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN))⁻¹
    actF N w (pScal p) (Fm₁ f) y z =
      (p : ℂ) ^ w * χ (u : ZMod N) * Fm₁ f y z := by
  dsimp only
  have hg : GoodMat N (pScal p) := by
    refine ⟨?_, ?_⟩
    · rw [det_pScal]
      have := (Fact.out : p.Prime).pos
      positivity
    · rw [det_pScal]
      have hu := (unit_natCast_of_not_dvd N p hpN).pow 2
      simpa using hu
  unfold Fm₁
  rw [actF_msk N w _ hg]
  unfold msk
  split_ifs with h
  · rw [actF_pScal_eichFam₁ N w p hpN f y h.1 z h.2]
  · simp

end RamanujanPeterssonNebentypus
