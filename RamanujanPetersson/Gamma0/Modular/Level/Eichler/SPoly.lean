module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.LiftAn1
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Decay
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.EichIterAn1

/-!
# `F - F|S` is a polynomial family

Let `f` be a cusp form of weight `w + 2` on `Γ₀(N)` and `F = eichFam N w f` its family of Eichler
integrals. For every primitive vector `x`, the difference `F(x) - (F|S)(x)` agrees on the upper
half plane with a polynomial of degree `≤ w`.

## Main results

* `exists_poly_eichFam_S`: the statement above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory Set
open scoped MatrixGroups ModularForm

private lemma rowAct_matS_an1 {N : ℕ} (y : PVec N) :
    rowAct N y matS = ![y 1, -y 0] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matS, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma fibre_matS_an1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matS = x) = {![-x 1, x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matS_an1]
  constructor
  · intro h
    have h0 : y 1 = x 0 := by simpa using congrFun h 0
    have h1 : -y 0 = x 1 := by simpa using congrFun h 1
    ext i
    fin_cases i
    · simp [← h1]
    · simpa using h0
  · intro h
    subst h
    ext i
    fin_cases i <;> simp

private lemma addOrderOf_S_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    addOrderOf (![-x 1, x 0] : PVec N) = N := by
  let f : PVec N →+ PVec N := AddMonoidHom.mk' (fun y => ![-y 1, y 0]) (by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 : -a 1 = -b 1 := by simpa [f] using congrFun hab 0
    have h1 : a 0 = b 0 := by simpa [f] using congrFun hab 1
    ext i
    fin_cases i
    · exact h1
    · simpa using h0
  have := addOrderOf_injective f hf x
  rw [hx] at this
  exact this

private lemma S_row_an1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.S) 1 0 : ℤ) = L 1 1 ∧ ((L * ModularGroup.S) 1 1 : ℤ) = - L 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]

private lemma slash_S_apply_an1 (h : UpperHalfPlane → ℂ) (k : ℤ) (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.S) τ = h (ModularGroup.S • τ) * (τ : ℂ) ^ (-k) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) (τ : ℂ) = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [hd]

/-- For even `w`, a cusp form `f` of weight `w + 2` on `Γ₀(N)` and `x` of additive order `N`, there
is a polynomial `P` of degree `≤ w` with `F(x)(z) - (F|S)(x)(z) = P(z)` for every `z` in the upper
half plane, where `F = eichFam N w f` and `F|S = actF N w matS F`. -/
theorem exists_poly_eichFam_S (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (x : PVec N) (hx : addOrderOf x = N) :
    ∃ P ∈ degreeLT ℂ (w + 1), ∀ z : ℂ, 0 < z.im →
      eichFam N w f x z - actF N w matS (eichFam N w f) x z = P.eval z := by
  set x' : PVec N := ![-x 1, x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_S_an1 hx
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by omega
  have hslash : ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.S) =
      ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_an1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := S_row_an1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.S) 1 0 : ℤ) : ZMod N) = (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h'', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.S) 1 1 : ℤ) : ZMod N) = (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h2]
      simp [hx']
  set g := famF N ((w : ℤ) + 2) f x with hgdef
  set g' := famF N ((w : ℤ) + 2) f x' with hg'def
  have hrel : ∀ z ∈ UHP_an1, g z = (z ^ (w + 2))⁻¹ * g' (-z⁻¹) := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hz2 : 0 < (-z⁻¹).im := neg_inv_mem_UHP_an1 hz
    have := congrFun hslash (UpperHalfPlane.mk z hz')
    rw [slash_S_apply_an1] at this
    have hS : ModularGroup.S • UpperHalfPlane.mk z hz' = UpperHalfPlane.mk (-z⁻¹) hz2 := by
      rw [UpperHalfPlane.modular_S_smul]
      ext
      simp only [UpperHalfPlane.mk_coe]
      exact inv_neg
    rw [hS] at this
    simp only [hgdef, hg'def, famF, dite_eq_left hz', dite_eq_left hz2]
    rw [← this]
    have e : (z : ℂ) ^ (-((w : ℤ) + 2)) = (z ^ (w + 2))⁻¹ := by
      rw [zpow_neg]
      congr 1
    simp only [UpperHalfPlane.mk_coe, e]
    ring
  obtain ⟨hdec, hd⟩ := slash_cuspForm_an3 N hk f (liftSL N x)
  obtain ⟨hdec', hd'⟩ := slash_cuspForm_an3 N hk f (liftSL N x')
  have hd1 : DifferentiableOn ℂ g UHPAn3 := hd
  have hdec1 : ExpDecayAn3 g := hdec
  have hd2 : DifferentiableOn ℂ g' UHPAn3 := hd'
  have hdec2 : ExpDecayAn3 g' := hdec'
  set c : ℂ := (-1) ^ (w + 1) * (w.factorial : ℂ) with hc
  have hE := iterate_deriv_eich_an1 w hd1 hdec1
  have hE' := iterate_deriv_eich_an1 w hd2 hdec2
  have hE'an := analyticOnNhd_eich_an1 hd2 hdec2 w
  have hEan := analyticOnNhd_eich_an1 hd1 hdec1 w
  have hKan := analyticOnNhd_Phi_an1 (w : ℤ) hE'an
  have hK : EqOn (deriv^[w + 1] (Phi_an1 (w : ℤ) (eich w g'))) (fun z => c * g z) UHP_an1 := by
    have hb := bol_an1 (w + 1) (a := (w : ℤ)) (H := eich w g') (by push_cast; ring) hE'an
    intro z hz
    rw [hb hz]
    simp only [Phi_an1]
    rw [hE' (neg_inv_mem_UHP_an1 hz), hrel z hz]
    have e : z ^ (-(w : ℤ) - 2) = (z ^ (w + 2))⁻¹ := by
      rw [show -(w : ℤ) - 2 = -((w + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [e]
    ring
  have hKc : AnalyticOnNhd ℂ (fun z => (-1 : ℂ) * Phi_an1 (w : ℤ) (eich w g') z) UHP_an1 :=
    fun y hy => analyticAt_const.mul (hKan y hy)
  have hP : EqOn (deriv^[w + 1] (fun z => eich w g z + (-1) * Phi_an1 (w : ℤ) (eich w g') z)) 0
      UHP_an1 := by
    intro z hz
    have := iterate_deriv_add_an1 hEan hKc (w + 1) hz
    rw [this]
    beta_reduce
    rw [iterate_deriv_const_mul_an1 hKan (-1) (w + 1) hz, hE hz]
    beta_reduce
    rw [hK hz, hc]
    simp only [Pi.zero_apply]
    ring
  obtain ⟨p, hp, hpe⟩ := exists_poly_of_iterate_deriv_eq_zero_an1 w
    (fun y hy => (hEan y hy).add (hKc y hy)) hP
  refine ⟨p, hp, fun z hz => ?_⟩
  have hzU : z ∈ UHP_an1 := hz
  have := hpe hzU
  have hj : jj matS z = z := by simp [jj, matS]
  have hm : mob matS z = -z⁻¹ := by
    simp only [mob, hj]
    simp [matS]
    field_simp
  unfold actF
  rw [fibre_matS_an1, Finset.sum_singleton, hj, hm]
  simp only [Pi.add_apply, Pi.mul_apply, Phi_an1, zpow_natCast] at this
  unfold eichFam
  linear_combination this

end RamanujanPeterssonGeneral
