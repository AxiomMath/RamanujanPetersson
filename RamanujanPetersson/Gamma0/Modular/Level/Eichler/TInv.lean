module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.LiftAn1

/-!
# `T`-invariance of the Eichler family

Let `f` be a cusp form of weight `w + 2` on `Γ₀(N)` and `F = eichFam N w f` its family of Eichler
integrals. Then `(F|T)(x) = F(x)` on the upper half plane for every primitive vector `x`.

## Main results

* `actF_T_eichFam`: the statement above.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm

private lemma rowAct_matT_an1 {N : ℕ} (y : PVec N) :
    rowAct N y matT = ![y 0, y 0 + y 1] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matT, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma fibre_matT_an1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matT = x) = {![x 0, x 1 - x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matT_an1]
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

private lemma addOrderOf_T_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    addOrderOf (![x 0, x 1 - x 0] : PVec N) = N := by
  let f : PVec N →+ PVec N := AddMonoidHom.mk' (fun y => ![y 0, y 1 - y 0]) (by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 : a 0 = b 0 := by simpa [f] using congrFun hab 0
    have h1 : a 1 - a 0 = b 1 - b 0 := by simpa [f] using congrFun hab 1
    ext i
    fin_cases i
    · exact h0
    · simp only [Fin.mk_one]; rw [h0] at h1; simpa using h1
  have := addOrderOf_injective f hf x
  rw [hx] at this
  exact this

private lemma slash_T_apply_an1 (h : UpperHalfPlane → ℂ) (k : ℤ) (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.T) τ = h ((1 : ℝ) +ᵥ τ) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) (τ : ℂ) = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [UpperHalfPlane.modular_T_smul, hd]
  simp

private lemma T_row_an1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.T) 1 0 : ℤ) = L 1 0 ∧ ((L * ModularGroup.T) 1 1 : ℤ) = L 1 0 + L 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]

/-- For a cusp form `f` of weight `w + 2` on `Γ₀(N)` and `x` of additive order `N`,
`(F|T)(x)(z) = F(x)(z)` for every `z` in the upper half plane, where `F = eichFam N w f` and
`F|T = actF N w matT F`. -/
theorem actF_T_eichFam (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) (hz : 0 < z.im) :
    actF N w matT (eichFam N w f) x z = eichFam N w f x z := by
  set x' : PVec N := ![x 0, x 1 - x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_T_an1 hx
  have hslash : ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.T) =
      ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_an1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := T_row_an1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.T) 1 0 : ℤ) : ZMod N) = (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.T) 1 1 : ℤ) : ZMod N) = (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h'', h2]
      simp [hx']
  have hfam : ∀ τ : ℂ, 0 < τ.im → famF N ((w : ℤ) + 2) f x' (τ + 1) = famF N ((w : ℤ) + 2) f x τ := by
    intro τ hτ
    have hτ1 : 0 < (τ + 1).im := by simpa using hτ
    simp only [famF, dite_eq_left hτ, dite_eq_left hτ1]
    have := congrFun hslash (UpperHalfPlane.mk τ hτ)
    rw [slash_T_apply_an1] at this
    have e : UpperHalfPlane.mk (τ + 1) hτ1 = (1 : ℝ) +ᵥ UpperHalfPlane.mk τ hτ := by
      ext
      simp [UpperHalfPlane.coe_vadd, add_comm]
    rw [e]
    exact this
  unfold actF
  rw [fibre_matT_an1, Finset.sum_singleton]
  have hj : jj matT z = 1 := by simp [jj, matT]
  have hm : mob matT z = z + 1 := by simp only [mob, hj, div_one]; simp [matT]
  rw [hj, hm, one_pow, one_mul]
  unfold eichFam eich
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hpos : 0 < (z + Complex.I * t).im := by
    have : (0 : ℝ) < t := ht
    simpa using add_pos_of_pos_of_nonneg hz (by simpa using this.le)
  have := hfam _ hpos
  rw [show z + 1 + Complex.I * t = z + Complex.I * t + 1 by ring, this]

end RamanujanPeterssonGeneral
