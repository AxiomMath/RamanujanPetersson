module

public import RamanujanPetersson.Nebentypus.EichlerGamma1
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.SPoly
public import RamanujanPetersson.Gamma0.Modular.Level.EigenPoly

/-!
# The `S`-period polynomial of a cusp form with nebentypus

For a cusp form `f` of weight `w + 2` for `Γ₁(N)` and a primitive row `x`, the period function
`F x - F|S x` of the Eichler family `F = eichFam₁ N w f` is a polynomial of degree `≤ w`. These
polynomials form the family `Pfam₁ w f`; when `f` has nebentypus `χ` with `χ(-1) = (-1)^w`, the
family has central parity `(-1)^w` and satisfies the Manin relations, so it lies in `WNParity N w`.

## Main definitions

* `Pfam₁`: the period-polynomial family of a cusp form with nebentypus.

## Main results

* `slash_cuspForm_gamma1`: a slash translate of a cusp form for `Γ₁(N)` decays exponentially and is
  holomorphic.
* `exists_poly_eichFam₁_S`: `F x - F|S x` is a polynomial of degree `≤ w` on `ℍ`.
* `Pfam₁_mem_WNParity`: `Pfam₁ w f ∈ WNParity N w`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory Set
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4
open Filter Topology UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

/-- A cusp form on `Γ₁(N)` of weight `k` slashed by `γ` is `O(exp(-c Im))`, uniformly on `Im ≥ ε`,
and holomorphic. -/
theorem slash_cuspForm_gamma1 (N : ℕ) [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 N) k) (γ : SL(2, ℤ)) :
    ExpDecayAn3 (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0) ∧
    DifferentiableOn ℂ (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0)
      UHPAn3 := by
  set σ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hσ
  let f' := CuspForm.translate f σ
  have hf' : ⇑f' = ⇑f ∣[k] γ := CuspForm.coe_translate f γ
  haveI hΓ' : (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma1 N))).IsArithmetic := by
    have e : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ))
        (Matrix.SpecialLinearGroup.mapGL ℚ γ) = σ := by
      ext i j
      simp [hσ, Matrix.SpecialLinearGroup.mapGL]
    have := Subgroup.IsArithmetic.conj (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
        (Gamma1 N)) (Matrix.SpecialLinearGroup.mapGL ℚ γ)⁻¹
    rw [map_inv, e] at this
    exact this
  have hh : 0 < (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma1 N))).strictWidthInfty := Subgroup.strictWidthInfty_pos _
  have hmem := Subgroup.strictWidthInfty_mem_strictPeriods
    (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma1 N)))
  set h := (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma1 N))).strictWidthInfty with hhdef
  have hbig := CuspFormClass.exp_decay_atImInfty f' hh hmem
  obtain ⟨C1, hC1pos, hC1⟩ := hbig.exists_pos
  have hC1' := hC1.bound
  rw [UpperHalfPlane.atImInfty, eventually_comap, eventually_atTop] at hC1'
  obtain ⟨Y, hY⟩ := hC1'
  obtain ⟨C0, hC0⟩ := CuspFormClass.exists_bound f'
  have hk2 : (0:ℝ) ≤ (k:ℝ) / 2 := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    linarith
  have hhol : DifferentiableOn ℂ (f' ∘ UpperHalfPlane.ofComplex) UHPAn3 :=
    UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f')
  have hgeq : ∀ z : ℂ, (hz : 0 < z.im) →
      (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0) z =
        f' (UpperHalfPlane.mk z hz) := fun z hz => by
    simp only [hz, dite_eq_left, hf']
  refine ⟨?_, ?_⟩
  · intro ε hε
    set c : ℝ := 2 * Real.pi / h with hc
    have hcpos : 0 < c := by positivity
    refine ⟨max C1 (|C0| / ε ^ ((k:ℝ) / 2) * Real.exp (c * Y)), c, hcpos, fun τ hτ => ?_⟩
    have hτ0 : 0 < τ.im := lt_of_lt_of_le hε hτ
    rw [hgeq τ hτ0]
    by_cases hYτ : Y ≤ τ.im
    · have := hY τ.im hYτ (UpperHalfPlane.mk τ hτ0) rfl
      simp only [UpperHalfPlane.mk_im] at this
      refine this.trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have e : -2 * Real.pi * τ.im / h = -c * τ.im := by rw [hc]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push Not at hYτ
      have h1 := hC0 (UpperHalfPlane.mk τ hτ0)
      simp only [UpperHalfPlane.mk_im] at h1
      have hp : ε ^ ((k:ℝ) / 2) ≤ τ.im ^ ((k:ℝ) / 2) := Real.rpow_le_rpow hε.le hτ hk2
      have hεp : 0 < ε ^ ((k:ℝ) / 2) := Real.rpow_pos_of_pos hε _
      have h2 : ‖f' (UpperHalfPlane.mk τ hτ0)‖ ≤ |C0| / ε ^ ((k:ℝ) / 2) := by
        refine h1.trans ?_
        calc C0 / τ.im ^ ((k:ℝ) / 2) ≤ |C0| / τ.im ^ ((k:ℝ) / 2) :=
              div_le_div_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hτ0.le _)
          _ ≤ |C0| / ε ^ ((k:ℝ) / 2) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hεp hp
      refine h2.trans ?_
      have h3 : 1 ≤ Real.exp (c * (Y - τ.im)) := Real.one_le_exp (by nlinarith)
      have h4 : Real.exp (c * Y) * Real.exp (-c * τ.im) = Real.exp (c * (Y - τ.im)) *
          1 := by rw [← Real.exp_add]; ring_nf
      calc |C0| / ε ^ ((k:ℝ) / 2) ≤ |C0| / ε ^ ((k:ℝ) / 2) * (Real.exp (c * Y) *
            Real.exp (-c * τ.im)) := by
            rw [h4, mul_one]
            exact le_mul_of_one_le_right (by positivity) h3
        _ = |C0| / ε ^ ((k:ℝ) / 2) * Real.exp (c * Y) * Real.exp (-c * τ.im) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · refine (hhol.congr fun z hz => ?_)
    have hz' : 0 < z.im := hz
    exact (hgeq z hz').trans (by rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz'])


private lemma rowAct_matS_gamma1 {N : ℕ} (y : PVec N) :
    rowAct N y matS = ![y 1, -y 0] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matS, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma fibre_matS_gamma1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matS = x) = {![-x 1, x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matS_gamma1]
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

private lemma addOrderOf_S_gamma1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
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

private lemma S_row_gamma1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.S) 1 0 : ℤ) = L 1 1 ∧ ((L * ModularGroup.S) 1 1 : ℤ) = - L 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]

private lemma slash_S_apply_gamma1 (h : UpperHalfPlane → ℂ) (k : ℤ) (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.S) τ = h (ModularGroup.S • τ) * (τ : ℂ) ^ (-k) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) (τ : ℂ) = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [hd]

/-- For a cusp form `f` of weight `w + 2` for `Γ₁(N)` and a primitive row `x`, there is a
polynomial `P` of degree `≤ w` with `eichFam₁ N w f x z - actF N w S (eichFam₁ N w f) x z = P(z)`
for every `z` with `Im z > 0`. -/
theorem exists_poly_eichFam₁_S (N : ℕ) [NeZero N] (w : ℕ)
    (f : CuspForm (Gamma1 N) ((w : ℤ) + 2)) (x : PVec N) (hx : addOrderOf x = N) :
    ∃ P ∈ degreeLT ℂ (w + 1), ∀ z : ℂ, 0 < z.im →
      eichFam₁ N w f x z - actF N w matS (eichFam₁ N w f) x z = P.eval z := by
  set x' : PVec N := ![-x 1, x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_S_gamma1 hx
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by omega
  have hslash : ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.S) =
      ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_gamma1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := S_row_gamma1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.S) 1 0 : ℤ) : ZMod N) = (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h'', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.S) 1 1 : ℤ) : ZMod N) = (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h2]
      simp [hx']
  set g := famF₁ N ((w : ℤ) + 2) f x with hgdef
  set g' := famF₁ N ((w : ℤ) + 2) f x' with hg'def
  have hrel : ∀ z ∈ UHP_an1, g z = (z ^ (w + 2))⁻¹ * g' (-z⁻¹) := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hz2 : 0 < (-z⁻¹).im := neg_inv_mem_UHP_an1 hz
    have := congrFun hslash (UpperHalfPlane.mk z hz')
    rw [slash_S_apply_gamma1] at this
    have hS : ModularGroup.S • UpperHalfPlane.mk z hz' = UpperHalfPlane.mk (-z⁻¹) hz2 := by
      rw [UpperHalfPlane.modular_S_smul]
      ext
      simp only [UpperHalfPlane.mk_coe]
      exact inv_neg
    rw [hS] at this
    simp only [hgdef, hg'def, famF₁, dite_eq_left hz', dite_eq_left hz2]
    rw [← this]
    have e : (z : ℂ) ^ (-((w : ℤ) + 2)) = (z ^ (w + 2))⁻¹ := by
      rw [zpow_neg]
      congr 1
    simp only [UpperHalfPlane.mk_coe, e]
    ring
  obtain ⟨hdec, hd⟩ := slash_cuspForm_gamma1 N hk f (liftSL N x)
  obtain ⟨hdec', hd'⟩ := slash_cuspForm_gamma1 N hk f (liftSL N x')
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
  rw [fibre_matS_gamma1, Finset.sum_singleton, hj, hm]
  simp only [Pi.add_apply, Pi.mul_apply, Phi_an1, zpow_natCast] at this
  unfold eichFam₁
  linear_combination this



/-- The period-polynomial family of a cusp form `f` with nebentypus: at a primitive row `x`, a
polynomial of degree `≤ w` equal to `eichFam₁ x - (actF S eichFam₁) x` on `ℍ`, chosen by
`exists_poly_eichFam₁_S`; `0` at the other rows. -/
def Pfam₁ {N : ℕ} [NeZero N] (w : ℕ) {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) : FunN N := fun x =>
  if h : addOrderOf x = N then
    Classical.choose (exists_poly_eichFam₁_S N w f.toCuspForm x h)
  else 0

/-- `Pfam₁ w f x` has degree at most `w`. -/
theorem Pfam₁_mem_degree {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) (x : PVec N) :
    Pfam₁ w f x ∈ degreeLT ℂ (w + 1) := by
  unfold Pfam₁
  split_ifs with h
  · exact (Classical.choose_spec
      (exists_poly_eichFam₁_S N w f.toCuspForm x h)).1
  · exact zero_mem _

/-- For a primitive row `x` and `Im z > 0`,
`eichFam₁ N w f x z - actF N w S (eichFam₁ N w f) x z = (Pfam₁ w f x)(z)`. -/
theorem Pfam₁_spec {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) (hz : 0 < z.im) :
    eichFam₁ N w f.toCuspForm x z -
        actF N w matS (eichFam₁ N w f.toCuspForm) x z =
      (Pfam₁ w f x).eval z := by
  unfold Pfam₁
  rw [dite_eq_left hx]
  exact (Classical.choose_spec
    (exists_poly_eichFam₁_S N w f.toCuspForm x hx)).2 z hz

private theorem goodMat_S_gamma1 (N : ℕ) : GoodMat N matS :=
  ⟨by simp [matS, Matrix.det_fin_two], by simp [matS, Matrix.det_fin_two]⟩

/-- For `Im z > 0`, `(Pfam₁ w f x)(z) = algActF N w (1 - S) (Fm₁ f) x z`. -/
theorem Pfam₁_eq_alg {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (x : PVec N) (z : ℂ) (hz : 0 < z.im) :
    (Pfam₁ w f x).eval z = algActF N w (1 - hk matS) (Fm₁ f) x z := by
  rw [algActF_sub, algActF_one, algActF_hk]
  unfold Fm₁
  rw [actF_msk N w matS (goodMat_S_gamma1 N)]
  unfold msk
  by_cases h : addOrderOf x = N
  · rw [ite_eq_left ⟨h, hz⟩, ite_eq_left ⟨h, hz⟩,
      Pfam₁_spec w f x h z hz]
  · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
    unfold Pfam₁
    rw [dite_eq_right h]
    simp

private theorem posDet_oneSubS_gamma1 : PosDet (1 - hk matS) :=
  PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))

/-- For `ξ` supported on matrices of positive determinant and `Im z > 0`,
`(algActN N w ξ (Pfam₁ w f) y)(z) = algActF N w ((1 - S) ξ) (Fm₁ f) y z`. -/
theorem Pfam₁_algActN {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (ξ : HeckeAlg) (hξ : PosDet ξ) (y : PVec N) (z : ℂ)
    (hz : 0 < z.im) :
    (algActN N w ξ (Pfam₁ w f) y).eval z =
      algActF N w ((1 - hk matS) * ξ) (Fm₁ f) y z := by
  rw [algActN_eval N w ξ _ (Pfam₁_mem_degree w f) y z (hξ.jj hz),
    algActF_mul N w _ ξ _ y z (hξ.jj hz)]
  exact algActF_congr N w ξ _ _ y z
    (fun M hM x => Pfam₁_eq_alg w f x _ (hξ.mob hz M hM))

/-- If `χ(-1) = centralScalar w`, then `Pfam₁ w f (-v) = centralScalar w • Pfam₁ w f v`. -/
theorem Pfam₁_centralParity {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w) (v : PVec N) :
    Pfam₁ w f (-v) = centralScalar w • Pfam₁ w f v := by
  refine funN_ext_upper (L := N)
    (Φ := fun _ => Pfam₁ w f (-v))
    (Φ' := fun _ => centralScalar w • Pfam₁ w f v)
    (fun y z hz => ?_) |> fun h => congrFun h v
  rw [eval_smul, smul_eq_mul,
    Pfam₁_eq_alg w f (-v) z hz, Pfam₁_eq_alg w f v z hz,
    algActF_centralParity N w _ (Fm₁ f) (Fm₁_centralParity f hχ) v z]

/-- If `χ(-1) = centralScalar w`, then `Pfam₁ w f ∈ VNParity N w`. -/
theorem Pfam₁_mem_VNParity {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w) :
    Pfam₁ w f ∈ VNParity N w := by
  intro v
  refine ⟨Pfam₁_mem_degree w f v, ?_, Pfam₁_centralParity w f hχ v⟩
  intro hv
  unfold Pfam₁
  rw [dite_eq_right hv]

private theorem algActF_zero_alg_gamma1 {N : ℕ} [NeZero N] (w : ℕ)
    (ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w 0 ψ y z = 0 := by
  rw [algActF_def, linA_zero]

/-- Let `χ(-1) = centralScalar w` and let `ξ` be supported on matrices of positive determinant. If
`(1 - S) ξ` is `0`, or `(1 - T) ξ'` for some `ξ'`, modulo `±1`, then
`algActN N w ξ (Pfam₁ w f) = 0`. -/
theorem Pfam₁_kill {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w)
    (ξ : HeckeAlg) (hξ : PosDet ξ)
    (hp : PMEq ((1 - hk matS) * ξ) 0 ∨
      ∃ ξ', PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * ξ')) :
    algActN N w ξ (Pfam₁ w f) = 0 := by
  have hzero : algActN N w ξ (Pfam₁ w f) = (0 : FunN N) :=
    funN_ext_upper (fun y z hz => by
      rw [Pfam₁_algActN w f ξ hξ y z hz]
      show _ = (0 : ℂ[X]).eval z
      rw [eval_zero]
      rcases hp with hp | ⟨ξ', hξ'⟩
      · rw [algActF_pmEq_of_centralParity N w hp _
          (Fm₁_centralParity f hχ), algActF_zero_alg_gamma1]
      · rw [algActF_pmEq_of_centralParity N w hξ' _
          (Fm₁_centralParity f hχ),
          algActF_one_sub_T_mul N w ξ' _ (Fm₁_T f) (Fm₁_zero f)])
  exact hzero

/-- If `χ(-1) = centralScalar w`, then `Pfam₁ w f ∈ WNParity N w`: the family satisfies both Manin
relations. -/
theorem Pfam₁_mem_WNParity {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w) :
    Pfam₁ w f ∈ WNParity N w := by
  rw [mem_WNParity_iff]
  refine ⟨Pfam₁_mem_VNParity w f hχ, ?_, ?_⟩
  · exact Pfam₁_kill w f hχ _
      (PosDet.one.add (PosDet.hk (by rw [det_matS]; norm_num)))
      (Or.inl pmEq_S)
  · exact Pfam₁_kill w f hχ _
      ((PosDet.one.add (PosDet.hk (by rw [det_matU]; norm_num))).add
        (PosDet.hk (by rw [det_matUU]; norm_num)))
      (Or.inr ⟨_, pmEq_U⟩)

end RamanujanPeterssonNebentypus
