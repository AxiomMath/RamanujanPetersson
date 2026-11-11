module

public import RamanujanPetersson.Gamma0.Modular.Level.EigenPoly
public import RamanujanPetersson.Gamma0.Modular.Level.EigenLift
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.TInv
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.SPoly
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Hecke
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Diamond

/-!
# The period-polynomial family of a cusp form on `Γ₀(N)`

Let `f` be a cusp form of weight `w + 2` on `Γ₀(N)` with `w` even. Write `Ψ|ξ` for
`algActF N w ξ Ψ` on function families and `Φ|ξ` for `algActN N w ξ Φ` on polynomial families. Let
`F = eichFam N w f` be the family of Eichler integrals of the cusp forms `f ∣[w + 2] liftSL N x`.
For primitive `x`, `F(x) - (F|S)(x)` agrees on the upper half-plane with a polynomial of degree
`≤ w`; `Pfam N w f hw` is the family `Φ_f` of these polynomials (`Φ_f(x) = 0` for the other `x`).
With `Fm N w f`, the family `F` masked to primitive vectors and the upper half-plane,
`Φ_f = Fm|(1 - S)` on the upper half-plane, and `Fm` is `T`-invariant.

## Main definitions

* `Fm N w f`: the family `eichFam N w f` masked to primitive vectors and the upper half-plane.
* `Pfam N w f hw`: the family `Φ_f`.

## Main results

* `Pfam_eq_alg`: `Φ_f = Fm|(1 - S)` on the upper half-plane.
* `Pfam_algActN`: `Φ_f|ξ = Fm|((1 - S) ξ)` on the upper half-plane, for `ξ` supported on matrices
  of positive determinant.
* `Pfam_kill`: `Φ_f|ξ = 0` if `ξ` is supported on matrices of positive determinant and
  `(1 - S) ξ ≡ 0` or `(1 - S) ξ ≡ (1 - T) η` modulo `±1`.
* `Pfam_mem_WN`: `Φ_f ∈ WN N w`.
* `Pfam_eigen`: if `N ≥ 5`, `p ∤ N` is prime and `f` is an eigenform of `T_p` with eigenvalue `c`,
  then `Φ_f|ξ = c • Φ_f` for every `ξ` supported on matrices of determinant `p` with property (A).
* `Pfam_diamond`: `Φ_f|[pI] = p^w • Φ_f` for primes `p ∤ N`, where `[pI] = hk (pScal p)`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral.An4

open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset CongruenceSubgroup

variable (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))

/-- The family `eichFam N w f` masked to primitive vectors and the upper half-plane:
`Fm N w f x z = eichFam N w f x z` if `addOrderOf x = N` and `0 < z.im`, and `0` otherwise. -/
def Fm : PVec N → ℂ → ℂ := msk N (eichFam N w f)

/-- `Fm N w f` is even: `Fm N w f (-x) z = Fm N w f x z`. -/
theorem Fm_even (x : PVec N) (z : ℂ) : Fm N w f (-x) z = Fm N w f x z := by
  unfold Fm msk
  by_cases hx : addOrderOf x = N
  · have hx' : addOrderOf (-x) = N := by rw [addOrderOf_neg]; exact hx
    simp [hx, hx', eichFam_neg N w f x hx]
  · have hx' : ¬ addOrderOf (-x) = N := by rw [addOrderOf_neg]; exact hx
    simp [hx, hx']

/-- `Fm N w f x 0 = 0`. -/
theorem Fm_zero (x : PVec N) : Fm N w f x 0 = 0 := by simp [Fm, msk]

/-- `T` has positive determinant, a unit mod `N`: `GoodMat N matT`. -/
theorem goodMat_T : GoodMat N matT := ⟨by simp [matT, Matrix.det_fin_two], by simp [matT, Matrix.det_fin_two]⟩

/-- `S` has positive determinant, a unit mod `N`: `GoodMat N matS`. -/
theorem goodMat_S : GoodMat N matS := ⟨by simp [matS, Matrix.det_fin_two], by simp [matS, Matrix.det_fin_two]⟩

/-- `Fm N w f` is `T`-invariant: `actF N w matT (Fm N w f) y z = Fm N w f y z`. -/
theorem Fm_T (y : PVec N) (z : ℂ) : actF N w matT (Fm N w f) y z = Fm N w f y z := by
  unfold Fm
  rw [actF_msk N w matT (goodMat_T N) _ y z]
  unfold msk
  split_ifs with h
  · exact actF_T_eichFam N w f y h.1 z h.2
  · rfl

/-- For `N ≥ 5`, even `w`, a prime `p ∤ N` and `IsHeckeEigenformAt f p c`:
`algActF N w (heckeInfty p) (Fm N w f) y z = c * Fm N w f y z`. -/
theorem Fm_hecke (hN : 5 ≤ N) (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ)
    (he : IsHeckeEigenformAt f p c) (y : PVec N) (z : ℂ) :
    algActF N w (heckeInfty p) (Fm N w f) y z = c * Fm N w f y z := by
  have hg : GoodAlg N (heckeInfty p) :=
    GoodAlg.of_supportedDet (Fact.out : p.Prime).one_lt.le (unit_natCast_of_not_dvd N p hpN)
      (SupportedDet_heckeInfty p)
  unfold Fm
  rw [algActF_msk N w _ hg]
  unfold msk
  split_ifs with h
  · exact algActF_heckeInfty_eichFam N hN w hw p hpN f c he y h.1 z h.2
  · simp

/-- For a prime `p ∤ N`, `algActF N w (hk (pScal p)) (Fm N w f) y z = p ^ w * Fm N w f y z`. -/
theorem Fm_diamond (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (y : PVec N) (z : ℂ) :
    algActF N w (hk (pScal p)) (Fm N w f) y z = (p : ℂ) ^ w * Fm N w f y z := by
  have hg : GoodMat N (pScal p) := by
    refine ⟨?_, ?_⟩
    · rw [det_pScal]; have := (Fact.out : p.Prime).pos; positivity
    · rw [det_pScal]
      have := (unit_natCast_of_not_dvd N p hpN).pow 2
      simpa using this
  unfold Fm
  rw [algActF_hk, actF_msk N w _ hg]
  unfold msk
  split_ifs with h
  · exact actF_pScal_eichFam N w p hpN f y h.1 z h.2
  · simp

/-- The family `Φ_f`: for `x` of additive order `N`, `Φ_f(x)` is the polynomial `P` of degree `≤ w`
with `eichFam N w f x z - actF N w matS (eichFam N w f) x z = P.eval z` for `0 < z.im`, chosen by
`exists_poly_eichFam_S`; `Φ_f(x) = 0` for the other `x`. -/
def Pfam (hw : Even w) : FunN N := fun x =>
  if h : addOrderOf x = N then Classical.choose (exists_poly_eichFam_S N w hw f x h) else 0

/-- Every value `Pfam N w f hw x` has degree `≤ w`. -/
theorem Pfam_mem (hw : Even w) (x : PVec N) : Pfam N w f hw x ∈ degreeLT ℂ (w + 1) := by
  unfold Pfam
  split_ifs with h
  · exact (Classical.choose_spec (exists_poly_eichFam_S N w hw f x h)).1
  · exact zero_mem _

/-- For `x` of additive order `N` and `0 < z.im`:
`eichFam N w f x z - actF N w matS (eichFam N w f) x z = (Pfam N w f hw x).eval z`. -/
theorem Pfam_spec (hw : Even w) (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) (hz : 0 < z.im) :
    eichFam N w f x z - actF N w matS (eichFam N w f) x z = (Pfam N w f hw x).eval z := by
  unfold Pfam
  rw [dite_eq_left hx]
  exact (Classical.choose_spec (exists_poly_eichFam_S N w hw f x hx)).2 z hz

/-- On the upper half-plane `Φ_f = Fm|(1 - S)`:
`(Pfam N w f hw x).eval z = algActF N w (1 - hk matS) (Fm N w f) x z` for `0 < z.im`. -/
theorem Pfam_eq_alg (hw : Even w) (x : PVec N) (z : ℂ) (hz : 0 < z.im) :
    (Pfam N w f hw x).eval z = algActF N w (1 - hk matS) (Fm N w f) x z := by
  rw [algActF_sub, algActF_one, algActF_hk]
  unfold Fm
  rw [actF_msk N w matS (goodMat_S N)]
  unfold msk
  by_cases h : addOrderOf x = N
  · rw [ite_eq_left ⟨h, hz⟩, ite_eq_left ⟨h, hz⟩, Pfam_spec N w f hw x h z hz]
  · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
    unfold Pfam
    rw [dite_eq_right h]; simp

/-- `1 - hk matS` is supported on matrices of positive determinant. -/
theorem posDet_oneSubS : PosDet (1 - hk matS) :=
  PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))

/-- For `ξ` supported on matrices of positive determinant and `0 < z.im`:
`(algActN N w ξ (Pfam N w f hw) y).eval z = algActF N w ((1 - hk matS) * ξ) (Fm N w f) y z`. -/
theorem Pfam_algActN (hw : Even w) (ξ : HeckeAlg) (hξ : PosDet ξ) (y : PVec N) (z : ℂ)
    (hz : 0 < z.im) :
    (algActN N w ξ (Pfam N w f hw) y).eval z =
      algActF N w ((1 - hk matS) * ξ) (Fm N w f) y z := by
  rw [algActN_eval N w ξ _ (Pfam_mem N w f hw) y z (hξ.jj hz),
    algActF_mul N w _ ξ _ y z (hξ.jj hz)]
  exact algActF_congr N w ξ _ _ y z (fun M hM x => Pfam_eq_alg N w f hw x _ (hξ.mob hz M hM))

/-- `Pfam N w f hw ∈ VN N w`. -/
theorem Pfam_mem_VN (hw : Even w) : Pfam N w f hw ∈ VN N w := by
  intro v
  refine ⟨Pfam_mem N w f hw v, fun h => ?_, ?_⟩
  · unfold Pfam; rw [dite_eq_right h]
  · have : Pfam N w f hw (-v) = Pfam N w f hw v := by
      refine funN_ext_upper (L := N) (Φ := fun _ => Pfam N w f hw (-v)) (Φ' := fun _ => Pfam N w f hw v)
        (fun y z hz => ?_) |> fun h => congrFun h v
      rw [Pfam_eq_alg N w f hw _ z hz, Pfam_eq_alg N w f hw _ z hz,
        algActF_even N w _ _ (Fm_even N w f)]
    exact this

/-- The zero element of `HeckeAlg` acts as `0`: `algActF N w 0 ψ y z = 0`. -/
theorem algActF_zero_alg (ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w 0 ψ y z = 0 := by
  rw [algActF_def, linA_zero]

/-- For `ξ` supported on matrices of positive determinant, `algActN N w ξ (Pfam N w f hw) = 0` if
`(1 - S) ξ ≡ 0` or `(1 - S) ξ ≡ (1 - T) η` modulo `±1` for some `η`. -/
theorem Pfam_kill (hw : Even w) (ξ : HeckeAlg) (hξ : PosDet ξ)
    (hp : PMEq ((1 - hk matS) * ξ) 0 ∨ ∃ η, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * η)) :
    algActN N w ξ (Pfam N w f hw) = 0 := by
  have : algActN N w ξ (Pfam N w f hw) = (0 : FunN N) :=
    funN_ext_upper (fun y z hz => by
      rw [Pfam_algActN N w f hw ξ hξ y z hz]
      show _ = (0 : ℂ[X]).eval z
      rw [eval_zero]
      rcases hp with hp | ⟨η, hη⟩
      · rw [algActF_pmEq N w hw hp _ (Fm_even N w f), algActF_zero_alg]
      · rw [algActF_pmEq N w hw hη _ (Fm_even N w f),
          algActF_one_sub_T_mul N w η _ (Fm_T N w f) (Fm_zero N w f)])
  exact this

/-- `Pfam N w f hw ∈ WN N w`. -/
theorem Pfam_mem_WN (hw : Even w) : Pfam N w f hw ∈ WN N w := by
  refine ⟨⟨Pfam_mem_VN N w f hw, ?_⟩, ?_⟩
  · show algActN N w _ (Pfam N w f hw) = 0
    exact Pfam_kill N w f hw _
      (PosDet.one.add (PosDet.hk (by rw [det_matS]; norm_num))) (Or.inl pmEq_S)
  · show algActN N w _ (Pfam N w f hw) = 0
    exact Pfam_kill N w f hw _
      ((PosDet.one.add (PosDet.hk (by rw [det_matU]; norm_num))).add
        (PosDet.hk (by rw [det_matUU]; norm_num))) (Or.inr ⟨_, pmEq_U⟩)

/-- For `N ≥ 5`, a prime `p ∤ N` and `IsHeckeEigenformAt f p c`:
`algActN N w ξ (Pfam N w f hw) = c • Pfam N w f hw` for every `ξ` supported on matrices of
determinant `p` with property (A) (`PropA p ξ`). -/
theorem Pfam_eigen (hN : 5 ≤ N) (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ)
    (he : IsHeckeEigenformAt f p c) (ξ : HeckeAlg) (hS : SupportedDet p ξ) (hA : PropA p ξ) :
    algActN N w ξ (Pfam N w f hw) = c • Pfam N w f hw := by
  obtain ⟨η, hη⟩ := hA
  have hξ : PosDet ξ := PosDet.of_supportedDet (Fact.out : p.Prime).one_lt.le hS
  have hT : PosDet (heckeInfty p) := heckeInfty_posDet p (Fact.out : p.Prime).one_lt.le
  refine funN_ext_upper (fun y z hz => ?_)
  rw [Pfam_algActN N w f hw ξ hξ y z hz]
  have step : algActF N w ((1 - hk matS) * ξ) (Fm N w f) y z =
      algActF N w (heckeInfty p * (1 - hk matS)) (Fm N w f) y z := by
    have h1 := algActF_pmEq N w hw hη (Fm N w f) (Fm_even N w f) y z
    rw [algActF_sub, algActF_one_sub_T_mul N w η _ (Fm_T N w f) (Fm_zero N w f)] at h1
    linear_combination h1
  rw [step, algActF_mul N w _ _ _ y z (posDet_oneSubS.jj hz)]
  have : algActF N w (1 - hk matS) (algActF N w (heckeInfty p) (Fm N w f)) y z =
      algActF N w (1 - hk matS) (fun x t => c * Fm N w f x t) y z :=
    algActF_congr N w _ _ _ y z (fun M hM x => Fm_hecke N w f hN hw p hpN c he x _)
  rw [this, algActF_const_smul, Pi.smul_apply, eval_smul, smul_eq_mul, Pfam_eq_alg N w f hw y z hz]

/-- The scalar matrix `pScal p` is central: `hk (pScal p) * hk M = hk M * hk (pScal p)`. -/
theorem pScal_commute (p : ℕ) (M : Mat2) : hk (pScal p) * hk M = hk M * hk (pScal p) := by
  rw [hk_mul, hk_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- For a prime `p ∤ N`, `algActN N w (hk (pScal p)) (Pfam N w f hw) = p ^ w • Pfam N w f hw`. -/
theorem Pfam_diamond (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    algActN N w (hk (pScal p)) (Pfam N w f hw) = (p : ℂ) ^ w • Pfam N w f hw := by
  have hξ : PosDet (hk (pScal p)) :=
    PosDet.hk (by rw [det_pScal]; have := (Fact.out : p.Prime).pos; positivity)
  refine funN_ext_upper (fun y z hz => ?_)
  rw [Pfam_algActN N w f hw _ hξ y z hz]
  have e : (1 - hk matS) * hk (pScal p) = hk (pScal p) * (1 - hk matS) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, pScal_commute]
  rw [e, algActF_mul N w _ _ _ y z (posDet_oneSubS.jj hz)]
  have : algActF N w (1 - hk matS) (algActF N w (hk (pScal p)) (Fm N w f)) y z =
      algActF N w (1 - hk matS) (fun x t => (p : ℂ) ^ w * Fm N w f x t) y z :=
    algActF_congr N w _ _ _ y z (fun M hM x => Fm_diamond N w f p hpN x _)
  rw [this, algActF_const_smul, Pi.smul_apply, eval_smul, smul_eq_mul, Pfam_eq_alg N w f hw y z hz]

end RamanujanPeterssonGeneral.An4
