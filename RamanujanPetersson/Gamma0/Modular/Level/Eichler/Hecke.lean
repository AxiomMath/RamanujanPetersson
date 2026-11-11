module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeId
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeAlg
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeEich

/-!
# Hecke equivariance of the Eichler family

Let `f ∈ S_k(Γ₀(N))`, `k = w + 2`, be an eigenform of the Hecke operator `T_p` with eigenvalue `c`
(`IsHeckeEigenformAt f p c`) for a prime `p ∤ N`. For primitive `y` (`addOrderOf y = N`) and `z` in
the upper half plane, the family of Eichler integrals `eichFam N w f` satisfies
`(eichFam N w f | T_p^∞)(y)(z) = c · eichFam N w f y z`, where `T_p^∞ = heckeInfty p` acts by the
weight-`(-w)` action `algActF`.

## Main results

* `pointwise_an2`: the identity for the integrands,
  `∑ (a^(w+1)/d) · famF N k f xᵢ ((aσ + b)/d) = c · famF N k f y σ` for `σ` in the upper half
  plane; the sum runs over the matrices `[[a, b], [0, d]]` of `T_p^∞`, and `xᵢ` is primitive with
  `xᵢ · [[a, b], [0, d]] = y`.
* `algActF_heckeInfty_eichFam`: `(eichFam N w f | T_p^∞)(y)(z) = c · eichFam N w f y z`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open scoped MatrixGroups ModularForm
open UpperHalfPlane

/-- On the upper half plane, `famF N k f x u` is the value at `u` of `f ∣[k] liftSL N x`. -/
theorem famF_eq_an2 (N : ℕ) (k : ℤ) (f : CuspForm (Gamma0 N) k) (x : PVec N) (u : ℂ)
    (hu : 0 < u.im) : famF N k f x u = (⇑f ∣[k] liftSL N x) ⟨u, hu⟩ := by
  simp [famF, hu]

/-- Let `f ∈ S_{w+2}(Γ₀(N))` satisfy `IsHeckeEigenformAt f p c` for a prime `p ∤ N`, let
`addOrderOf y = N`, and for each `i = ⟨a, b⟩ ∈ idx_an2 p` let `x i` have additive order `N` and
satisfy `x i · [[a, b], [0, d]] = y`, where `d = p / a`. Then for `0 < σ.im`,
`∑ᵢ (a^(w+1)/d) · famF N (w + 2) f (x i) ((aσ + b)/d) = c · famF N (w + 2) f y σ`. -/
theorem pointwise_an2 (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (c : ℂ) (he : IsHeckeEigenformAt f p c)
    (y : PVec N) (hy : addOrderOf y = N) (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y) (σ : ℂ) (hσ : 0 < σ.im) :
    ∑ i ∈ idx_an2 p, ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
      famF N ((w : ℤ) + 2) f (x i) (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ)) =
      c * famF N ((w : ℤ) + 2) f y σ := by
  have hpp : p.Prime := Fact.out
  have key := sum_slash_coset_an2 N ((w : ℤ) + 2) f p hpN c he y hy x hx ⟨σ, hσ⟩
  rw [famF_eq_an2 N _ f y σ hσ, ← key]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨a, b⟩ := i
  obtain ⟨ha, hb⟩ := (mem_idx_an2 p a b hpp.pos).1 hi
  have hdet := det_upM_an2 p a b ha
  have hdpos : 0 < p / a :=
    Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)
  have hMpos : 0 < (upM_an2 a b (p / a)).det := by rw [hdet]; exact_mod_cast hpp.pos
  rw [slash_glM_an2 _ _ _ hMpos, hdet, jj_upM_an2]
  have hmob : ((glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) : ℍ) : ℂ) =
      ((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ) := by
    rw [coe_smul_glM_an2 _ hMpos]
    simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
  have him : 0 < (((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ)).im := by
    rw [← hmob]; exact UpperHalfPlane.im_pos _
  rw [famF_eq_an2 N _ f _ _ him]
  have e : (⟨((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ), him⟩ : ℍ) =
      glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) := UpperHalfPlane.ext hmob.symm
  rw [e]
  have hd0 : (((p / a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hpa : (p : ℂ) = (a : ℂ) * ((p / a : ℕ) : ℂ) := by
    have : a * (p / a) = p := Nat.mul_div_cancel' ha
    exact_mod_cast this.symm
  have hk : ((w : ℤ) + 2 - 1) = ((w + 1 : ℕ) : ℤ) := by push_cast; ring
  have hk2 : -((w : ℤ) + 2) = -((w + 2 : ℕ) : ℤ) := by push_cast; ring
  dsimp only
  simp only [Int.cast_natCast]
  rw [hk, hk2, zpow_natCast, zpow_neg, zpow_natCast, hpa]
  push_cast
  field_simp
  ring

/-- Hecke equivariance of the Eichler family: for `5 ≤ N`, even `w`, a prime `p ∤ N` and
`f ∈ S_{w+2}(Γ₀(N))` with `IsHeckeEigenformAt f p c`,
`algActF N w (heckeInfty p) (eichFam N w f) y z = c * eichFam N w f y z` whenever
`addOrderOf y = N` and `0 < z.im`. -/
theorem algActF_heckeInfty_eichFam (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (c : ℂ)
    (he : IsHeckeEigenformAt f p c) (y : PVec N) (hy : addOrderOf y = N) (z : ℂ) (hz : 0 < z.im) :
    algActF N w (heckeInfty p) (eichFam N w f) y z = c * eichFam N w f y z := by
  have hpp : p.Prime := Fact.out
  have hheckeInfty : heckeInfty p =
      ∑ i ∈ idx_an2 p, hk (upM_an2 i.1 i.2 (p / i.1)) := by
    unfold heckeInfty idx_an2
    rw [Finset.sum_sigma]
    rfl
  rw [hheckeInfty, algActF_sum_hk_an2]
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hunit : IsUnit ((p : ℤ) : ZMod N) := by
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime p N).2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpN)
  have hex : ∀ i ∈ idx_an2 p, ∃ x : PVec N, rowAct N x (upM_an2 i.1 i.2 (p / i.1)) = y ∧
      ∀ x' : PVec N, rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y → x' = x := fun i hi =>
    exists_unique_row_an2 N _ (by rw [det_upM_an2 p _ _ (hmem i hi).1]; exact hunit) y
  choose! x hxr hxu using hex
  have hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y := fun i hi =>
    ⟨addOrderOf_of_rowAct_an2 N _ (x i) y hy (hxr i hi), hxr i hi⟩
  have hact : ∀ i ∈ idx_an2 p, actF N w (upM_an2 i.1 i.2 (p / i.1)) (eichFam N w f) y z =
      ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
        eich w (fun σ => famF N ((w : ℤ) + 2) f (x i)
          (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z := by
    intro i hi
    obtain ⟨ha, hb⟩ := hmem i hi
    have hfilt : Finset.univ.filter (fun x' : PVec N =>
        rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y) = {x i} := by
      ext x'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hxu i hi x', fun h => h ▸ hxr i hi⟩
    unfold actF
    rw [hfilt, Finset.sum_singleton, jj_upM_an2]
    simp only [eichFam, mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
    have := eich_comp_upper_an2 w (famF N ((w : ℤ) + 2) f (x i)) i.1 (p / i.1) (i.2 : ℤ)
      (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)) z
    simpa using this
  rw [Finset.sum_congr rfl hact]
  have hint : ∀ i ∈ idx_an2 p, MeasureTheory.IntegrableOn (fun t : ℝ => famF N ((w : ℤ) + 2) f (x i)
      (((i.1 : ℂ) * (z + Complex.I * t) + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ)) *
      (Complex.I * t) ^ w * Complex.I) (Set.Ioi 0) := fun i hi => by
    obtain ⟨ha, hb⟩ := hmem i hi
    exact integrableOn_famF_scaled_an2 N w f (x i) i.1 (p / i.1) i.2
      (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)) z hz
  rw [← eich_sum_an2 w (idx_an2 p) (fun i => (i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ))
    (fun i σ => famF N ((w : ℤ) + 2) f (x i)
      (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z hint]
  rw [eich_congr_an2 w _ (fun σ => c * famF N ((w : ℤ) + 2) f y σ) z hz
    (fun σ hσ => pointwise_an2 N w p hpN f c he y hy x hx σ hσ), eich_const_mul_an2]
  rfl

end RamanujanPeterssonGeneral
