module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs
public import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# Exponential decay of cusp forms, and integrability of Eichler integrands

For `f ∈ S_k(Γ₀(N))` and `γ ∈ SL₂(ℤ)`, the function `f ∣[k] γ` is holomorphic on the upper half
plane and decays exponentially at `i∞`. For `u` in the upper half plane, the integrand
`t ↦ famF N (w + 2) f x (u + it) (it)^w i` of the Eichler integral `eichFam N w f x u` is
integrable on `(0, ∞)`.

## Main definitions

* `slT_an2 N`: the matrix `[[1, N], [0, 1]]` of `SL₂(ℤ)`.

## Main results

* `slash_exp_decay_an2`: `f ∣[k] γ = O(exp(-c · Im τ))` at `i∞` for some `c > 0`.
* `integrableOn_ray_an2`: for holomorphic `G : ℍ → ℂ` with such decay, `t ↦ G(u + it) (it)^w i` is
  integrable on `(0, ∞)`.
* `integrableOn_famF_an2`: the integrand of `eichFam N w f x u` is integrable on `(0, ∞)`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open scoped MatrixGroups ModularForm Manifold Pointwise
open CongruenceSubgroup UpperHalfPlane MeasureTheory Asymptotics Filter Set

/-- The matrix `[[1, N], [0, 1]]` (that is, `T^N`) as an element of `SL₂(ℤ)`. -/
def slT_an2 (N : ℕ) : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp⟩

/-- For `f ∈ S_k(Γ₀(N))` and `γ ∈ SL₂(ℤ)`, `f ∣[k] γ` decays exponentially at `i∞`: it is
`O(exp(-c · τ.im))` along `atImInfty` for some `c > 0`. -/
theorem slash_exp_decay_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (γ : SL(2,ℤ)) :
   ∃ c > 0, (⇑f ∣[k] γ) =O[atImInfty] fun τ : ℍ => Real.exp (-c * τ.im) := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) with hg
  have hmem : (N : ℝ) ∈ (ConjAct.toConjAct g⁻¹ • (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have key : (ConjAct.toConjAct g⁻¹)⁻¹ • (Matrix.GeneralLinearGroup.upperRightHom (N : ℝ)) =
        Matrix.SpecialLinearGroup.mapGL ℝ (γ * (slT_an2 N) * γ⁻¹) := by
      have hT : Matrix.SpecialLinearGroup.mapGL ℝ (slT_an2 N) =
          Matrix.GeneralLinearGroup.upperRightHom (N : ℝ) := by
        ext i j
        change (((slT_an2 N : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) i j = _
        fin_cases i <;> fin_cases j <;> simp [slT_an2]
      have e : (ConjAct.toConjAct g⁻¹)⁻¹ = ConjAct.toConjAct g := by simp
      rw [e, map_mul, map_mul, hT, map_inv, ConjAct.smul_def]
      rfl
    rw [key]
    exact Subgroup.mem_map_of_mem _ (by
      rw [Gamma0_mem]
      have h1 := γ.det_coe
      rw [Matrix.det_fin_two] at h1
      have h2 : ((γ * slT_an2 N * γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
          -((N : ℤ) * (γ 1 0 : ℤ) * (γ 1 0 : ℤ)) := by
        have hs : (slT_an2 N : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (N : ℤ); 0, 1] := rfl
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hs,
          Matrix.SpecialLinearGroup.coe_inv]
        simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [h2]
      simp)
  have h := CuspFormClass.exp_decay_atImInfty (CuspForm.translate f g) hN hmem
  refine ⟨2 * Real.pi / N, by positivity, ?_⟩
  rw [hg, CuspForm.coe_translate] at h
  exact h.congr_right (fun τ => by congr 1; ring)

/-- If `G : ℍ → ℂ` is holomorphic and `O(exp(-c · τ.im))` along `atImInfty` with `c > 0`, then for
`0 < u.im` the function `t ↦ G(u + it) · (it)^w · i` (with `G` extended to `ℂ` as `G ∘ ofComplex`)
is integrable on `(0, ∞)`. -/
theorem integrableOn_ray_an2 (G : ℍ → ℂ) (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) (c : ℝ) (hc : 0 < c)
    (hdec : G =O[atImInfty] fun τ : ℍ => Real.exp (-c * τ.im)) (w : ℕ) (u : ℂ) (hu : 0 < u.im) :
    IntegrableOn (fun t : ℝ => (G ∘ ofComplex) (u + Complex.I * t) * (Complex.I * t) ^ w * Complex.I)
      (Ioi 0) := by
  have hcont : ContinuousOn (G ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.1 hG).continuousOn
  have hpath : ∀ t : ℝ, 0 ≤ t → 0 < (u + Complex.I * t).im := fun t ht => by
    simp; positivity
  set F : ℝ → ℂ := fun t => (G ∘ ofComplex) (u + Complex.I * t) * (Complex.I * t) ^ w * Complex.I with hF
  have hFc : ContinuousOn F (Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ => (G ∘ ofComplex) (u + Complex.I * t)) (Ici 0) :=
      hcont.comp (by fun_prop) (fun t ht => hpath t ht)
    exact (h1.mul (by fun_prop)).mul continuousOn_const
  have hnorm : IntegrableOn (fun t => ‖F t‖) (Ioi 0) := by
    refine integrable_of_isBigO_exp_neg (b := c / 2) (by positivity) hFc.norm ?_
    have h1 : (fun t : ℝ => (G ∘ ofComplex) (u + Complex.I * t)) =O[atTop]
        fun t : ℝ => Real.exp (-c * (u.im + t)) := by
      have ht : Tendsto (fun t : ℝ => (ofComplex (u + Complex.I * t) : ℍ)) atTop atImInfty := by
        rw [atImInfty, tendsto_comap_iff]
        refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ u.im tendsto_id)
        filter_upwards [eventually_ge_atTop 0] with t ht
        rw [Function.comp_apply, ofComplex_apply_of_im_pos (hpath t ht)]
        simp
      have := hdec.comp_tendsto ht
      refine this.congr' ?_ ?_
      · exact Eventually.of_forall fun t => rfl
      · filter_upwards [eventually_ge_atTop 0] with t ht
        rw [Function.comp_apply, ofComplex_apply_of_im_pos (hpath t ht)]
        simp
    have h2 : (fun t : ℝ => t ^ w) =O[atTop] fun t : ℝ => Real.exp (c / 2 * t) :=
      (isLittleO_pow_exp_pos_mul_atTop w (by positivity)).isBigO
    have h3 := h1.norm_left.mul h2.norm_left
    have h4 : (fun t => ‖F t‖) =ᶠ[atTop] fun t => ‖(G ∘ ofComplex) (u + Complex.I * t)‖ * ‖t ^ w‖ := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp [hF, norm_pow, abs_of_nonneg ht]
    have h5 : (fun t : ℝ => Real.exp (-c * (u.im + t)) * Real.exp (c / 2 * t)) =O[atTop]
        fun t : ℝ => Real.exp (-(c / 2) * t) := by
      refine (isBigO_const_mul_self (Real.exp (-c * u.im)) (fun t : ℝ => Real.exp (-(c / 2) * t)) atTop).congr_left ?_
      intro t
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    exact (h4.isBigO.trans (h3.trans h5))
  have hmeas : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))) :=
    (hFc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  exact Integrable.mono' hnorm hmeas (Eventually.of_forall fun t => le_rfl)

/-- For `f ∈ S_k(Γ₀(N))` and `γ ∈ SL₂(ℤ)`, `f ∣[k] γ` is holomorphic on the upper half plane. -/
theorem mdifferentiable_slash_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (γ : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑f ∣[k] γ) := by
  rw [ModularForm.SL_slash, ← CuspForm.coe_translate f γ]
  exact (CuspForm.translate f (Matrix.SpecialLinearGroup.toGL
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ))).holo'

/-- For `0 < u.im`, the integrand `t ↦ famF N (w + 2) f x (u + it) · (it)^w · i` of
`eichFam N w f x u` is integrable on `(0, ∞)`. -/
theorem integrableOn_famF_an2 (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) (u : ℂ) (hu : 0 < u.im) :
    IntegrableOn (fun t : ℝ => famF N ((w : ℤ) + 2) f x (u + Complex.I * t) *
      (Complex.I * t) ^ w * Complex.I) (Ioi 0) := by
  obtain ⟨c, hc, hdec⟩ := slash_exp_decay_an2 N ((w : ℤ) + 2) f (liftSL N x)
  refine (integrableOn_ray_an2 _ (mdifferentiable_slash_an2 N _ f _) c hc hdec w u hu).congr_fun ?_
    measurableSet_Ioi
  intro t ht
  have him : 0 < (u + Complex.I * t).im := by
    have : (0 : ℝ) < t := ht
    simp; positivity
  simp only [Function.comp_apply, famF, dite_eq_left him, ofComplex_apply_of_im_pos him]

end RamanujanPeterssonGeneral
