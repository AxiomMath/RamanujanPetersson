module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.EichAnalysis
public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# Holomorphy and exponential decay of `f ∣ γ`

For a cusp form `f` of weight `k > 0` on `Γ₀(N)` and `γ ∈ SL₂(ℤ)`, the translate `f ∣[k] γ`, as a
function on `ℂ` that is `0` off the upper half plane, is holomorphic on the upper half plane and
decays exponentially on every half plane `Im z ≥ ε`, `ε > 0`.

## Main results

* `slash_cuspForm_an3`: `f ∣[k] γ` satisfies `ExpDecayAn3` and is holomorphic on `UHPAn3`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise

/-- For `0 < k`, a cusp form `f` of weight `k` on `Γ₀(N)` slashed by `γ ∈ SL₂(ℤ)`, as a function on
`ℂ` that is `0` off the upper half plane, is `O(exp(-c Im z))` on every half plane `Im z ≥ ε`,
`ε > 0` (`ExpDecayAn3`), and is holomorphic on the upper half plane. -/
theorem slash_cuspForm_an3 (N : ℕ) [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 N) k) (γ : SL(2, ℤ)) :
    ExpDecayAn3 (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0) ∧
    DifferentiableOn ℂ (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0)
      UHPAn3 := by
  set σ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hσ
  let f' := CuspForm.translate f σ
  have hf' : ⇑f' = ⇑f ∣[k] γ := CuspForm.coe_translate f γ
  haveI hΓ' : (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 N))).IsArithmetic := by
    have e : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ))
        (Matrix.SpecialLinearGroup.mapGL ℚ γ) = σ := by
      ext i j
      simp [hσ, Matrix.SpecialLinearGroup.mapGL]
    have := Subgroup.IsArithmetic.conj (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
        (Gamma0 N)) (Matrix.SpecialLinearGroup.mapGL ℚ γ)⁻¹
    rw [map_inv, e] at this
    exact this
  have hh : 0 < (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 N))).strictWidthInfty := Subgroup.strictWidthInfty_pos _
  have hmem := Subgroup.strictWidthInfty_mem_strictPeriods
    (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 N)))
  set h := (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 N))).strictWidthInfty with hhdef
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
    · push_neg at hYτ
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

end RamanujanPeterssonGeneral
