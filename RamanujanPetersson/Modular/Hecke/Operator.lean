module

public import RamanujanPetersson.Modular.Basic
public import RamanujanPetersson.Modular.Hecke.QExp
public import RamanujanPetersson.Modular.Hecke.Slash

/-!
# The Hecke operator `T_m` on `S₁₂(SL₂(ℤ))`

`(T_m f)(z) = m¹¹ ∑_{ad = m, 0 ≤ b < d} d⁻¹² f((az + b)/d)` (Serre, *A course in arithmetic*,
VII.5; Diamond–Shurman 5.3). It is a cusp form of weight 12 (the matrices `[[a, b], [0, d]]`
represent `SL₂(ℤ) \ {M ∈ M₂(ℤ) : det M = m}`, and right multiplication by `SL₂(ℤ)` permutes these
cosets), with `q`-coefficients `∑_{d ∣ (m, n)} d¹¹ a_{mn/d²}`.

## Main definitions

* `heckeFun`: the Hecke operator `T_m` of weight 12 on functions `ℍ → ℂ`.

## Main results

* `exists_cuspForm_heckeFun`: `T_m` maps cusp forms of weight 12 and level one to cusp forms.
* `qExpansion_coeff_heckeFun`: the `q`-expansion coefficients of `T_m f`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold

/-- The Hecke operator `T_m` of weight 12 on functions `ℍ → ℂ`. -/
def heckeFun (m : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (m : ℂ) ^ 11 * ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
    ((m / a : ℕ) : ℂ) ^ (-12 : ℤ) *
      f (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / a : ℕ) : ℂ)))

/-- For `m ≥ 1`, `T_m` maps cusp forms of weight 12 and level one to cusp forms: `heckeFun m f` is
the underlying function of a cusp form. -/
theorem exists_cuspForm_heckeFun (m : ℕ) (hm : 1 ≤ m)
    (f : CuspForm 𝒮ℒ 12) :
    ∃ g : CuspForm 𝒮ℒ 12, ⇑g = heckeFun m ⇑f := by
  have hfun : heckeFun m ⇑f = ∑ x ∈ hset m, (⇑f) ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1) :=
    hecke_expr_eq_sum_slash m hm ⇑f
  have hf : ∀ γ : SL(2, ℤ), (⇑f) ∣[(12 : ℤ)] γ = ⇑f := fun γ =>
    SlashInvariantFormClass.slash_action_eq f _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  have hinv : ∀ γ : SL(2, ℤ), heckeFun m ⇑f ∣[(12 : ℤ)] γ = heckeFun m ⇑f := fun γ => by
    rw [hfun]; exact sum_upper_slash_invariant m hm _ hf γ
  have hzero : IsZeroAtImInfty (heckeFun m ⇑f) := by
    rw [hfun]
    exact sum_upper_isZeroAtImInfty m hm _ (CuspFormClass.zero_at_infty f)
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (heckeFun m ⇑f) := by
    rw [hfun]; exact sum_upper_mdifferentiable m _ f.holo'
  refine ⟨{ toFun := heckeFun m ⇑f
            slash_action_eq' := fun A hA => by obtain ⟨A, rfl⟩ := hA; exact hinv A
            holo' := hmd
            zero_at_cusps' := ?_ }, rfl⟩
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [hinv γ]
    exact hzero

/-- The `q`-expansion of `T_m f`: if `g = T_m f`, the `n`-th coefficient of `g` is
`∑_{d ∣ (m, n)} d¹¹ a_{mn/d²}`, where `a_k` is the `k`-th coefficient of `f`. -/
theorem qExpansion_coeff_heckeFun (m : ℕ) (hm : 1 ≤ m)
    (f g : CuspForm 𝒮ℒ 12) (hg : ⇑g = heckeFun m ⇑f)
    (n : ℕ) :
    (qExpansion 1 g).coeff n =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ 11 * (qExpansion 1 f).coeff (m * n / d ^ 2) := by
  have hf : ∀ w : ℍ, HasSum
      (fun n => (qExpansion 1 (⇑f)).coeff n * Function.Periodic.qParam 1 (w : ℂ) ^ n) (f w) :=
    fun w => ModularForm.hasSum_qExpansion f one_pos (by simp) w
  have := ModularFormClass.qExpansion_coeff_unique (F := CuspForm 𝒮ℒ 12) (Γ := 𝒮ℒ) (k := 12)
    (f := g) (h := 1)
    (c := fun n => ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ 11 * (qExpansion 1 f).coeff (m * n / d ^ 2))
    one_pos (by simp) (fun τ => by
      have := hasSum_heckeFun_expr m hm (fun n => (qExpansion 1 (⇑f)).coeff n) (⇑f) hf τ
      simpa [hg, heckeFun] using this) n
  exact this.symm

end RamanujanPetersson
