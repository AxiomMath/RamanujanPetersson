module

public import RamanujanPetersson.ModularForms.Kronecker.CosetQExp
public import RamanujanPetersson.ModularForms.Kronecker.Polynomial

/-!
# Kronecker: `j` of a fixed point of a primitive matrix of non-square determinant is integral

Let `N` be a non-square and `τ ∈ ℍ` a fixed point of a primitive integer matrix of determinant `N`
(for example `τ = π`, a root of `X² - tX + q` with `t² < 4q`, fixed by `[[t + c, -q], [1, c]]`,
whose determinant `c² + tc + q` can be chosen non-square). Then `j(τ)` is an algebraic integer.

## Main results

* `isIntegral_jFun_of_fixed`: Kronecker's integrality theorem, fixed-point form.
-/

@[expose] public noncomputable section

open UpperHalfPlane Polynomial

open scoped Manifold MatrixGroups

namespace RamanujanPetersson.Kronecker

/-- The ring `algInt` of algebraic integers is integral over `ℤ`. -/
instance : Algebra.IsIntegral ℤ algInt where
  isIntegral x := by
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ algInt ℂ)
      (Subtype.val_injective (p := (· ∈ algInt)))).mp x.2

/-- If `P ∈ algInt[X]` has degree at most `m`, its coefficient of `X^m` is a unit, and `P(z) = 0`,
then `z` is integral over `ℤ`. -/
theorem isIntegral_of_aeval_algInt {z : ℂ} {m : ℕ} (P : Polynomial algInt) (hdeg : P.natDegree ≤ m)
    (hu : IsUnit (P.coeff m)) (hz : (P.map algInt.subtype).eval z = 0) : IsIntegral ℤ z := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hu
  have hlead : P.leadingCoeff = P.coeff m := by
    have : P.natDegree = m := by
      by_contra hne
      have : P.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hdeg hne)
      rw [this] at hu
      exact not_isUnit_zero hu
    rw [Polynomial.leadingCoeff, this]
  obtain ⟨v, hv⟩ := hu
  have hmon : (Polynomial.C (↑v⁻¹ : algInt) * P).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul' ]
    · rw [Polynomial.leadingCoeff_C, hlead, ← hv]; simp
    · rw [Polynomial.leadingCoeff_C, hlead, ← hv]; simp
  have hint : IsIntegral algInt z := by
    refine ⟨_, hmon, ?_⟩
    have h0 : Polynomial.eval₂ (algebraMap algInt ℂ) z P = 0 := by
      rw [Polynomial.eval₂_eq_eval_map]; exact hz
    rw [Polynomial.eval₂_mul, h0, mul_zero]
  exact isIntegral_trans (R := ℤ) (A := algInt) z hint

/-- For `a, d > 0`, the Möbius map `cosetMap (a, b, d)` is holomorphic on `ℍ`. -/
lemma mdifferentiable_cosetMap {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cosetMap x) := by
  have hdet : (cosetMatrix x).det = x.1 * x.2.2 := by
    simp [cosetMatrix, Matrix.det_fin_two]
  have h0 : (cosetMatrix x).det ≠ 0 := by
    rw [hdet]; positivity
  have : cosetMap x = fun τ ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x) h0 • τ := by
    funext τ; simp [cosetMap, h0]
  rw [this]
  refine mdifferentiable_smul ?_
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  change 0 < (cosetMatrix x).det
  rw [hdet]; positivity

/-- **Kronecker's integrality theorem**, fixed-point form: if `N` is not a square and `τ ∈ ℍ` is a
fixed point of a primitive integer matrix of determinant `N`, then `j(τ)` is an algebraic integer.
-/
theorem isIntegral_jFun_of_fixed {N : ℕ} [NeZero N] (hN : ¬ IsSquare N)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = N)
    (hprim : ∀ k : ℤ, (∀ i j, k ∣ M i j) → IsUnit k) (τ : ℍ)
    (hfix : (M 0 0 : ℂ) * τ + M 0 1 = τ * ((M 1 0 : ℂ) * τ + M 1 1)) :
    IsIntegral ℤ (jFun τ) := by
  classical
  set s := primCosetReps N with hs
  have hmem : ∀ x : s, x.1.1 * x.1.2.2 = N := fun x ↦ (Finset.mem_filter.mp x.2).2.1
  have had : ∀ x : s, x.1.1 ≠ x.1.2.2 := fun x h ↦ hN ⟨x.1.1, by
    rw [← hmem x]; exact congrArg _ h.symm⟩
  choose M' e u hM he using fun x : s ↦ exists_hasQExp_jFun_sub_cosetMap x.2 (had x)
  obtain ⟨c, hc, hc0⟩ := HasQExp.prod (A := algInt) (N := N) (Finset.univ : Finset s)
    (M := M') (a := e) (f := fun x τ ↦ jFun τ - jFun (cosetMap x.1 τ)) fun x _ ↦ hM x
  set g : ℍ → ℂ := fun τ ↦ ∏ x : s, (jFun τ - jFun (cosetMap x.1 τ)) with hg
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), g (γ • τ) = g τ := by
    intro γ τ
    obtain ⟨σ, hσ⟩ := exists_equiv_cosetMap_smul N γ
    calc g (γ • τ) = ∏ x : s, (jFun τ - jFun (cosetMap (σ x).1 τ)) := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          obtain ⟨γ', h⟩ := hσ x τ
          rw [jFun_smul, h, jFun_smul]
      _ = g τ := Equiv.prod_comp σ (fun y : s ↦ jFun τ - jFun (cosetMap y.1 τ))
  have hper : ∀ τ : ℍ, g ((1 : ℝ) +ᵥ τ) = g τ := fun τ ↦ by
    rw [← modular_T_smul]; exact hinv _ _
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    have := MDifferentiable.prod (I := 𝓘(ℂ)) (t := (Finset.univ : Finset s))
      (f := fun (x : s) ↦ fun τ : ℍ ↦ jFun τ - jFun (cosetMap x.1 τ)) fun x _ ↦
      mdifferentiable_jFun.sub (mdifferentiable_jFun.comp
        (mdifferentiable_cosetMap (pos_of_mem_primCosetReps x.2).1
          (pos_of_mem_primCosetReps x.2).2))
    have e : g = ∏ x ∈ (Finset.univ : Finset s), fun τ : ℍ ↦ jFun τ - jFun (cosetMap x.1 τ) := by
      funext τ; simp [hg, Finset.prod_apply]
    rw [e]; exact this
  have hu : (c 0) ≠ 0 := by
    rw [hc0]
    refine Finset.prod_ne_zero_iff.mpr fun x _ ↦ ?_
    rw [he x]; exact fun h ↦ (u x).ne_zero (Subtype.ext h)
  obtain ⟨x0, hx0, γ0, hγ⟩ := exists_cosetMap_eq_smul_of_fixed M hdet hprim τ hfix
  have hg0 : g τ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨x0, hx0⟩ : s))
      (by change jFun τ - jFun (cosetMap x0 τ) = 0; rw [hγ, jFun_smul, sub_self])
  obtain ⟨m, hm⟩ := HasQExp.dvd_of_periodic hc hper hu
  rw [hm] at hc
  have hc1 := HasQExp.of_periodic hc hper
  obtain ⟨P, hdeg, hcoef, hP⟩ := exists_polynomial_jFun hhol hinv hc1
  have hPc : P.coeff m = ((∏ x, u x : algIntˣ) : algInt) := by
    apply Subtype.ext
    rw [hcoef]
    simp [hc0, he]
  exact isIntegral_of_aeval_algInt P hdeg (hPc ▸ Units.isUnit _) (by rw [← hP τ]; exact hg0)

end RamanujanPetersson.Kronecker
