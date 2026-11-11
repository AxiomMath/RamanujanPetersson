module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeAux
public import RamanujanPetersson.Modular.Hecke.QExp

/-!
# The `T_p`-eigenvalue identity on the upper half plane at level `N`

Let `f ∈ S_k(Γ₀(N))` be an eigenform of `T_p` with eigenvalue `c`, stated on `q`-expansions
(`IsHeckeEigenformAt f p c`), for a prime `p`. Then
`(1/p) ∑_{b<p} f((z+b)/p) + p^(k-1) f(pz) = c f(z)` for `z` in the upper half plane.

## Main results

* `one_mem_strictPeriods_an2`: `1` is a strict period of `Γ₀(N)`.
* `hecke_qexp_eigen_an2`: `(1/p) ∑_{b<p} f((z+b)/p) + p^(k-1) f(pz) = c f(z)`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane

/-- `1` is a strict period of `Γ₀(N)` (viewed in `GL₂(ℝ)`), that is, `[[1, 1], [0, 1]] ∈ Γ₀(N)`. -/
theorem one_mem_strictPeriods_an2 (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  have hT : Matrix.SpecialLinearGroup.mapGL ℝ (slT_an2 1) =
      Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) := by
    ext i j
    change (((slT_an2 1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) i j = _
    fin_cases i <;> fin_cases j <;> simp [slT_an2]
  rw [← hT]
  refine Subgroup.mem_map_of_mem _ ?_
  rw [Gamma0_mem]
  simp [slT_an2]

/-- If `f ∈ S_k(Γ₀(N))` satisfies `IsHeckeEigenformAt f p c` for a prime `p`, then
`(1/p) ∑_{b<p} f((z + b)/p) + p^(k-1) f(pz) = c f(z)` for `z ∈ ℍ`, the arguments of `f` being taken
in `ℍ` through `ofComplex`. -/
theorem hecke_qexp_eigen_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (p : ℕ)
    [Fact p.Prime] (c : ℂ) (he : IsHeckeEigenformAt f p c) (z : ℍ) :
    (1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
        f (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ))) +
      (p : ℂ) ^ (k - 1) * f (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ))) =
      c * f z := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hF : ∀ w : ℍ, HasSum (fun n => (qExpansion 1 (⇑f)).coeff n *
      Function.Periodic.qParam 1 (w : ℂ) ^ n) (f w) :=
    fun w => ModularForm.hasSum_qExpansion f one_pos (one_mem_strictPeriods_an2 N) w
  have h1 := RamanujanPetersson.hasSum_hecke_piece (fun n => (qExpansion 1 (⇑f)).coeff n) (⇑f) hF
    1 p one_pos hp z
  have h2 := RamanujanPetersson.hasSum_hecke_piece (fun n => (qExpansion 1 (⇑f)).coeff n) (⇑f) hF
    p 1 hp one_pos z
  have h3 := (h1.mul_left (1 / (p : ℂ))).add (h2.mul_left ((p : ℂ) ^ (k - 1)))
  have h4 := (hF z).mul_left c
  have h5 : HasSum (fun n => c * ((qExpansion 1 (⇑f)).coeff n *
      Function.Periodic.qParam 1 (z : ℂ) ^ n)) ((1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
        f (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ))) +
      (p : ℂ) ^ (k - 1) * ∑ b ∈ Finset.range 1,
        f (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + (b : ℂ)) / ((1 : ℕ) : ℂ)))) := by
    refine Eq.mp (congrArg (fun F => HasSum F _) ?_) h3
    funext n
    have hn := he n
    simp only [coeff] at hn
    by_cases hpn : p ∣ n
    · simp only [hpn, ite_true, one_dvd, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
    · simp only [hpn, ite_false, one_dvd, ite_true, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
  have h6 := h5.unique h4
  simpa [Finset.sum_range_one] using h6.symm.symm