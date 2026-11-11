module

public import RamanujanPetersson.Gamma0.Modular.Level.TraceWSpan
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWTrans

/-!
# The sum `A + B` in weight `0`

In weight `w = 0`, with `λ(Φ) = ∑ₓ Φ(x)(0)`, the space `VN N 0 ∩ ker λ` is `A + B`, where
`A = VN ∩ ker(1 + S)` and `B = VN ∩ ker(1 + U + U²)`. The sum of the coefficients `coeffSum_trw` is
additive and multiplicative.

## Main results

* `Asp_le_ker_lam_trw`, `Bsp_le_ker_lam_trw`: `A` and `B` lie in `ker λ`.
* `ker_lam_le_sup_trw`: `VN N 0 ∩ ker λ ≤ A + B`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- The augmentation of `[M]` is `1`. -/
theorem epsHom_hk_trw (M : Mat2) : epsHom_trw (hk M) = 1 := by
  simp [epsHom_trw, hk]

/-- The sum of the coefficients of `[M]` is `1`. -/
theorem coeffSum_hk_trw (M : Mat2) : coeffSum_trw (hk M) = 1 := by
  rw [← epsHom_eq_trw, epsHom_hk_trw]

/-- The sum of the coefficients is additive. -/
theorem coeffSum_add_trw (ξ η : HeckeAlg) : coeffSum_trw (ξ + η) = coeffSum_trw ξ + coeffSum_trw η := by
  simp [← epsHom_eq_trw]

/-- The sum of the coefficients of `1` is `1`. -/
theorem coeffSum_one_trw : coeffSum_trw 1 = 1 := by
  simp [← epsHom_eq_trw]

/-- The sum of the coefficients is multiplicative. -/
theorem coeffSum_mul_trw (ξ η : HeckeAlg) : coeffSum_trw (ξ * η) = coeffSum_trw ξ * coeffSum_trw η := by
  simp [← epsHom_eq_trw]

section Zero

variable (N : ℕ) [NeZero N]

/-- `λ(δₓ P + δ₋ₓ P) = 2 P(0)`. -/
theorem lamN_eL_trw (x : PVec N) (P : ℂ[X]) : lamN_trw N (eL_trw N x P) = 2 * P.coeff 0 := by
  have : eL_trw N x P = Pi.single x P + Pi.single (-x) P := by
    funext v; simp [eL_apply_trw]
  rw [this, map_add]
  have h : ∀ y : PVec N, lamN_trw N (Pi.single y P) = P.coeff 0 := by
    intro y
    simp only [lamN_trw, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz; simp [Pi.single_apply, hz]
    · simp
  rw [h, h]; ring

/-- In weight `0`, `A = VN ∩ ker(1 + S)` lies in the kernel of `λ = lamN_trw N`. -/
theorem Asp_le_ker_lam_trw : Asp_trw N 0 ≤ LinearMap.ker (lamN_trw N) := by
  intro Φ hΦ
  have h := hΦ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker] at h
  rw [LinearMap.mem_ker]
  replace h := congrArg (lamN_trw N) h
  rw [map_zero, lamN_algActN_trw, coeffSum_add_trw, coeffSum_one_trw, coeffSum_hk_trw] at h
  have : (2 : ℂ) * lamN_trw N Φ = 0 := by
    push_cast at h; linear_combination h
  simpa using this

/-- In weight `0`, `B = VN ∩ ker(1 + U + U²)` lies in the kernel of `λ = lamN_trw N`. -/
theorem Bsp_le_ker_lam_trw : Bsp_trw N 0 ≤ LinearMap.ker (lamN_trw N) := by
  intro Φ hΦ
  have h := hΦ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker] at h
  rw [LinearMap.mem_ker]
  replace h := congrArg (lamN_trw N) h
  rw [map_zero, lamN_algActN_trw, coeffSum_add_trw, coeffSum_add_trw, coeffSum_one_trw, coeffSum_hk_trw, coeffSum_hk_trw] at h
  have : (3 : ℂ) * lamN_trw N Φ = 0 := by
    push_cast at h; linear_combination h
  simpa using this

/-- In weight `0`, for a primitive `x` and a constant `c`:
`eL_trw N (0, 1) c - eL_trw N x c ∈ A + B`. -/
theorem eL_zero_one_sub_mem_trw (x : PVec N) (hx : addOrderOf x = N) (c : ℂ) :
    eL_trw N ![0, 1] (C c) - eL_trw N x (C c) ∈ Asp_trw N 0 ⊔ Bsp_trw N 0 := by
  obtain ⟨g, hg⟩ := exists_sl2_rowAct_trw N x hx
  have hΦ := eL_mem_VN_trw N 0 ![0, 1] (addOrderOf_zero_one_trw N) (C c) (mem_degreeLT.2 (lt_of_le_of_lt degree_C_le (by norm_num)))
  have h := sub_actN_mem_sup_trw N 0 ⟨0, by simp⟩ g _ hΦ
  rw [actN_eL_trw, hg] at h
  simpa [polyActW_zero_coeff_trw] using h

/-- In weight `0`, `VN N 0 ⊓ ker λ ≤ A ⊔ B`. -/
theorem ker_lam_le_sup_trw : VN N 0 ⊓ LinearMap.ker (lamN_trw N) ≤ Asp_trw N 0 ⊔ Bsp_trw N 0 := by
  rintro Φ ⟨hΦ, hl⟩
  set K := Asp_trw N 0 ⊔ Bsp_trw N 0 with hK
  have hc : ∀ x, Φ x = C ((Φ x).coeff 0) := by
    intro x
    have := (hΦ x).1
    rw [mem_degreeLT] at this
    exact eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 (by simpa using this))
  have h1 : ∀ x : PVec N, eL_trw N x (Φ x) - eL_trw N ![0, 1] (Φ x) ∈ K := by
    intro x
    by_cases hx : addOrderOf x = N
    · rw [hc x]
      exact (neg_sub (eL_trw N ![0,1] (C ((Φ x).coeff 0))) _ ▸ neg_mem
        (eL_zero_one_sub_mem_trw N x hx ((Φ x).coeff 0)))
    · rw [(hΦ x).2.1 hx]; simp
  have h2 : Φ - (1 / 2 : ℂ) • eL_trw N ![0, 1] (∑ x, Φ x) ∈ K := by
    have e : Φ - (1 / 2 : ℂ) • eL_trw N ![0, 1] (∑ x, Φ x) =
        (1 / 2 : ℂ) • ∑ x : PVec N, (eL_trw N x (Φ x) - eL_trw N ![0, 1] (Φ x)) := by
      rw [Finset.sum_sub_distrib, ← map_sum, smul_sub, ← eL_sum_trw N 0 Φ hΦ]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => h1 x)
  have h3 : ∑ x, Φ x = 0 := by
    have : ∑ x, Φ x = C (∑ x, (Φ x).coeff 0) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ => hc x
    rw [this]
    have : ∑ x, (Φ x).coeff 0 = 0 := hl
    rw [this]; simp
  rw [h3, map_zero, smul_zero, sub_zero] at h2
  exact h2

end Zero

end RamanujanPeterssonGeneral
