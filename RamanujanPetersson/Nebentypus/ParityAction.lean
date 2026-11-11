module

public import RamanujanPetersson.Nebentypus.ParitySymbols
public import RamanujanPetersson.Gamma0.Modular.Level.Action
public import RamanujanPetersson.Gamma0.Modular.Level.EigenFun

/-!
# The actions of `M` and `-M` on families with central sign `(-1)^w`

On polynomials, `polyActW w (-M) = (-1)^w polyActW w M`. On a family `Φ` with
`Φ(-v) = (-1)^w Φ(v)`, the substitution `x ↦ -x` in the sum defining the action contributes the
same sign, so `M` and `-M` act in the same way. The same holds for the action `actF` on families of
functions of a complex variable.

## Main results

* `polyActW_neg_parity`: `polyActW w (-M) = centralScalar w • polyActW w M`.
* `actN_neg_mat_parity`: `M` and `-M` act in the same way on a family with central sign
  `centralScalar w`.
* `actN_mem_VNParity`: a matrix whose determinant is a unit mod `N` preserves `VNParity N w`.
* `algActN_pmEq_parity`: elements of `HeckeAlg` that are equal modulo `±1` act in the same way on
  `VNParity N w`.
* `actF_neg_parity`, `algActF_pmEq_parity`: the same two statements for `actF` and `algActF`.
* `actF_parity`, `algActF_parity`: `actF` and `algActF` preserve the central sign `centralScalar w`
  of a family.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4

/-- `polyActW w (-M) = centralScalar w • polyActW w M`. -/
theorem polyActW_neg_parity (w : ℕ) (M : Mat2) :
    polyActW w (-M) = centralScalar w • polyActW w M := by
  refine LinearMap.ext fun P => ?_
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have e1 : C (((-M) 0 0 : ℤ) : ℂ) * X + C (((-M) 0 1 : ℤ) : ℂ) =
      -(C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) := by simp; ring
  have e2 : C (((-M) 1 0 : ℤ) : ℂ) * X + C (((-M) 1 1 : ℤ) : ℂ) =
      -(C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) := by simp; ring
  rw [e1, e2, neg_pow, neg_pow _ (w - i)]
  have hs : (-1 : ℂ[X]) ^ i * (-1) ^ (w - i) = C (centralScalar w) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    simp [centralScalar]
  rw [smul_eq_C_mul, ← hs]
  ring

/-- If `Φ (-v) = centralScalar w • Φ v` for every `v`, then `actN N w (-M) Φ = actN N w M Φ`. -/
theorem actN_neg_mat_parity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (Φ : FunN N) (hΦ : ∀ v, Φ (-v) = centralScalar w • Φ v) :
    actN N w (-M) Φ = actN N w M Φ := by
  ext1 y
  rw [actN_apply, actN_apply, polyActW_neg_parity]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec]
    rw [rowAct_neg_mat] at hx
    exact hx
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec, rowAct_neg_mat, hx, neg_neg]
  · intro x _
    simp
  · intro x _
    simp
  · intro x _
    rw [LinearMap.smul_apply, hΦ, map_smul]

/-- If `det M` is a unit mod `N`, then `actN N w M` maps `VNParity N w` into itself. -/
theorem actN_mem_VNParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (hM : IsUnit ((M.det : ℤ) : ZMod N)) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) : actN N w M Φ ∈ VNParity N w := by
  refine fun v => ⟨?_, fun h => ?_, ?_⟩
  · rw [actN_apply]
    exact Submodule.sum_mem _ fun x _ => polyActW_mem w M _
  · rw [actN_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : addOrderOf x ≠ N := by
      rw [← rowAct_addOrderOf N M hM x, hx]
      exact h
    rw [(hΦ x).2.1 hx']
    simp
  · rw [actN_apply, actN_apply, Finset.smul_sum]
    refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [rowAct_neg_vec, hx, neg_neg]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [rowAct_neg_vec, hx]
    · intro x _
      simp
    · intro x _
      simp
    · intro x _
      rw [(hΦ x).2.2, map_smul, smul_smul,
        centralScalar_mul_self, one_smul]

/-- If `ξ` and `η` are equal modulo `±1` (`PMEq ξ η`), then `algActN N w ξ Φ = algActN N w η Φ` for
every `Φ ∈ VNParity N w`. -/
theorem algActN_pmEq_parity (N : ℕ) [NeZero N] (w : ℕ)
    {ξ η : HeckeAlg} (h : PMEq ξ η) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    algActN N w ξ Φ = algActN N w η Φ := by
  have key : ∀ x ∈ pmSpan, algActN N w x Φ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨M, rfl⟩ := hx
      rw [algActN_sub, algActN_hk, algActN_hk, LinearMap.sub_apply,
        actN_neg_mat_parity N w M Φ (fun v => (hΦ v).2.2), sub_self]
    | zero =>
      rw [algActN_zero]
      rfl
    | add x y _ _ hx hy =>
      rw [algActN_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx =>
      rw [algActN_smul, LinearMap.smul_apply, hx, smul_zero]
  have hz := key _ h
  rwa [algActN_sub, LinearMap.sub_apply, sub_eq_zero] at hz

/-- If `Ψ (-x) z = centralScalar w • Ψ x z` for all `x` and `z`, then
`actF L w (-M) Ψ = actF L w M Ψ`. -/
theorem actF_neg_parity (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2)
    (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w • Ψ x z)
    (y : PVec L) (z : ℂ) :
    actF L w (-M) Ψ y z = actF L w M Ψ y z := by
  rw [actF_def, actF_def, mob_neg, jj_neg]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [← neg_eq_iff_eq_neg.mpr hx.symm]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [hx]
    simp
  · intro x _
    rw [hΨ, neg_pow]
    simp only [smul_eq_mul]
    simp only [centralScalar]
    ring

/-- If `Ψ (-x) z = centralScalar w • Ψ x z` for all `x` and `z`, and `PMEq ξ η`, then
`algActF L w ξ Ψ = algActF L w η Ψ`. -/
theorem algActF_pmEq_parity (L : ℕ) [NeZero L] (w : ℕ)
    {ξ η : HeckeAlg} (h : PMEq ξ η) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w • Ψ x z)
    (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ y z = algActF L w η Ψ y z := by
  rw [algActF_def, algActF_def]
  exact linA_pmEq _ (fun M => actF_neg_parity L w M Ψ hΨ y z) h

/-- If `Ψ (-x) z = centralScalar w • Ψ x z` for all `x` and `z`, then `actF L w M Ψ` satisfies the
same identity. -/
theorem actF_parity (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2)
    (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w • Ψ x z)
    (y : PVec L) (z : ℂ) :
    actF L w M Ψ (-y) z = centralScalar w • actF L w M Ψ y z := by
  rw [actF_def, actF_def, Finset.smul_sum]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
  · intro x _
    rw [hΨ]
    simp only [smul_eq_mul]
    calc
      jj M z ^ w * Ψ x (mob M z) =
          1 * (jj M z ^ w * Ψ x (mob M z)) := by rw [one_mul]
      _ = (centralScalar w * centralScalar w) *
          (jj M z ^ w * Ψ x (mob M z)) := by
            rw [centralScalar_mul_self]
      _ = centralScalar w *
          (jj M z ^ w * (centralScalar w * Ψ x (mob M z))) := by ring

/-- If `Ψ (-x) z = centralScalar w • Ψ x z` for all `x` and `z`, then `algActF L w ξ Ψ` satisfies
the same identity, for every `ξ : HeckeAlg`. -/
theorem algActF_parity (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg)
    (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w • Ψ x z)
    (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ (-y) z = centralScalar w • algActF L w ξ Ψ y z := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    rw [algActF_hk, algActF_hk]
    exact actF_parity L w M Ψ hΨ y z
  | add x y hx hy =>
    rw [algActF_add, algActF_add, hx, hy, smul_add]
  | smul r x hx =>
    rw [algActF_smul, algActF_smul, hx]
    ring

end RamanujanPeterssonNebentypus
