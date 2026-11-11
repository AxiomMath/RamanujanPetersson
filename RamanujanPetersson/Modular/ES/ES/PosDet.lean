module

public import RamanujanPetersson.Modular.ES.ES.FunActPoly

/-!
# Algebra elements supported on matrices of positive determinant

The elements of `ℚ[M₂(ℤ)]` supported on matrices of positive determinant are closed under addition,
subtraction and finite sums, and include `1`, `[M]` for `det M > 0`, and `T_n^∞`. For such `ξ` and
`z ∈ ℍ`, every `N` in the support of `ξ` has `cz + d ≠ 0` and `Nz ∈ ℍ`. Two polynomials agreeing on
`ℍ` are equal.

## Main definitions

* `PosDet`: every matrix in the support of `ξ` has positive determinant.

## Main results

* `eq_of_eval_eq_on_upper`: polynomials agreeing on `ℍ` are equal.
* `heckeInfty_posDet`: `T_n^∞` is supported on matrices of positive determinant.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- Every matrix in the support of `ξ` has positive determinant. -/
def PosDet (ξ : HeckeAlg) : Prop := ∀ N ∈ ξ.coeff.support, 0 < N.det

/-- `PosDet` is closed under addition. -/
theorem PosDet.add {ξ η : HeckeAlg} (hξ : PosDet ξ) (hη : PosDet η) : PosDet (ξ + η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_add] at hN
  rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
  · exact hξ N h
  · exact hη N h

/-- `PosDet` is closed under subtraction. -/
theorem PosDet.sub {ξ η : HeckeAlg} (hξ : PosDet ξ) (hη : PosDet η) : PosDet (ξ - η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_sub] at hN
  rcases Finset.mem_union.mp (Finsupp.support_sub hN) with h | h
  · exact hξ N h
  · exact hη N h

/-- `[M]` satisfies `PosDet` when `det M > 0`. -/
theorem PosDet.hk {M : Mat2} (hM : 0 < M.det) : PosDet (hk M) := by
  intro N hN
  have : N = M := by
    simpa [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.support_single] using hN
  rw [this]; exact hM

/-- `1` satisfies `PosDet`. -/
theorem PosDet.one : PosDet 1 := by
  have : (1 : HeckeAlg) = RamanujanPetersson.hk 1 := rfl
  rw [this]; exact PosDet.hk (M := 1) (by simp)

/-- `PosDet` is closed under finite sums. -/
theorem PosDet.sum {ι : Type*} (s : Finset ι) {g : ι → HeckeAlg} (h : ∀ i ∈ s, PosDet (g i)) :
    PosDet (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro N hN; simp at hN
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An element supported on matrices of determinant `n ≥ 1` satisfies `PosDet`. -/
theorem PosDet.of_supportedDet {n : ℕ} (hn : 1 ≤ n) {ξ : HeckeAlg} (h : SupportedDet n ξ) :
    PosDet ξ := by
  intro N hN
  rw [h N hN]; exact_mod_cast hn

/-- If `PosDet ξ` and `Im z > 0`, then `cz + d ≠ 0` for every matrix in the support of `ξ`. -/
theorem PosDet.jj {ξ : HeckeAlg} (h : PosDet ξ) {z : ℂ} (hz : 0 < z.im) :
    ∀ N ∈ ξ.coeff.support, jj N z ≠ 0 := fun N hN => jj_ne_zero (h N hN) hz

/-- If `PosDet ξ` and `Im z > 0`, then `Im(Nz) > 0` for every `N` in the support of `ξ`. -/
theorem PosDet.mob {ξ : HeckeAlg} (h : PosDet ξ) {z : ℂ} (hz : 0 < z.im) :
    ∀ N ∈ ξ.coeff.support, 0 < (mob N z).im := fun N hN => mob_im (h N hN) hz

/-- Two complex polynomials that agree on `ℍ` are equal. -/
theorem eq_of_eval_eq_on_upper {P Q : ℂ[X]} (h : ∀ z : ℂ, 0 < z.im → P.eval z = Q.eval z) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) * Complex.I)
    (fun a b hab => ?_) (fun n => h _ ?_)
  · have := congrArg Complex.im hab
    simpa using this
  · simp only [Complex.mul_im, Complex.natCast_re, Complex.I_im, Complex.I_re, Complex.natCast_im]
    positivity

/-- `T_n^∞` is supported on matrices of positive determinant for `n ≥ 1`. -/
theorem heckeInfty_posDet (n : ℕ) (hn : 1 ≤ n) : PosDet (heckeInfty n) := by
  unfold heckeInfty
  refine PosDet.sum _ fun a ha => PosDet.sum _ fun b _ => PosDet.hk ?_
  have ha' : 0 < a := Nat.pos_of_mem_divisors ha
  have hd : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha)) ha'
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  simp only [Int.natCast_ediv, mul_zero, sub_zero, gt_iff_lt]
  exact_mod_cast Nat.mul_pos ha' hd

end RamanujanPetersson
