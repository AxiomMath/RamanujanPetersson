module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.FamInv
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.PolyCompat

/-!
# Identities for the actions on polynomial and function families

Elementary facts about the actions `polyActW`, `actN` and `actF`: the identity matrix acts
trivially on polynomials of degree `≤ w`, `actF` is additive, invariance under `σ` passes to the
powers of `σ`, a `T`-invariant family is `N`-periodic, and an `N`-periodic polynomial is constant.

## Main results

* `polyActW_one_an3`: `polyActW w 1 P = P` for `P` of degree `≤ w`.
* `algActN_S_an3`: `algActN N w (hk matS - 1) Q = actN N w matS Q - Q`.
* `periodic_of_famInv_T_an3`: a `T`-invariant family is `N`-periodic.
* `const_of_periodic_an3`: an `N`-periodic polynomial is constant.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset
open scoped MatrixGroups

/-- The identity matrix acts trivially on polynomials of degree `≤ w`: `polyActW w 1 P = P` for
`P ∈ degreeLT ℂ (w + 1)`. -/
theorem polyActW_one_an3 (w : ℕ) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w 1 P = P := by
  have hdeg : P.natDegree < w + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · exact (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp hP)
  have e : (polyActW w 1 P) = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C ((1 : Mat2) 0 0 : ℂ) * X + C ((1 : Mat2) 0 1 : ℂ)) ^ i *
      (C ((1 : Mat2) 1 0 : ℂ) * X + C ((1 : Mat2) 1 1 : ℂ)) ^ (w - i) := rfl
  rw [e]
  conv_rhs => rw [Polynomial.as_sum_range' P (w + 1) hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← Polynomial.C_mul_X_pow_eq_monomial]

/-- If every `Q v` has degree `≤ w`, then `algActN N w (hk matS - 1) Q = actN N w matS Q - Q`. -/
theorem algActN_S_an3 (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : ∀ v, Q v ∈ degreeLT ℂ (w + 1)) :
    algActN N w (hk matS - 1) Q = actN N w matS Q - Q := by
  have hne : matS ≠ (1 : Mat2) := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [matS] at this
  have hsupp : (hk matS - 1 : HeckeAlg).coeff.support ⊆ {matS, 1} := by
    intro M hM
    by_contra hM'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hM'
    apply Finsupp.mem_support_iff.mp hM
    simp [hk, MonoidAlgebra.of_apply, hM'.1, hM'.2, MonoidAlgebra.one_def]
  have e : algActN N w (hk matS - 1) =
      ∑ M ∈ ({matS, 1} : Finset Mat2), ((hk matS - 1 : HeckeAlg).coeff M : ℂ) • actN N w M := by
    unfold algActN
    refine Finset.sum_subset hsupp fun M _ hM => ?_
    rw [Finsupp.notMem_support_iff.mp hM]; simp
  rw [e, Finset.sum_pair hne]
  have c1 : ((hk matS - 1 : HeckeAlg).coeff matS : ℂ) = 1 := by
    simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.one_def, hne]
  have c2 : ((hk matS - 1 : HeckeAlg).coeff 1 : ℂ) = -1 := by
    simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.one_def, hne.symm]
  rw [c1, c2]
  funext y
  have h1 : actN N w 1 Q y = Q y := by
    have hf : (Finset.univ.filter fun x : PVec N => rowAct N x 1 = y) = {y} := by
      ext x; simp [rowAct_one_an3]
    show ∑ x ∈ (Finset.univ.filter fun x : PVec N => rowAct N x 1 = y), polyActW w 1 (Q x) = Q y
    rw [hf, Finset.sum_singleton, polyActW_one_an3 w (hQ y)]
  simp [h1, sub_eq_add_neg]

/-- `actF N w M` is additive: `(Φ + Ψ)|M = Φ|M + Ψ|M` at every `y` and `z`. -/
theorem actF_add_an3 (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Φ Ψ : PVec N → ℂ → ℂ) (y : PVec N)
    (z : ℂ) : actF N w M (fun x z => Φ x z + Ψ x z) y z = actF N w M Φ y z + actF N w M Ψ y z := by
  unfold actF
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- If `Φ` is invariant under `σ` (`FamInvAn3`), it is invariant under every power `σ ^ n`. -/
theorem FamInvAn3.pow_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ} {σ : SL(2,ℤ)}
    (h : FamInvAn3 N w Φ σ) (n : ℕ) : FamInvAn3 N w Φ (σ ^ n) := by
  induction n with
  | zero => intro y hy z hz; simpa using actF_one_an3 N w Φ y z
  | succ n ih => rw [pow_succ]; exact ih.mul_an3 h

/-- If `Φ` is invariant under `T` (`FamInvAn3`), then `Φ y (z + N) = Φ y z` for every primitive `y`
and every `z` in the upper half plane. -/
theorem periodic_of_famInv_T_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (h : FamInvAn3 N w Φ ModularGroup.T) {y : PVec N} (hy : IsPrimAn3 N y) {z : ℂ} (hz : 0 < z.im) :
    Φ y (z + N) = Φ y z := by
  have h1 := (h.pow_an3 N) y hy z hz
  have hT : (((ModularGroup.T ^ N : SL(2,ℤ))) : Mat2) = !![1, (N : ℤ); 0, 1] := by
    have := ModularGroup.coe_T_zpow (N : ℤ)
    simpa using this
  have hrow : rowAct N y (((ModularGroup.T ^ N : SL(2,ℤ))) : Mat2) = y := by
    rw [hT]
    funext i
    fin_cases i <;> simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h2 := actF_fiber_an3 N w (ModularGroup.T ^ N) Φ y z
  rw [hrow] at h2
  rw [h2] at h1
  rw [hT] at h1
  simpa [jj, mob] using h1

/-- For `N > 0`, a polynomial `P` with `P(z + N) = P(z)` for every `z` in the upper half plane is
constant. -/
theorem const_of_periodic_an3 (P : ℂ[X]) (N : ℕ) (hN : 0 < N)
    (h : ∀ z : ℂ, 0 < z.im → P.eval (z + N) = P.eval z) : ∃ c, P = C c := by
  refine ⟨P.eval Complex.I, ?_⟩
  have key : ∀ n : ℕ, P.eval (Complex.I + (n * N : ℕ)) = P.eval Complex.I := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have him : 0 < (Complex.I + ((n * N : ℕ) : ℂ)).im := by simp
      have := h _ him
      rw [← ih, ← this]
      congr 1
      push_cast
      ring
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Complex.I + ((n * N : ℕ) : ℂ))
  · intro a b hab
    have := add_left_cancel hab
    have h2 : a * N = b * N := by exact_mod_cast this
    exact Nat.eq_of_mul_eq_mul_right hN h2
  · intro n
    have := key n
    simpa using this

end RamanujanPeterssonGeneral
