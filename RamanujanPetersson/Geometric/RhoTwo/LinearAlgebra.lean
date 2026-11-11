module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Characteristic polynomials of powers

Over a field, `charpoly (A ^ m)` is determined by `charpoly A`: over an algebraic closure,
`χ_{A^m}(c) = ±∏_{r^m = c} χ_A(r)`. Hence a matrix and an endomorphism with the same characteristic
polynomial have powers with the same characteristic polynomial.

## Main results

* `eval_charpoly_pow`: `χ_{A^m}(c) = ±∏_{r^m = c} χ_A(r)` over an algebraically closed field.
* `charpoly_pow_eq_of_charpoly_eq`: `charpoly A = charpoly f` implies
  `charpoly (A ^ m) = charpoly (f ^ m)`.
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial Matrix in
/-- Over an algebraically closed field, `χ_{A^m}(c)` is `±∏_{r^m = c} χ_A(r)`. -/
theorem eval_charpoly_pow {K : Type*} [Field K] [IsAlgClosed K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) {m : ℕ} (hm : 0 < m) (c : K) :
    (A ^ m).charpoly.eval c = ((-1 : K) ^ (m + 1)) ^ Fintype.card ι *
      (((X ^ m - C c : K[X]).roots).map (fun r => A.charpoly.eval r)).prod := by
  have hmon : (X ^ m - C c : K[X]).Monic := monic_X_pow_sub_C _ hm.ne'
  set P : K[X] := X ^ m - C c with hP
  have hprod : P = (P.roots.map fun x => X - C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hmon
  have hcard : Multiset.card P.roots = m := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots, hP, natDegree_X_pow_sub_C]
  have hpoly : (C c - X ^ m : K[X]) =
      C ((-1 : K) ^ (m + 1)) * (P.roots.map fun r => C r - X).prod := by
    have h1 : (P.roots.map fun r => C r - X) = (P.roots.map fun r => X - C r).map Neg.neg := by
      rw [Multiset.map_map]; congr 1; funext r; simp
    rw [h1, Multiset.prod_map_neg, ← hprod, Multiset.card_map, hcard]
    have e : C ((-1 : K) ^ (m + 1)) = (-1 : K[X]) ^ (m + 1) := by simp
    have e1 : (-1 : K[X]) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    rw [e]
    calc C c - X ^ m = -P := by rw [hP]; ring
      _ = -(((-1 : K[X]) ^ m * (-1) ^ m) * P) := by rw [e1, one_mul]
      _ = _ := by ring
  have hdetprod : ∀ t : Multiset K,
      ((aeval A) (t.map fun r => (C r - X : K[X])).prod).det =
        (t.map fun r => (algebraMap K (Matrix ι ι K) r - A).det).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, ih]
  have hmat := congrArg (aeval A) hpoly
  simp only [map_sub, aeval_C, aeval_X_pow, map_mul] at hmat
  rw [eval_charpoly]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, hdetprod] at hdet
  simp only [Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal, Finset.prod_const,
    Finset.card_univ, Pi.algebraMap_apply] at hdet
  simp only [Matrix.eval_charpoly, Matrix.scalar_apply]
  exact hdet

open Polynomial Matrix in
/-- Square matrices `A`, `B` over a field with the same characteristic polynomial have
`charpoly (A ^ m) = charpoly (B ^ m)`. -/
theorem charpoly_pow_eq_of_matrix {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι K) (B : Matrix κ κ K)
    (h : A.charpoly = B.charpoly) (m : ℕ) : (A ^ m).charpoly = (B ^ m).charpoly := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    rw [← charpoly_natDegree_eq_dim A, ← charpoly_natDegree_eq_dim B, h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [charpoly_one, hcard]
  · let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    apply Polynomial.map_injective φ φ.injective
    have hA : (A ^ m).map φ = (A.map φ) ^ m := map_pow φ.mapMatrix A m
    have hB : (B ^ m).map φ = (B.map φ) ^ m := map_pow φ.mapMatrix B m
    rw [← charpoly_map, ← charpoly_map, hA, hB]
    apply Polynomial.funext
    intro c
    rw [eval_charpoly_pow (A.map φ) hm c, eval_charpoly_pow (B.map φ) hm c, hcard,
      charpoly_map, charpoly_map, h]

/-- If a square matrix `A` and an endomorphism `f` of a finite-dimensional vector space have the
same characteristic polynomial, then `charpoly (A ^ m) = charpoly (f ^ m)`. -/
theorem charpoly_pow_eq_of_charpoly_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (f : Module.End K V)
    (h : A.charpoly = f.charpoly) (m : ℕ) : (A ^ m).charpoly = (f ^ m).charpoly := by
  classical
  let b := Module.Free.chooseBasis K V
  have e1 : (LinearMap.toMatrix b b f).charpoly = f.charpoly := LinearMap.charpoly_toMatrix f b
  have e2 : (LinearMap.toMatrix b b (f ^ m)).charpoly = (f ^ m).charpoly :=
    LinearMap.charpoly_toMatrix (f ^ m) b
  have e3 : LinearMap.toMatrix b b (f ^ m) = (LinearMap.toMatrix b b f) ^ m :=
    map_pow (LinearMap.toMatrixAlgEquiv b) f m
  rw [← e2, e3]
  exact charpoly_pow_eq_of_matrix A _ (h.trans e1.symm) m

end RamanujanPetersson
