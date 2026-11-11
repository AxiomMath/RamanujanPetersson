module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs

/-!
# Multiplicativity of the action `actF`

Reduction mod `N` of integer matrices is multiplicative, so `x ↦ x · M` (mod `N`) is a right action
of `M₂(ℤ)` on `PVec N`, and `actF N w` is a right action of the integer matrices of positive
determinant, pointwise on the upper half plane. A matrix of determinant `1` preserves the additive
order of a vector of `PVec N`.

## Main results

* `rowAct_mul_an3`: `(x · M) · M' = x · (M * M')` (mod `N`).
* `mob_mul_an3`: `mob (M * M') z = mob M (mob M' z)` where the denominators do not vanish.
* `actF_mul_an3`: `actF N w (M * M') Ψ = actF N w M' (actF N w M Ψ)` on the upper half plane, for
  `det M > 0` and `det M' > 0`.
* `addOrderOf_rowAct_an3`: for `det M = 1`, `addOrderOf (x · M) = addOrderOf x`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- Reduction mod `N` of integer matrices is multiplicative:
`matN N (M * M') = matN N M * matN N M'`. -/
theorem matN_mul_an3 (N : ℕ) (M M' : Mat2) : matN N (M * M') = matN N M * matN N M' := by
  unfold matN
  exact (Int.castRingHom (ZMod N)).mapMatrix.map_mul M M'

/-- `(x · M) · M' = x · (M * M')` (mod `N`). -/
theorem rowAct_mul_an3 (N : ℕ) (x : PVec N) (M M' : Mat2) :
    rowAct N (rowAct N x M) M' = rowAct N x (M * M') := by
  unfold rowAct
  rw [matN_mul_an3, Matrix.vecMul_vecMul]

/-- `mob (M * M') z = mob M (mob M' z)` when `jj M' z ≠ 0` and `jj M (mob M' z) ≠ 0`. -/
theorem mob_mul_an3 {M M' : Mat2} {z : ℂ} (hM' : jj M' z ≠ 0) (hM : jj M (mob M' z) ≠ 0) :
    mob (M * M') z = mob M (mob M' z) := by
  have hj := jj_mul M M' z hM'
  have e : mob M' z = ((M' 0 0 : ℂ) * z + M' 0 1) / jj M' z := rfl
  rw [← e] at hj
  have : ((M * M') 0 0 : ℂ) * z + ((M * M') 0 1 : ℂ) =
      ((M 0 0 : ℂ) * mob M' z + M 0 1) * jj M' z := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, e]
    unfold jj at hM' ⊢
    field_simp
    ring
  show (((M * M') 0 0 : ℂ) * z + ((M * M') 0 1 : ℂ)) / jj (M * M') z =
    ((M 0 0 : ℂ) * mob M' z + M 0 1) / jj M (mob M' z)
  rw [hj, this]
  exact mul_div_mul_right _ _ hM'

/-- `actF` is a right action: for `det M > 0`, `det M' > 0` and `0 < z.im`,
`actF N w (M * M') Ψ y z = actF N w M' (actF N w M Ψ) y z`. -/
theorem actF_mul_an3 (N : ℕ) [NeZero N] (w : ℕ) {M M' : Mat2} (hM : 0 < M.det) (hM' : 0 < M'.det)
    (Ψ : PVec N → ℂ → ℂ) (y : PVec N) {z : ℂ} (hz : 0 < z.im) :
    actF N w (M * M') Ψ y z = actF N w M' (actF N w M Ψ) y z := by
  classical
  have hA : jj M' z ≠ 0 := jj_ne_zero hM' hz
  have hz' : 0 < (mob M' z).im := mob_im hM' hz
  have hB : jj M (mob M' z) ≠ 0 := jj_ne_zero hM hz'
  have hs : (Finset.univ.filter fun x : PVec N => rowAct N x (M * M') = y) =
      Finset.univ.filter fun x : PVec N => rowAct N (rowAct N x M) M' = y := by
    ext x; simp [rowAct_mul_an3]
  unfold actF
  rw [hs]
  have hterm : ∀ x : PVec N, jj (M * M') z ^ w * Ψ x (mob (M * M') z) =
      jj M' z ^ w * (jj M (mob M' z) ^ w * Ψ x (mob M (mob M' z))) := by
    intro x
    rw [jj_mul M M' z hA, mob_mul_an3 hA hB]
    have : mob M' z = ((M' 0 0 : ℂ) * z + M' 0 1) / jj M' z := rfl
    rw [← this, mul_pow]
    ring
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  have key := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun x : PVec N =>
      rowAct N (rowAct N x M) M' = y) (t := Finset.univ.filter fun u : PVec N => rowAct N u M' = y)
      (g := fun x => rowAct N x M)
      (f := fun x => jj M' z ^ w * (jj M (mob M' z) ^ w * Ψ x (mob M (mob M' z))))
      (fun x hx => by simpa using hx)
  rw [← key]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr ?_ fun x _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨by rw [h]; exact hu, h⟩

/-- `x · 1 = x` (mod `N`). -/
theorem rowAct_one_an3 (N : ℕ) (x : PVec N) : rowAct N x 1 = x := by
  unfold rowAct matN
  simp

/-- For `det M = 1`, `(x · M) · adj M = x` (mod `N`). -/
theorem rowAct_adjugate_an3 (N : ℕ) (x : PVec N) {M : Mat2} (hM : M.det = 1) :
    rowAct N (rowAct N x M) M.adjugate = x := by
  rw [rowAct_mul_an3, Matrix.mul_adjugate, hM, one_smul]
  exact rowAct_one_an3 N x

/-- For `det M = 1`, `x ↦ x · M` (mod `N`) preserves additive order:
`addOrderOf (x · M) = addOrderOf x`. -/
theorem addOrderOf_rowAct_an3 (N : ℕ) (x : PVec N) {M : Mat2} (hM : M.det = 1) :
    addOrderOf (rowAct N x M) = addOrderOf x := by
  let φ : PVec N →+ PVec N :=
    { toFun := fun x => rowAct N x M
      map_zero' := by simp [rowAct]
      map_add' := fun a b => by simp [rowAct, Matrix.add_vecMul] }
  have hinj : Function.Injective φ := fun a b h => by
    have e : ∀ v, rowAct N (φ v) M.adjugate = v := fun v => rowAct_adjugate_an3 N v hM
    calc a = rowAct N (φ a) M.adjugate := (e a).symm
      _ = rowAct N (φ b) M.adjugate := by rw [h]
      _ = b := e b
  exact addOrderOf_injective φ hinj x

end RamanujanPeterssonGeneral
