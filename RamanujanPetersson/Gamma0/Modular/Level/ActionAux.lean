module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Modular.ES.ActionHom

/-!
# The weight-`(-w)` action on polynomials and the action on row vectors mod `N`

For `M = [[a, b], [c, d]]`, `polyActW w M` is the homogenisation map
`RamanujanPetersson.hom w (aX + b) (cX + d)`, `P ↦ ∑_{j ≤ w} pⱼ (aX + b)ʲ (cX + d)^(w-j)`. The map
`polyActW w` reverses products of matrices and takes values in `ℂ[X]_{≤ w}`, on which the identity
matrix acts trivially; for even `w`, `-M` acts as `M`. Reduction of matrices mod `N` is
multiplicative, and `x ↦ x · M` (mod `N`) is a right action of `M₂(ℤ)` on `(ZMod N)²`.

## Main results

* `polyActW_eq_hom`: `polyActW w M = hom w (aX + b) (cX + d)`.
* `polyActW_mul`: `polyActW w (M * M') = polyActW w M' ∘ polyActW w M`.
* `polyActW_mem`, `polyActW_one`: `polyActW w M` takes values in `ℂ[X]_{≤ w}`, and `polyActW w 1`
  is the identity on `ℂ[X]_{≤ w}`.
* `polyActW_neg`: for even `w`, `polyActW w (-M) = polyActW w M`.
* `rowAct_mul`, `rowAct_one`: `x · (M M') = (x · M) · M'` and `x · 1 = x` (mod `N`).
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `M = [[a, b], [c, d]]`, `polyActW w M P = hom w (aX + b) (cX + d) P`, where
`hom w s t P = ∑_{j ≤ w} pⱼ sʲ t^(w-j)`. -/
theorem polyActW_eq_hom (w : ℕ) (M : Mat2) (P : ℂ[X]) :
    polyActW w M P =
      hom w (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) P := by
  simp only [polyActW, hom_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For `M = [[a, b], [c, d]]`, `hom w s t (polyActW w M P) = hom w (a s + b t) (c s + d t) P`. -/
theorem hom_polyActW (w : ℕ) (M : Mat2) (s t P : ℂ[X]) :
    hom w s t (polyActW w M P) =
      hom w (C (M 0 0 : ℂ) * s + C (M 0 1 : ℂ) * t) (C (M 1 0 : ℂ) * s + C (M 1 1 : ℂ) * t) P := by
  have hlin : ∀ a b : ℂ, hom 1 s t (C a * X + C b) = C a * s + C b * t := by
    intro a b
    simp [hom_apply, Finset.sum_range_succ, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    ring
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  rw [polyActW_eq_hom w M P]
  conv_rhs => rw [hom_apply w _ _ P]
  conv_lhs => rw [hom_apply w _ _ P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [hom_C_mul]
  have hm := hom_mul i (w - i) s t ((C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    ((C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)]))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)]))
  rw [Nat.add_sub_cancel' (by omega)] at hm
  rw [hm, hom_pow _ _ _ (hdeg _ _), hom_pow _ _ _ (hdeg _ _), hlin, hlin]

/-- `polyActW w` reverses products: `polyActW w (M * N) P = polyActW w N (polyActW w M P)`. -/
theorem polyActW_mul (w : ℕ) (M N : Mat2) (P : ℂ[X]) :
    polyActW w (M * N) P = polyActW w N (polyActW w M P) := by
  rw [polyActW_eq_hom w N, hom_polyActW, polyActW_eq_hom w (M * N)]
  congr 1 <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `polyActW w M P` has degree `≤ w`: it lies in `degreeLT ℂ (w + 1)`. -/
theorem polyActW_mem (w : ℕ) (M : Mat2) (P : ℂ[X]) : polyActW w M P ∈ degreeLT ℂ (w + 1) := by
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  rw [polyActW_eq_hom, hom_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := w) ?_) (by exact_mod_cast Nat.lt_succ_self w)
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_pow_le (p := C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (n := i)
  have h2 := natDegree_pow_le (p := C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) (n := w - i)
  have h3 := hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)
  have h4 := hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)
  have h5 := natDegree_mul_le (p := (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    (q := (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i))
  have h6 : (C (P.coeff i)).natDegree = 0 := natDegree_C _
  have : i * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)).natDegree ≤ i := by nlinarith
  have : (w - i) * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)).natDegree ≤ w - i := by nlinarith
  omega

/-- The identity matrix fixes every polynomial of degree `≤ w`. -/
theorem polyActW_one (w : ℕ) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w 1 P = P := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  have hd : P.natDegree < w + 1 := by
    rw [mem_degreeLT] at hP
    exact (natDegree_lt_iff_degree_lt hP0).mpr hP
  conv_rhs => rw [as_sum_range' P (w + 1) hd]
  simp [polyActW, ← C_mul_X_pow_eq_monomial]

/-- For even `w`, `polyActW w (-M) = polyActW w M`. -/
theorem polyActW_neg (w : ℕ) (hw : Even w) (M : Mat2) : polyActW w (-M) = polyActW w M := by
  refine LinearMap.ext fun P => ?_
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have e1 : C (((-M) 0 0 : ℤ) : ℂ) * X + C (((-M) 0 1 : ℤ) : ℂ) =
      -(C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) := by simp; ring
  have e2 : C (((-M) 1 0 : ℤ) : ℂ) * X + C (((-M) 1 1 : ℤ) : ℂ) =
      -(C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) := by simp; ring
  rw [e1, e2, neg_pow, neg_pow _ (w - i)]
  have h10 : (-1 : ℂ[X]) ^ i * (-1) ^ (w - i) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]; exact hw.neg_one_pow
  calc _ = C (P.coeff i) * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i *
        (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i) * ((-1 : ℂ[X]) ^ i * (-1) ^ (w - i)) := by ring
    _ = _ := by rw [h10, mul_one]

/-- Reduction mod `N` is multiplicative: `matN N (M * M') = matN N M * matN N M'`. -/
theorem matN_mul (N : ℕ) (M M' : Mat2) : matN N (M * M') = matN N M * matN N M' := by
  unfold matN
  exact Matrix.map_mul (f := Int.castRingHom (ZMod N))

/-- `matN N 1 = 1`. -/
theorem matN_one (N : ℕ) : matN N 1 = 1 := by
  unfold matN
  exact Matrix.map_one (Int.castRingHom (ZMod N)) (map_zero _) (map_one _)

/-- `matN N (-M) = -matN N M`. -/
theorem matN_neg (N : ℕ) (M : Mat2) : matN N (-M) = -matN N M := by
  ext i j; simp [matN]

/-- `rowAct N x (M * M') = rowAct N (rowAct N x M) M'`. -/
theorem rowAct_mul (N : ℕ) (x : PVec N) (M M' : Mat2) :
    rowAct N x (M * M') = rowAct N (rowAct N x M) M' := by
  simp [rowAct, matN_mul, Matrix.vecMul_vecMul]

/-- `rowAct N x 1 = x`. -/
theorem rowAct_one (N : ℕ) (x : PVec N) : rowAct N x 1 = x := by
  simp [rowAct, matN_one]

/-- `rowAct N x (-M) = -rowAct N x M`. -/
theorem rowAct_neg_mat (N : ℕ) (x : PVec N) (M : Mat2) : rowAct N x (-M) = -rowAct N x M := by
  simp [rowAct, matN_neg, Matrix.vecMul_neg]

/-- `rowAct N (-x) M = -rowAct N x M`. -/
theorem rowAct_neg_vec (N : ℕ) (x : PVec N) (M : Mat2) : rowAct N (-x) M = -rowAct N x M := by
  simp [rowAct, Matrix.neg_vecMul]

end RamanujanPeterssonGeneral
