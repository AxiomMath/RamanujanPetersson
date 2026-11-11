module

public import RamanujanPetersson.Gamma0.Modular.Level.Action

/-!
# Matrix identities and stability of `VN`

Identities between `S`, `T`, `T⁻¹` and `U` in `M₂(ℤ)`; for `w` even, elements supported on a
determinant prime to `N`, and `T_m^∞` for `m` prime to `N`, map `VN` into itself; `[sI]` is central
in `ℚ[M₂(ℤ)]`, so its action on `VN` commutes with that of every element.

## Main definitions

* `matTinv`: `T⁻¹ = [[1, -1], [0, 1]]`.

## Main results

* `matS_eq`: `S = T⁻¹ U`.
* `algActN_mem_VN_of_supp`: an element supported on a determinant prime to `N` maps `VN` into `VN`.
* `algActN_heckeInfty_mem_VN`: `T_m^∞` maps `VN` into `VN` for `m` prime to `N`.
* `algActN_comm_pScal`: on `VN`, the actions of `[sI]` and of `ξ` commute.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- `T⁻¹ = [[1, -1], [0, 1]]`. -/
def matTinv : Mat2 := !![1, -1; 0, 1]

/-- `T T⁻¹ = 1`. -/
theorem matT_mul_matTinv : matT * matTinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT, matTinv, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S² = -1`. -/
theorem matS_mul_matS : matS * matS = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S = T⁻¹ U`. -/
theorem matS_eq : matS = matTinv * matU := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matTinv, matU, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S U = T⁻¹ U²`. -/
theorem matS_mul_matU : matS * matU = matTinv * (matU * matU) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matTinv, matU, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S U² = -T⁻¹`. -/
theorem matS_mul_UU : matS * (matU * matU) = -matTinv := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matTinv, matU, Matrix.mul_apply, Fin.sum_univ_two]

/-- `[a] [b] = [ab]`. -/
theorem hk_mul_hk (a b : Mat2) : hk a * hk b = hk (a * b) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) a b).symm

/-- `1 = [1]` in `ℚ[M₂(ℤ)]`. -/
theorem hk_one_eq : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm

/-- `algActN N w (ξ - η) Φ = algActN N w ξ Φ - algActN N w η Φ`. -/
theorem algActN_sub_apply (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) (Φ : FunN N) :
    algActN N w (ξ - η) Φ = algActN N w ξ Φ - algActN N w η Φ := by
  rw [algActN_sub, LinearMap.sub_apply]

/-- `algActN N w (ξ + η) Φ = algActN N w ξ Φ + algActN N w η Φ`. -/
theorem algActN_add_apply (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) (Φ : FunN N) :
    algActN N w (ξ + η) Φ = algActN N w ξ Φ + algActN N w η Φ := by
  rw [algActN_add, LinearMap.add_apply]

/-- The identity matrix acts trivially on `VN`. -/
theorem actN_one_apply (N : ℕ) [NeZero N] (w : ℕ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    actN N w 1 Φ = Φ := by
  rw [← algActN_hk, ← hk_one_eq]; exact algActN_one N w Φ hΦ

/-- If `det M = m` with `m` prime to `N`, then `det M` is a unit mod `N`. -/
theorem det_unit_of_coprime (N : ℕ) (m : ℕ) (hm : m.Coprime N) (M : Mat2) (h : M.det = m) :
    IsUnit ((M.det : ℤ) : ZMod N) := by
  rw [h, Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime m N).mpr hm

/-- For `w` even, an element supported on a determinant `m` prime to `N` maps `VN` into `VN`. -/
theorem algActN_mem_VN_of_supp (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w ξ Φ ∈ VN N w := by
  rw [algActN_eq_sum N w ξ ξ.coeff.support le_rfl, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun M hM => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (actN_mem_VN N w hw M (det_unit_of_coprime N m hm M (hS M hM)) Φ hΦ)

/-- `algActN N w (∑ i ∈ s, f i) = ∑ i ∈ s, algActN N w (f i)`. -/
theorem algActN_sum {ι : Type*} (N : ℕ) [NeZero N] (w : ℕ) (s : Finset ι) (f : ι → HeckeAlg) :
    algActN N w (∑ i ∈ s, f i) = ∑ i ∈ s, algActN N w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algActN_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algActN_add, ih]

/-- For `w` even and `m` prime to `N`, `T_m^∞` maps `VN` into `VN`. -/
theorem algActN_heckeInfty_mem_VN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ)
    (hm : m.Coprime N) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (heckeInfty m) Φ ∈ VN N w := by
  unfold heckeInfty
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [algActN_hk]
  refine actN_mem_VN N w hw _ ?_ Φ hΦ
  rw [Nat.mem_divisors] at ha
  have : (!![(a : ℤ), (b : ℤ); 0, ((m / a : ℕ) : ℤ)] : Mat2).det = (m : ℤ) := by
    rw [Matrix.det_fin_two_of]
    have := Nat.mul_div_cancel' ha.1
    simp only [mul_zero, sub_zero]
    exact_mod_cast this
  exact det_unit_of_coprime N m hm _ this

/-- For `s` prime to `N`, `det (s·I)` is a unit mod `N`. -/
theorem pScal_det_unit (N s : ℕ) (hs : s.Coprime N) : IsUnit (((pScal s).det : ℤ) : ZMod N) :=
  det_unit_of_coprime N (s * s) (Nat.Coprime.mul_left hs hs) _ (by
    simp [pScal, Matrix.det_fin_two_of])

/-- `[sI]` is central in `ℚ[M₂(ℤ)]`. -/
theorem pScal_commute (s : ℕ) (ξ : HeckeAlg) : hk (pScal s) * ξ = ξ * hk (pScal s) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    rw [hk_mul_hk, hk_mul_hk]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx]

/-- On `VN`, the actions of `[sI]` and of any `ξ` commute. -/
theorem algActN_comm_pScal (N : ℕ) [NeZero N] (w : ℕ) (s : ℕ) (ξ : HeckeAlg) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) :
    algActN N w (hk (pScal s)) (algActN N w ξ Φ) = algActN N w ξ (algActN N w (hk (pScal s)) Φ) := by
  rw [← algActN_mul N w ξ _ Φ hΦ, ← algActN_mul N w _ ξ Φ hΦ, pScal_commute]

end RamanujanPeterssonGeneral
