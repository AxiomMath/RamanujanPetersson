module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux5

/-!
# The operator `[sI] T_m^∞` on invariant functions on `(ZMod N)²`

`[sI] T_m^∞` is the sum of `[MabB_bdtr s a b (m/a)]` over `a ∣ m` and `0 ≤ b < m/a`, where
`MabB_bdtr s a b d = [[s a, s b], [0, s d]]`. For upper triangular `M`, `polyActW w M` multiplies a
constant polynomial by `(M 1 1)^w`, so under `iotaB_bdtr N` and `rhoB_bdtr N` the element
`[sI] T_m^∞` acts on `KB_bdtr N` as `fB_bdtr N w s m`, a weighted sum of the push-forwards
`pushB_bdtr N M` along `x ↦ x · M`.

## Main definitions

* `MabB_bdtr`: the matrix `[[s a, s b], [0, s d]]`.
* `pushB_bdtr`: the push-forward `c ↦ (y ↦ ∑_{x · M = y} c x)` of functions on `(ZMod N)²`.
* `fB_bdtr`: `∑_{a ∣ m} ∑_{0 ≤ b < m/a} (s (m/a))^w • pushB_bdtr N (MabB_bdtr s a b (m/a))`.

## Main results

* `pScal_mul_heckeInfty_bdtr`: the expansion of `[sI] T_m^∞` above.
* `rhoB_g_iota_bdtr`: for `c ∈ KB_bdtr N`, applying `[sI] T_m^∞` to `iotaB_bdtr N c` and then
  `rhoB_bdtr N` gives `fB_bdtr N w s m c`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- The matrix `[[s a, s b], [0, s d]]`. -/
def MabB_bdtr (s a b d : ℕ) : Mat2 := !![((s * a : ℕ) : ℤ), ((s * b : ℕ) : ℤ); 0, ((s * d : ℕ) : ℤ)]

/-- `[sI] T_m^∞ = ∑_{a ∣ m} ∑_{0 ≤ b < m/a} [MabB_bdtr s a b (m/a)]` in `ℚ[M₂(ℤ)]`. -/
theorem pScal_mul_heckeInfty_bdtr (s m : ℕ) :
    hk (pScal s) * heckeInfty m =
      ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a), hk (MabB_bdtr s a b (m / a)) := by
  unfold heckeInfty
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hk_mul_hk]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, MabB_bdtr, Matrix.mul_apply, Fin.sum_univ_two]

open Classical in
/-- The push-forward of functions along `x ↦ x · M` (mod `N`):
`(pushB_bdtr N M c) y = ∑_{x · M = y} c x`. -/
def pushB_bdtr (N : ℕ) [NeZero N] (M : Mat2) : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N where
  toFun c y := ∑ x with rowAct N x M = y, c x
  map_add' a b := by ext y; simp [Finset.sum_add_distrib]
  map_smul' r a := by ext y; simp [Finset.mul_sum]

/-- The operator `∑_{a ∣ m} ∑_{0 ≤ b < m/a} (s (m/a))^w • pushB_bdtr N (MabB_bdtr s a b (m/a))` on
functions `(ZMod N)² → ℂ`, by which `[sI] T_m^∞` acts on `KB_bdtr N`. -/
def fB_bdtr (N : ℕ) [NeZero N] (w s m : ℕ) : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N :=
  ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
    (((s * (m / a) : ℕ) : ℂ) ^ w) • pushB_bdtr N (MabB_bdtr s a b (m / a))

/-- For `M 1 0 = 0`, `polyActW w M (C a) = C (a (M 1 1)^w)`. -/
theorem polyActW_C_upper_bdtr (w : ℕ) (M : Mat2) (h : M 1 0 = 0) (a : ℂ) :
    polyActW w M (C a) = C (a * ((M 1 1 : ℤ) : ℂ) ^ w) := by
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single 0]
  · simp [h, mul_comm]
  · intro i _ hi; simp [coeff_C, hi]
  · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos w)) h0

/-- For `M 1 0 = 0` and `c ∈ KB_bdtr N`, the constant term of `polyActW w M (iotaB_bdtr N c x)` is
`(M 1 1)^w c x`. -/
theorem coeff_polyActW_iota_bdtr (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (h : M 1 0 = 0)
    {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) (x : PVec N) :
    (polyActW w M (iotaB_bdtr N c x)).coeff 0 = ((M 1 1 : ℤ) : ℂ) ^ w * c x := by
  classical
  by_cases hx : addOrderOf x = N
  · rw [iotaB_apply_bdtr, ite_eq_left hx, polyActW_C_upper_bdtr w M h, coeff_C_zero, mul_comm]
  · rw [iotaB_apply_bdtr, ite_eq_right hx, hc.1 x hx]; simp

/-- For `M 1 0 = 0` and `c ∈ KB_bdtr N`,
`rhoB_bdtr N (actN N w M (iotaB_bdtr N c)) = (M 1 1)^w • pushB_bdtr N M c`. -/
theorem rhoB_actN_iota_bdtr (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (h : M 1 0 = 0)
    {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    rhoB_bdtr N (actN N w M (iotaB_bdtr N c)) = (((M 1 1 : ℤ) : ℂ) ^ w) • pushB_bdtr N M c := by
  classical
  ext y
  rw [rhoB_apply_bdtr, actN_apply, finset_sum_coeff]
  simp only [coeff_polyActW_iota_bdtr N w M h hc, pushB_bdtr, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- For `c ∈ KB_bdtr N`, applying `[sI] T_m^∞` to `iotaB_bdtr N c` and then `rhoB_bdtr N` gives
`fB_bdtr N w s m c`. -/
theorem rhoB_g_iota_bdtr (N : ℕ) [NeZero N] (w s m : ℕ) {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    rhoB_bdtr N (algActN N w (hk (pScal s) * heckeInfty m) (iotaB_bdtr N c)) = fB_bdtr N w s m c := by
  rw [pScal_mul_heckeInfty_bdtr, algActN_sum, LinearMap.sum_apply, map_sum, fB_bdtr,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [algActN_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [algActN_hk, rhoB_actN_iota_bdtr N w _ (by simp [MabB_bdtr]) hc]
  have : (MabB_bdtr s a b (m / a)) 1 1 = ((s * (m / a) : ℕ) : ℤ) := rfl
  rw [this, Int.cast_natCast]; rfl

end RamanujanPeterssonGeneral
