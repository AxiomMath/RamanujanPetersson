module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.Action

/-!
# Functions on primitive vectors invariant under `T` and `-1`

`sigB_bdtr N k` is the shear `y ↦ y · T^k` of `(ZMod N)²`, for `k ∈ ZMod N`. In the space
`FnB_bdtr N` of functions `(ZMod N)² → ℂ`, `KB_bdtr N` is the subspace of functions that vanish off
the primitive vectors (`addOrderOf y = N`) and are invariant under `y ↦ y · T` and `y ↦ -y`.
`projB_bdtr N` averages a function over the `2N` maps `y ↦ ±(y · T^k)` and sets it to `0` off the
primitive vectors; it is a projector onto `KB_bdtr N`.

## Main definitions

* `FnB_bdtr`: the functions `(ZMod N)² → ℂ`.
* `sigB_bdtr`: the shear `y ↦ y · T^k = (y 0, y 1 + k y 0)`.
* `KB_bdtr`: the functions supported on primitive vectors and invariant under `T` and `-1`.
* `projB_bdtr`: the averaging projector onto `KB_bdtr N`.

## Main results

* `KB_sig_bdtr`: a function in `KB_bdtr N` is invariant under every shear `y ↦ y · T^k`.
* `projB_mem_bdtr`: `projB_bdtr N` takes values in `KB_bdtr N`.
* `projB_of_mem_bdtr`: `projB_bdtr N` is the identity on `KB_bdtr N`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- The functions `(ZMod N)² → ℂ`. -/
abbrev FnB_bdtr (N : ℕ) := PVec N → ℂ

/-- The shear `y ↦ y · T^k = (y 0, y 1 + k y 0)` of `(ZMod N)²`, for `k ∈ ZMod N`. -/
def sigB_bdtr (N : ℕ) (k : ZMod N) (y : PVec N) : PVec N := ![y 0, y 1 + k * y 0]

/-- `(y · T^j) · T^k = y · T^(k + j)`. -/
theorem sigB_sigB_bdtr (N : ℕ) (k j : ZMod N) (y : PVec N) :
    sigB_bdtr N k (sigB_bdtr N j y) = sigB_bdtr N (k + j) y := by
  ext i; fin_cases i <;> simp [sigB_bdtr] <;> ring

/-- `y · T^0 = y`. -/
theorem sigB_zero_bdtr (N : ℕ) (y : PVec N) : sigB_bdtr N 0 y = y := by
  ext i; fin_cases i <;> simp [sigB_bdtr]

/-- `(-y) · T^k = -(y · T^k)`. -/
theorem sigB_neg_bdtr (N : ℕ) (k : ZMod N) (y : PVec N) :
    sigB_bdtr N k (-y) = -sigB_bdtr N k y := by
  ext i; fin_cases i <;> simp [sigB_bdtr] <;> ring

/-- The shear `y ↦ y · T^k` as an additive endomorphism of `(ZMod N)²`. -/
def sigB_hom_bdtr (N : ℕ) (k : ZMod N) : PVec N →+ PVec N where
  toFun := sigB_bdtr N k
  map_zero' := by ext i; fin_cases i <;> simp [sigB_bdtr]
  map_add' a b := by ext i; fin_cases i <;> simp [sigB_bdtr] <;> ring

/-- Right multiplication by `T = matT` mod `N` is the shear `sigB_bdtr N 1`. -/
theorem sigB_rowAct_bdtr (N : ℕ) (y : PVec N) : rowAct N y matT = sigB_bdtr N 1 y := by
  ext i; fin_cases i <;> simp [rowAct, matN, matT, sigB_bdtr, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] <;> ring

/-- The shear `y ↦ y · T^k` preserves the additive order of `y`. -/
theorem addOrderOf_sigB_bdtr (N : ℕ) (k : ZMod N) (y : PVec N) :
    addOrderOf (sigB_bdtr N k y) = addOrderOf y := by
  have hinj : Function.Injective (sigB_hom_bdtr N k) := fun a b h => by
    have := congrArg (sigB_bdtr N (-k)) h
    simpa [sigB_hom_bdtr, sigB_sigB_bdtr, sigB_zero_bdtr] using this
  exact addOrderOf_injective (sigB_hom_bdtr N k) hinj y

/-- The functions `c : (ZMod N)² → ℂ` that vanish off the primitive vectors (`addOrderOf y = N`)
and satisfy `c (y · T) = c y` and `c (-y) = c y`. -/
def KB_bdtr (N : ℕ) [NeZero N] : Submodule ℂ (FnB_bdtr N) where
  carrier := {c | (∀ y, addOrderOf y ≠ N → c y = 0) ∧ (∀ y, c (sigB_bdtr N 1 y) = c y) ∧
    ∀ y, c (-y) = c y}
  add_mem' {a b} ha hb := ⟨fun y h => by simp [ha.1 y h, hb.1 y h],
    fun y => by simp [ha.2.1 y, hb.2.1 y], fun y => by simp [ha.2.2 y, hb.2.2 y]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  smul_mem' r {a} ha := ⟨fun y h => by simp [ha.1 y h], fun y => by simp [ha.2.1 y],
    fun y => by simp [ha.2.2 y]⟩

open Classical in
/-- The averaging projector onto `KB_bdtr N`: `c` goes to the function equal to
`(1/2N) ∑_{k ∈ ZMod N} (c (y · T^k) + c (-(y · T^k)))` at primitive `y` and to `0` elsewhere. -/
def projB_bdtr (N : ℕ) [NeZero N] : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N where
  toFun c y := if addOrderOf y = N then
    (1 / (2 * (N : ℂ))) * ∑ k : ZMod N, (c (sigB_bdtr N k y) + c (-sigB_bdtr N k y)) else 0
  map_add' a b := by
    ext y; by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.add_apply, Finset.sum_add_distrib]; ring
    · simp [h]
  map_smul' r a := by
    ext y; by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum,
        ← mul_add]; ring
    · simp [h]

/-- `projB_bdtr N c ∈ KB_bdtr N` for every function `c`. -/
theorem projB_mem_bdtr (N : ℕ) [NeZero N] (c : FnB_bdtr N) : projB_bdtr N c ∈ KB_bdtr N := by
  classical
  refine ⟨fun y h => by simp [projB_bdtr, h], fun y => ?_, fun y => ?_⟩
  · simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, addOrderOf_sigB_bdtr]
    refine if_congr Iff.rfl ?_ rfl
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun k => ?_
    simp [sigB_sigB_bdtr]
  · simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, addOrderOf_neg]
    refine if_congr Iff.rfl ?_ rfl
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [sigB_neg_bdtr, add_comm]

/-- `y · T^n` is the `n`-fold iterate of `y ↦ y · T` applied to `y`. -/
theorem sigB_nat_bdtr (N : ℕ) (n : ℕ) (y : PVec N) :
    sigB_bdtr N (n : ZMod N) y = Nat.rec y (fun _ z => sigB_bdtr N 1 z) n := by
  induction n with
  | zero => simp [sigB_zero_bdtr]
  | succ n ih =>
    simp only [Nat.cast_succ]
    rw [← ih]
    have := sigB_sigB_bdtr N 1 (n : ZMod N) y
    rw [add_comm] at this
    rw [← this]

/-- A function `c ∈ KB_bdtr N` is invariant under every shear: `c (y · T^k) = c y`. -/
theorem KB_sig_bdtr (N : ℕ) [NeZero N] {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) (k : ZMod N)
    (y : PVec N) : c (sigB_bdtr N k y) = c y := by
  have : ∀ n : ℕ, c (sigB_bdtr N (n : ZMod N) y) = c y := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have := sigB_sigB_bdtr N 1 (n : ZMod N) y
      rw [add_comm] at this
      push_cast
      rw [← this, hc.2.1, ih]
  have h := this k.val
  simpa using h

/-- `projB_bdtr N` is the identity on `KB_bdtr N`. -/
theorem projB_of_mem_bdtr (N : ℕ) [NeZero N] {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    projB_bdtr N c = c := by
  classical
  ext y
  by_cases h : addOrderOf y = N
  · simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, h, ite_true]
    simp only [KB_sig_bdtr N hc, hc.2.2, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  · simp [projB_bdtr, h, hc.1 y h]

end RamanujanPeterssonGeneral
