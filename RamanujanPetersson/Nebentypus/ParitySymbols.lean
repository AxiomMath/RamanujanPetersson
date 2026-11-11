module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs

/-!
# Period polynomials of level `Γ₁(N)` with central sign `(-1)^w`

For weight `k = w + 2`, the matrix `-1` acts on polynomials of degree at most `w` by `(-1)^w`, so
the family of period polynomials attached to a cusp form for `Γ₁(N)` satisfies
`Φ(-v) = (-1)^w Φ(v)`. This file defines the spaces `VN`, `WN`, `IndT`, `CN`, `CNW` and `VMod` of
`RamanujanPeterssonGeneral` with the condition `Φ(-v) = Φ(v)` replaced by `Φ(-v) = (-1)^w Φ(v)`;
for even `w` they are the same spaces.

## Main definitions

* `centralScalar w = (-1)^w`: the scalar by which `-1` acts on polynomials of degree at most `w`.
* `VNParity N w`: the families `Φ : PVec N → ℂ[X]` with values of degree at most `w`, supported on
  the primitive vectors, with `Φ(-v) = (-1)^w Φ(v)`.
* `WNParity N w`: the elements of `VNParity N w` killed by `1 + S` and by `1 + U + U²`.
* `IndTParity N w`: the `T`-invariant elements of `VNParity N w`.
* `CNParity N w`: the image of `IndTParity N w` under `S - 1`; `CNWParity N w`: the elements of
  `WNParity N w` lying in it.
* `VModParity N w`: the quotient `WNParity N w ⧸ CNWParity N w`.

## Main results

* `VNParity_eq_VN`, `WNParity_eq_WN`, `IndTParity_eq_IndT`, `CNParity_eq_CN`: for even `w` these
  spaces are `VN N w`, `WN N w`, `IndT N w` and `CN N w`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial
open RamanujanPeterssonGeneral

/-- `centralScalar w = (-1)^w`, the scalar by which the matrix `-1` acts on polynomials of degree
at most `w` under `polyActW w`. -/
def centralScalar (w : ℕ) : ℂ := (-1 : ℂ) ^ w

/-- `centralScalar w = 1` for even `w`. -/
@[simp]
theorem centralScalar_even {w : ℕ} (hw : Even w) :
    centralScalar w = 1 := by
  exact hw.neg_one_pow

/-- `centralScalar w * centralScalar w = 1`. -/
@[simp]
theorem centralScalar_mul_self (w : ℕ) :
    centralScalar w * centralScalar w = 1 := by
  simp only [centralScalar, ← pow_add, ← two_mul]
  exact (even_two_mul w).neg_one_pow

/-- The families `Φ : PVec N → ℂ[X]` whose values have degree at most `w`, that vanish at every `v`
with `addOrderOf v ≠ N`, and that satisfy `Φ (-v) = centralScalar w • Φ v`. -/
def VNParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FunN N) where
  carrier := {Φ | ∀ v,
    Φ v ∈ degreeLT ℂ (w + 1) ∧
      (addOrderOf v ≠ N → Φ v = 0) ∧
      Φ (-v) = centralScalar w • Φ v}
  add_mem' {Φ Ψ} hΦ hΨ v :=
    ⟨add_mem (hΦ v).1 (hΨ v).1,
      fun h => by simp [(hΦ v).2.1 h, (hΨ v).2.1 h],
      by simp only [Pi.add_apply, (hΦ v).2.2, (hΨ v).2.2, smul_add]⟩
  zero_mem' v := ⟨zero_mem _, fun _ => rfl, by simp⟩
  smul_mem' c {Φ} hΦ v :=
    ⟨Submodule.smul_mem _ c (hΦ v).1,
      fun h => by simp [(hΦ v).2.1 h],
      by
        simp only [Pi.smul_apply, (hΦ v).2.2, smul_smul]
        rw [mul_comm]⟩

/-- Membership in `VNParity N w`: the three conditions defining it, at every `v`. -/
theorem mem_VNParity_iff {N : ℕ} [NeZero N] {w : ℕ} {Φ : FunN N} :
    Φ ∈ VNParity N w ↔
      ∀ v, Φ v ∈ degreeLT ℂ (w + 1) ∧
        (addOrderOf v ≠ N → Φ v = 0) ∧
        Φ (-v) = centralScalar w • Φ v :=
  Iff.rfl

/-- The period polynomials of level `Γ₁(N)` with central sign `centralScalar w`: the elements of
`VNParity N w` killed by `1 + S` and by `1 + U + U²`. -/
def WNParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FunN N) :=
  VNParity N w ⊓ LinearMap.ker (algActN N w (1 + hk matS)) ⊓
    LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))

/-- The elements `Φ` of `VNParity N w` with `Φ|T = Φ`. -/
def IndTParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FunN N) :=
  VNParity N w ⊓ LinearMap.ker (actN N w matT - LinearMap.id)

/-- The coboundaries: the image of `IndTParity N w` under the action of `S - 1`. -/
def CNParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FunN N) :=
  (IndTParity N w).map (algActN N w (hk matS - 1))

/-- The elements of `WNParity N w` that lie in `CNParity N w`, as a submodule of `WNParity N w`. -/
def CNWParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (WNParity N w) :=
  (CNParity N w).comap (WNParity N w).subtype

/-- The quotient of `WNParity N w` by `CNWParity N w`: the space `VMod N w` with central sign
`centralScalar w`. -/
abbrev VModParity (N : ℕ) [NeZero N] (w : ℕ) :=
  WNParity N w ⧸ CNWParity N w

/-- `Φ ∈ WNParity N w` iff `Φ ∈ VNParity N w`, `Φ|(1 + S) = 0` and `Φ|(1 + U + U²) = 0`. -/
theorem mem_WNParity_iff {N : ℕ} [NeZero N] {w : ℕ} {Φ : FunN N} :
    Φ ∈ WNParity N w ↔
      Φ ∈ VNParity N w ∧
        algActN N w (1 + hk matS) Φ = 0 ∧
        algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := by
  rw [WNParity, Submodule.mem_inf, Submodule.mem_inf]
  simp only [LinearMap.mem_ker]
  tauto

/-- `Φ ∈ IndTParity N w` iff `Φ ∈ VNParity N w` and `Φ|T = Φ`. -/
theorem mem_IndTParity_iff {N : ℕ} [NeZero N] {w : ℕ} {Φ : FunN N} :
    Φ ∈ IndTParity N w ↔
      Φ ∈ VNParity N w ∧ actN N w matT Φ = Φ := by
  simp [IndTParity, sub_eq_zero]

/-- An element of `WNParity N w` lies in `CNWParity N w` iff it lies in `CNParity N w`. -/
theorem mem_CNWParity_iff {N : ℕ} [NeZero N] {w : ℕ}
    {Φ : WNParity N w} :
    Φ ∈ CNWParity N w ↔ (Φ : FunN N) ∈ CNParity N w :=
  Iff.rfl

/-- For even `w`, `VNParity N w = VN N w`. -/
theorem VNParity_eq_VN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) :
    VNParity N w = VN N w := by
  ext Φ
  rw [mem_VNParity_iff]
  change
    (∀ v, Φ v ∈ degreeLT ℂ (w + 1) ∧
      (addOrderOf v ≠ N → Φ v = 0) ∧
      Φ (-v) = centralScalar w • Φ v) ↔
    (∀ v, Φ v ∈ degreeLT ℂ (w + 1) ∧
      (addOrderOf v ≠ N → Φ v = 0) ∧ Φ (-v) = Φ v)
  rw [centralScalar_even hw]
  simp

/-- For even `w`, `WNParity N w = WN N w`. -/
theorem WNParity_eq_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) :
    WNParity N w = WN N w := by
  simp only [WNParity, WN, VNParity_eq_VN N w hw]

/-- For even `w`, `IndTParity N w = IndT N w`. -/
theorem IndTParity_eq_IndT (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) :
    IndTParity N w = IndT N w := by
  simp only [IndTParity, IndT, VNParity_eq_VN N w hw]

/-- For even `w`, `CNParity N w = CN N w`. -/
theorem CNParity_eq_CN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) :
    CNParity N w = CN N w := by
  simp only [CNParity, CN, IndTParity_eq_IndT N w hw]

end RamanujanPeterssonNebentypus
