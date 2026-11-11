module

public import RamanujanPetersson.Nebentypus.EichlerGamma1Eigen
public import RamanujanPetersson.Nebentypus.ParityTraceWSpan

/-!
# The operators on `VModParity` induced by elements of `ℚ[M₂(ℤ)]`

An element `ξ ∈ ℚ[M₂(ℤ)]` that preserves `WNParity N w` and `CNParity N w` (`PresParity N w ξ`)
induces the operator `opVParity N w ξ` on `VModParity N w`. These elements are closed under sums,
differences, products and rational multiples, and on them `opVParity N w` is additive, `ℚ`-linear,
and reverses products, the action being a right action.

## Main definitions

* `PresParity N w ξ`: `ξ` maps `WNParity N w` into itself and `CNParity N w` into itself.

## Main results

* `opVParity_eq_zero_of_kill`: `opVParity N w ξ = 0` if `ξ` kills `WNParity N w`.
* `opVParity_mul`: `opVParity N w (ξ * η) = opVParity N w η ∘ₗ opVParity N w ξ`.
* `opVParity_add`, `opVParity_smul`, `opVParity_sub`: `opVParity N w` is additive and `ℚ`-linear.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

/-- `algActN N w ξ` maps `WNParity N w` into itself and `CNParity N w` into itself. -/
def PresParity (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : Prop :=
  (∀ Φ ∈ WNParity N w, algActN N w ξ Φ ∈ WNParity N w) ∧
    (∀ Φ ∈ CNParity N w, algActN N w ξ Φ ∈ CNParity N w)

namespace PresParity

variable {N : ℕ} [NeZero N] {w : ℕ}

/-- If `ξ` and `η` satisfy `PresParity N w`, so does `ξ * η`. -/
theorem mul {ξ η : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w η) : PresParity N w (ξ * η) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_mul_parity N w ξ η Φ
      (WNParity_le_VNParity N w hΦ)]
    exact hη.1 _ (hξ.1 _ hΦ)
  · have hW := CNParity_le_WNParity N w hΦ
    rw [algActN_mul_parity N w ξ η Φ
      (WNParity_le_VNParity N w hW)]
    exact hη.2 _ (hξ.2 _ hΦ)

/-- If `ξ` and `η` satisfy `PresParity N w`, so does `ξ + η`. -/
theorem add {ξ η : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w η) : PresParity N w (ξ + η) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_add, LinearMap.add_apply]
    exact add_mem (hξ.1 _ hΦ) (hη.1 _ hΦ)
  · rw [algActN_add, LinearMap.add_apply]
    exact add_mem (hξ.2 _ hΦ) (hη.2 _ hΦ)

/-- If `ξ` satisfies `PresParity N w`, so does `c • ξ` for every `c : ℚ`. -/
theorem smul (c : ℚ) {ξ : HeckeAlg} (hξ : PresParity N w ξ) :
    PresParity N w (c • ξ) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hξ.1 _ hΦ)
  · rw [algActN_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hξ.2 _ hΦ)

/-- If `ξ` and `η` satisfy `PresParity N w`, so does `ξ - η`. -/
theorem sub {ξ η : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w η) : PresParity N w (ξ - η) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_sub, LinearMap.sub_apply]
    exact sub_mem (hξ.1 _ hΦ) (hη.1 _ hΦ)
  · rw [algActN_sub, LinearMap.sub_apply]
    exact sub_mem (hξ.2 _ hΦ) (hη.2 _ hΦ)

end PresParity

/-- If `PresParity N w ξ` and `algActN N w ξ` vanishes on `WNParity N w`, then
`opVParity N w ξ = 0`. -/
theorem opVParity_eq_zero_of_kill {N : ℕ} [NeZero N] {w : ℕ}
    {ξ : HeckeAlg} (h : PresParity N w ξ)
    (hk : ∀ Φ ∈ WNParity N w, algActN N w ξ Φ = 0) :
    opVParity N w ξ = 0 := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w ξ h.1 h.2]
  have hz :
      (⟨algActN N w ξ Φ, h.1 Φ Φ.2⟩ : WNParity N w) = 0 :=
    Subtype.ext (hk Φ Φ.2)
  rw [hz]
  rfl

/-- For `ξ`, `η` satisfying `PresParity N w`,
`opVParity N w (ξ * η) = opVParity N w η ∘ₗ opVParity N w ξ`. -/
theorem opVParity_mul {N : ℕ} [NeZero N] {w : ℕ}
    {ξ η : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w η) :
    opVParity N w (ξ * η) =
      opVParity N w η ∘ₗ opVParity N w ξ := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ (hξ.mul hη).1 (hξ.mul hη).2]
  simp only [LinearMap.comp_apply]
  rw [opVParity_mk N w _ hξ.1 hξ.2,
    opVParity_mk N w _ hη.1 hη.2]
  congr 1
  exact Subtype.ext
    (algActN_mul_parity N w ξ η Φ
      (WNParity_le_VNParity N w Φ.2))

/-- For `ξ`, `η` satisfying `PresParity N w`,
`opVParity N w (ξ + η) = opVParity N w ξ + opVParity N w η`. -/
theorem opVParity_add {N : ℕ} [NeZero N] {w : ℕ}
    {ξ η : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w η) :
    opVParity N w (ξ + η) =
      opVParity N w ξ + opVParity N w η := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ (hξ.add hη).1 (hξ.add hη).2,
    LinearMap.add_apply,
    opVParity_mk N w _ hξ.1 hξ.2,
    opVParity_mk N w _ hη.1 hη.2,
    ← Submodule.Quotient.mk_add]
  congr 1
  exact Subtype.ext (by simp [algActN_add])

/-- For `ξ` satisfying `PresParity N w` and `c : ℚ`, `opVParity N w (c • ξ) = c • opVParity N w ξ`.
-/
theorem opVParity_smul {N : ℕ} [NeZero N] {w : ℕ}
    (c : ℚ) {ξ : HeckeAlg} (hξ : PresParity N w ξ) :
    opVParity N w (c • ξ) =
      (c : ℂ) • opVParity N w ξ := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ (hξ.smul c).1 (hξ.smul c).2,
    LinearMap.smul_apply,
    opVParity_mk N w _ hξ.1 hξ.2,
    ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (by simp [algActN_smul])

/-- For `ξ`, `η` satisfying `PresParity N w`,
`opVParity N w (ξ - η) = opVParity N w ξ - opVParity N w η`. -/
theorem opVParity_sub {N : ℕ} [NeZero N] {w : ℕ}
    {ξ η : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w η) :
    opVParity N w (ξ - η) =
      opVParity N w ξ - opVParity N w η := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ (hξ.sub hη).1 (hξ.sub hη).2,
    LinearMap.sub_apply,
    opVParity_mk N w _ hξ.1 hξ.2,
    opVParity_mk N w _ hη.1 hη.2,
    ← Submodule.Quotient.mk_sub]
  congr 1
  exact Subtype.ext (by simp [algActN_sub])

end RamanujanPeterssonNebentypus
