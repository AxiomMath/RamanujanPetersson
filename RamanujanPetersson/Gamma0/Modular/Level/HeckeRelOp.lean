module

public import RamanujanPetersson.Gamma0.Modular.Level.HeckeRelAlg
public import RamanujanPetersson.Gamma0.Modular.Level.Action
public import RamanujanPetersson.Gamma0.Modular.Level.Preserve
public import RamanujanPetersson.Gamma0.Modular.Level.Acyclic

/-!
# Operators on `VMod` induced by elements preserving `WN` and `CN`

For `ξ` such that `algActN N w ξ` preserves `WN` and `CN` (`Pres N w ξ`), the operator `opV N w ξ`
on `VMod = WN / CN` is the one induced by `algActN N w ξ`. On such elements, `ξ ↦ opV N w ξ` is
additive and `ℚ`-linear, and reverses products.

## Main definitions

* `Pres N w ξ`: `algActN N w ξ` maps `WN` into `WN` and `CN` into `CN`.

## Main results

* `opV_mk`: `opV N w ξ` maps the class of `Φ` to the class of `algActN N w ξ Φ`.
* `opV_mul`: `opV N w (ξ * η) = opV N w η ∘ₗ opV N w ξ`.
* `opV_add`, `opV_sub`, `opV_smul`: `ξ ↦ opV N w ξ` is additive and `ℚ`-linear.
* `opV_eq_zero_of_kill`, `opV_congr`: `opV N w ξ` only depends on the action of `ξ` on `WN`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- `algActN N w ξ` maps `WN` into `WN` and `CN` into `CN`. -/
def Pres (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : Prop :=
  (∀ Φ ∈ WN N w, algActN N w ξ Φ ∈ WN N w) ∧ (∀ Φ ∈ CN N w, algActN N w ξ Φ ∈ CN N w)

/-- `WN ≤ VN`. -/
theorem WN_le_VN (N : ℕ) [NeZero N] (w : ℕ) : WN N w ≤ VN N w :=
  le_trans inf_le_left inf_le_left

namespace Pres

variable {N : ℕ} [NeZero N] {w : ℕ}

/-- For `w` even, `Pres N w` is closed under multiplication. -/
theorem mul (hw : Even w) {ξ η : HeckeAlg} (hξ : Pres N w ξ) (hη : Pres N w η) :
    Pres N w (ξ * η) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_mul N w ξ η Φ (WN_le_VN N w hΦ)]; exact hη.1 _ (hξ.1 _ hΦ)
  · have h1 := CN_le_WN N w hw hΦ
    rw [algActN_mul N w ξ η Φ (WN_le_VN N w h1)]; exact hη.2 _ (hξ.2 _ hΦ)

/-- `Pres N w` is closed under addition. -/
theorem add {ξ η : HeckeAlg} (hξ : Pres N w ξ) (hη : Pres N w η) : Pres N w (ξ + η) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_add, LinearMap.add_apply]; exact add_mem (hξ.1 _ hΦ) (hη.1 _ hΦ)
  · rw [algActN_add, LinearMap.add_apply]; exact add_mem (hξ.2 _ hΦ) (hη.2 _ hΦ)

/-- `Pres N w` is closed under scalar multiplication by `ℚ`. -/
theorem smul (c : ℚ) {ξ : HeckeAlg} (hξ : Pres N w ξ) : Pres N w (c • ξ) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hξ.1 _ hΦ)
  · rw [algActN_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hξ.2 _ hΦ)

/-- `Pres N w` is closed under subtraction. -/
theorem sub {ξ η : HeckeAlg} (hξ : Pres N w ξ) (hη : Pres N w η) : Pres N w (ξ - η) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_sub, LinearMap.sub_apply]; exact sub_mem (hξ.1 _ hΦ) (hη.1 _ hΦ)
  · rw [algActN_sub, LinearMap.sub_apply]; exact sub_mem (hξ.2 _ hΦ) (hη.2 _ hΦ)

end Pres

/-- For `w` even and `ξ` preserving `WN` and `CN`, `opV N w ξ` maps the class of `Φ ∈ WN` to the
class of `algActN N w ξ Φ`. -/
theorem opV_mk {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ : HeckeAlg} (h : Pres N w ξ)
    (Φ : WN N w) :
    opV N w ξ (Submodule.Quotient.mk Φ) =
      Submodule.Quotient.mk (p := CNW N w) ⟨algActN N w ξ Φ, h.1 Φ Φ.2⟩ := by
  classical
  have hW : ∀ x ∈ WN N w, algActN N w ξ x ∈ WN N w := h.1
  have hle : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) (algActN N w ξ)) := by
    intro x hx
    simp only [restrictOp, dite_eq_left hW, Submodule.mem_comap, LinearMap.restrict_apply]
    exact h.2 _ hx
  unfold opV
  rw [dite_eq_left hle, Submodule.mapQ_apply]
  simp only [restrictOp, dite_eq_left hW]
  rfl

/-- If `ξ` preserves `WN` and `CN` (`w` even) and `algActN N w ξ` vanishes on `WN`, then
`opV N w ξ = 0`. -/
theorem opV_eq_zero_of_kill {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ : HeckeAlg}
    (h : Pres N w ξ) (hk : ∀ Φ ∈ WN N w, algActN N w ξ Φ = 0) : opV N w ξ = 0 := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw h]
  have : (⟨algActN N w ξ Φ, h.1 Φ Φ.2⟩ : WN N w) = 0 := Subtype.ext (hk Φ Φ.2)
  rw [this]; rfl

/-- For `w` even and `ξ`, `η` preserving `WN` and `CN`:
`opV N w (ξ * η) = opV N w η ∘ₗ opV N w ξ`. -/
theorem opV_mul {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ η : HeckeAlg} (hξ : Pres N w ξ)
    (hη : Pres N w η) : opV N w (ξ * η) = opV N w η ∘ₗ opV N w ξ := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.mul hw hη)]
  simp only [LinearMap.comp_apply]
  rw [opV_mk hw hξ, opV_mk hw hη]
  congr 1
  exact Subtype.ext (algActN_mul N w ξ η Φ (WN_le_VN N w Φ.2))

/-- For `w` even and `ξ`, `η` preserving `WN` and `CN`:
`opV N w (ξ + η) = opV N w ξ + opV N w η`. -/
theorem opV_add {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ η : HeckeAlg} (hξ : Pres N w ξ)
    (hη : Pres N w η) : opV N w (ξ + η) = opV N w ξ + opV N w η := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.add hη), LinearMap.add_apply, opV_mk hw hξ, opV_mk hw hη,
    ← Submodule.Quotient.mk_add]
  congr 1
  exact Subtype.ext (by simp [algActN_add])

/-- For `w` even and `ξ` preserving `WN` and `CN`: `opV N w (c • ξ) = c • opV N w ξ`. -/
theorem opV_smul {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) (c : ℚ) {ξ : HeckeAlg}
    (hξ : Pres N w ξ) : opV N w (c • ξ) = (c : ℂ) • opV N w ξ := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.smul c), LinearMap.smul_apply, opV_mk hw hξ, ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (by simp [algActN_smul])

/-- For `w` even and `ξ`, `η` preserving `WN` and `CN`:
`opV N w (ξ - η) = opV N w ξ - opV N w η`. -/
theorem opV_sub {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ η : HeckeAlg} (hξ : Pres N w ξ)
    (hη : Pres N w η) : opV N w (ξ - η) = opV N w ξ - opV N w η := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.sub hη), LinearMap.sub_apply, opV_mk hw hξ, opV_mk hw hη,
    ← Submodule.Quotient.mk_sub]
  congr 1
  exact Subtype.ext (by simp [algActN_sub])

/-- Two elements preserving `WN` and `CN` that act equally on `WN` induce the same operator on
`VMod`. -/
theorem opV_congr {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ η : HeckeAlg}
    (hξ : Pres N w ξ) (hη : Pres N w η) (h : ∀ Φ ∈ WN N w, algActN N w ξ Φ = algActN N w η Φ) :
    opV N w ξ = opV N w η := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw hξ, opV_mk hw hη]
  congr 1
  exact Subtype.ext (h Φ Φ.2)

end RamanujanPeterssonGeneral
