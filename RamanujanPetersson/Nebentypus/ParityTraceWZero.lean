module

public import RamanujanPetersson.Nebentypus.ParityTraceWSpan
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWZero

/-!
# The case `w = 0`

Since `centralScalar 0 = 1`, the families `eLParity N 0 x` and the spaces `AParity N 0` and
`BParity N 0` are `eL_trw N x`, `Asp_trw N 0` and `Bsp_trw N 0`. The functional `λ(Φ) = ∑ₓ Φ(x)(0)`
(`lamN_trw N`) vanishes on `AParity N 0` and on `BParity N 0`, and its kernel in `VNParity N 0` is
contained in `AParity N 0 + BParity N 0`.

## Main results

* `eLParity_zero_eq`, `AParity_zero_eq`, `BParity_zero_eq`: the identifications above.
* `lamN_eLParity_zero`: `λ(eLParity N 0 x P) = 2 P(0)`.
* `AParity_le_ker_lam_zero`, `BParity_le_ker_lam_zero`: `λ` vanishes on `AParity N 0` and on
  `BParity N 0`.
* `ker_lam_le_sup_parity_zero`: `VNParity N 0 ⊓ ker λ ≤ AParity N 0 ⊔ BParity N 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

variable (N : ℕ) [NeZero N]

/-- `centralScalar 0 = 1`. -/
@[simp]
theorem centralScalar_zero : centralScalar 0 = 1 := by
  simp [centralScalar]

/-- `eLParity N 0 x = eL_trw N x`. -/
theorem eLParity_zero_eq (x : PVec N) :
    eLParity N 0 x = eL_trw N x := by
  simp [eLParity, eL_trw, centralScalar]

/-- `AParity N 0 = Asp_trw N 0`. -/
theorem AParity_zero_eq : AParity N 0 = Asp_trw N 0 := by
  simp only [AParity, Asp_trw,
    VNParity_eq_VN N 0 ⟨0, rfl⟩]

/-- `BParity N 0 = Bsp_trw N 0`. -/
theorem BParity_zero_eq : BParity N 0 = Bsp_trw N 0 := by
  simp only [BParity, Bsp_trw,
    VNParity_eq_VN N 0 ⟨0, rfl⟩]

/-- `lamN_trw N (eLParity N 0 x P) = 2 * P.coeff 0`. -/
theorem lamN_eLParity_zero (x : PVec N) (P : ℂ[X]) :
    lamN_trw N (eLParity N 0 x P) = 2 * P.coeff 0 := by
  rw [eLParity_zero_eq]
  exact lamN_eL_trw N x P

/-- `AParity N 0 ≤ ker (lamN_trw N)`. -/
theorem AParity_le_ker_lam_zero :
    AParity N 0 ≤ LinearMap.ker (lamN_trw N) := by
  rw [AParity_zero_eq]
  exact Asp_le_ker_lam_trw N

/-- `BParity N 0 ≤ ker (lamN_trw N)`. -/
theorem BParity_le_ker_lam_zero :
    BParity N 0 ≤ LinearMap.ker (lamN_trw N) := by
  rw [BParity_zero_eq]
  exact Bsp_le_ker_lam_trw N

/-- For primitive `x` and `c : ℂ`,
`eLParity N 0 ![0, 1] (C c) - eLParity N 0 x (C c) ∈ AParity N 0 ⊔ BParity N 0`. -/
theorem eLParity_zero_one_sub_mem (x : PVec N)
    (hx : addOrderOf x = N) (c : ℂ) :
    eLParity N 0 ![0, 1] (C c) - eLParity N 0 x (C c) ∈
      AParity N 0 ⊔ BParity N 0 := by
  rw [eLParity_zero_eq, eLParity_zero_eq,
    AParity_zero_eq, BParity_zero_eq]
  exact eL_zero_one_sub_mem_trw N x hx c

/-- `VNParity N 0 ⊓ ker (lamN_trw N) ≤ AParity N 0 ⊔ BParity N 0`. -/
theorem ker_lam_le_sup_parity_zero :
    VNParity N 0 ⊓ LinearMap.ker (lamN_trw N) ≤
      AParity N 0 ⊔ BParity N 0 := by
  rw [VNParity_eq_VN N 0 ⟨0, rfl⟩,
    AParity_zero_eq, BParity_zero_eq]
  exact ker_lam_le_sup_trw N

end RamanujanPeterssonNebentypus
