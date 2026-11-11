module

public import RamanujanPetersson.Modular.ES.ES.W10Basis

/-!
# Complex conjugation of coefficients commutes with `algAct`

`ξ` has rational coefficients and integer matrices, so `algAct ξ` commutes with `P ↦ P.map conj`.
Hence `W10` is stable under this map.

## Main definitions

* `conjPoly`: coefficientwise complex conjugation of a polynomial.

## Main results

* `algAct_conj`: `algAct ξ (conjPoly P) = conjPoly (algAct ξ P)`.
* `conjPoly_mem_W10`: `W10` is stable under `conjPoly`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- Coefficientwise complex conjugation. -/
def conjPoly (P : ℂ[X]) : ℂ[X] := P.map (starRingEnd ℂ)

/-- `polyAct M (conjPoly P) = conjPoly (polyAct M P)`. -/
theorem polyAct_conj (M : Mat2) (P : ℂ[X]) : polyAct M (conjPoly P) = conjPoly (polyAct M P) := by
  simp only [conjPoly, polyAct, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C, map_intCast,
    Polynomial.map_X, Polynomial.coeff_map, Polynomial.map_intCast]

/-- `algAct ξ (conjPoly P) = conjPoly (algAct ξ P)`. -/
theorem algAct_conj (ξ : HeckeAlg) (P : ℂ[X]) : algAct ξ (conjPoly P) = conjPoly (algAct ξ P) := by
  simp only [algAct, LinearMap.sum_apply, LinearMap.smul_apply, conjPoly, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  have := polyAct_conj M P
  simp only [conjPoly] at this
  rw [this]
  simp [Polynomial.smul_eq_C_mul, Polynomial.map_mul]

/-- `W10` is stable under coefficientwise conjugation. -/
theorem conjPoly_mem_W10 {P : ℂ[X]} (hP : P ∈ W10) : conjPoly P ∈ W10 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hP
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1' : P ∈ V10 := h1
    simp only [V10, Polynomial.mem_degreeLT] at h1'
    change conjPoly P ∈ V10
    simp only [V10, Polynomial.mem_degreeLT, conjPoly, Polynomial.degree_map]
    exact h1'
  · have := LinearMap.mem_ker.mp h2
    change conjPoly P ∈ LinearMap.ker _
    rw [LinearMap.mem_ker, algAct_conj, this]
    simp [conjPoly]
  · have := LinearMap.mem_ker.mp h3
    change conjPoly P ∈ LinearMap.ker _
    rw [LinearMap.mem_ker, algAct_conj, this]
    simp [conjPoly]

end RamanujanPetersson
