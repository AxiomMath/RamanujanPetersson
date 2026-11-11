module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.Action
public import RamanujanPetersson.Gamma0.Modular.Level.AcyclicAlg

/-!
# Solutions of the homogeneous form of property (A) act by `0` on `WN`

Let `ℳ_m` be the set of integer matrices of determinant `m ≥ 1`. By Popa–Zagier, Lemmas 1 and 2
(the Choie–Zagier criterion), for `ξ ∈ ℚ[ℳ_m]`, `(1 - S) ξ ∈ (1 - T) ℚ[ℳ_m]` (modulo `±1`) if and
only if `ξ ∈ (1 + S) ℚ[ℳ_m] + (1 + U + U²) ℚ[ℳ_m]`; the elements of the latter act by `0` on `WN`
(right action).

Ported version: TauCeti `NumberTheory/ModularForms/LevelOne/TraceFormula/Acyclicity.lean`
(`one_sub_S_apply_mem_range_one_sub_T_iff`), TauCetiProject/TauCeti a67a650.

## Main results

* `algActN_eq_zero_of_one_sub_S`: for even `w`, if `ξ` is supported on determinant `m ≥ 1`, with
  `m` prime to `N`, and `(1 - S) ξ ∈ (1 - T) ℚ[M₂(ℤ)]` modulo `±1`, then `ξ` acts by `0` on
  `WN N w`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- Let `w` be even and let `ξ` be supported on determinant `m ≥ 1`, with `m` prime to `N`. If
`(1 - S) ξ ≡ (1 - T) η` modulo `±1` for some `η`, then `ξ` acts by `0` on `WN N w`. -/
theorem algActN_eq_zero_of_one_sub_S (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (h : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * η)) :
    ∀ Φ ∈ WN N w, algActN N w ξ Φ = 0 := by
  intro Φ hΦ
  obtain ⟨η1, η2, hη⟩ := exists_mem_ideal m hm1 ξ hS h
  have hV : Φ ∈ VN N w := hΦ.1.1
  have hA : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have hB : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  rw [algActN_pmEq N w hw hη Φ hV, algActN_add, LinearMap.add_apply, algActN_mul N w _ _ Φ hV,
    algActN_mul N w _ _ Φ hV, hA, hB]
  simp

end RamanujanPeterssonGeneral
