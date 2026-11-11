module

public import RamanujanPetersson.Modular.Basic

/-!
# Setup for the Popa–Zagier proof of the Eichler–Selberg trace formula (weight 12)

Popa–Zagier, *An elementary proof of the Eichler–Selberg trace formula*, Crelle 2019
(arXiv:1711.00327), specialised to `w = k - 2 = 10`. Popa–Zagier work in `ℚ[M₂(ℤ)]` modulo `±1`,
which is encoded by `PMEq x y : x - y ∈ pmSpan`, where `pmSpan` is spanned by the `M - (-M)` (`-1`
is central, so this is a two-sided ideal).

## Main definitions

* `HeckeAlg`: the monoid algebra `ℚ[M₂(ℤ)]` of integer `2 × 2` matrices under multiplication.
* `PMEq`: equality in `ℚ[M₂(ℤ)]` modulo `±1`.
* `polyAct`: `polyAct M P = ∑_{i ≤ 10} pᵢ (aX + b)ⁱ (cX + d)¹⁰⁻ⁱ` for `M = [[a, b], [c, d]]`: the
  dehomogenisation of `P(X, Y) ↦ P(aX + bY, cX + dY)` on homogeneous polynomials of degree 10. It
  is a right action on `V10`: `polyAct (M * N) = polyAct N ∘ polyAct M`.
* `algAct`: the linear extension of `polyAct` to `ℚ[M₂(ℤ)]`.
* `V10`: `ℂ[X]_{≤ 10}`.
* `W10`: the period polynomials `{P ∈ V10 : P|(1 + S) = 0, P|(1 + U + U²) = 0}`.
* `PropA`: Popa–Zagier's property (A).
* `PropB`: Popa–Zagier's property (B).
* `PropC`: Popa–Zagier's property (C).
* `hurwitzExt`: `H(D)` extended by `H(-u²) = -u/2` (`u > 0`) and `0` for other `D < 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- Integer `2 × 2` matrices. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ

/-- The rational monoid algebra of `M₂(ℤ)`. -/
abbrev HeckeAlg := MonoidAlgebra ℚ Mat2

/-- The basis element `[M]`. -/
abbrev hk (M : Mat2) : HeckeAlg := MonoidAlgebra.of ℚ Mat2 M

/-- `S = [[0, -1], [1, 0]]`. -/
def matS : Mat2 := !![0, -1; 1, 0]

/-- `T = [[1, 1], [0, 1]]`. -/
def matT : Mat2 := !![1, 1; 0, 1]

/-- `U = [[1, -1], [1, 0]]` (order 3 modulo `±1`; `T = US` modulo `±1`). -/
def matU : Mat2 := !![1, -1; 1, 0]

/-- `det S = 1`. -/
theorem det_matS : matS.det = 1 := by decide

/-- `det T = 1`. -/
theorem det_matT : matT.det = 1 := by decide

/-- `det U = 1`. -/
theorem det_matU : matU.det = 1 := by decide

/-- The span of all `[M] - [-M]`. -/
def pmSpan : Submodule ℚ HeckeAlg := Submodule.span ℚ {x | ∃ M : Mat2, x = hk M - hk (-M)}

/-- Equality modulo `±1`. -/
def PMEq (x y : HeckeAlg) : Prop := x - y ∈ pmSpan

/-- `ξ` is supported on matrices of determinant `n`. -/
def SupportedDet (n : ℕ) (ξ : HeckeAlg) : Prop := ∀ M ∈ ξ.coeff.support, M.det = n

/-- `T_n^∞ = ∑_{ad = n, 0 ≤ b < d} [[a, b], [0, d]]`. -/
def heckeInfty (n : ℕ) : HeckeAlg :=
  ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a), hk !![(a : ℤ), b; 0, (n / a : ℕ)]

/-- Property (A): `(1 - S) ξ - T_n^∞ (1 - S) ∈ (1 - T) ℚ[M₂(ℤ)]` (modulo `±1`). -/
def PropA (n : ℕ) (ξ : HeckeAlg) : Prop :=
  ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS)) ((1 - hk matT) * η)

/-- Property (B): `ξ (1 + S) ∈ (1 + U + U²) ℚ[M₂(ℤ)]` and `ξ (1 + U + U²) ∈ (1 + S) ℚ[M₂(ℤ)]`
(modulo `±1`). -/
def PropB (ξ : HeckeAlg) : Prop :=
  (∃ η : HeckeAlg, PMEq (ξ * (1 + hk matS)) ((1 + hk matU + hk (matU * matU)) * η)) ∧
    ∃ η : HeckeAlg, PMEq (ξ * (1 + hk matU + hk (matU * matU))) ((1 + hk matS) * η)

/-- `M` and `N` are conjugate under `SL₂(ℤ)` up to sign: `N = ±γ⁻¹ M γ`. -/
def PMConj (M N : Mat2) : Prop :=
  ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    N = (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1 ∨
      N = -((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1)

/-- The order of the centraliser of `M` in `PSL₂(ℤ)`: `#{γ ∈ SL₂(ℤ) : γ M = M γ} / 2`
(`0` if infinite). -/
def centralizerCard (M : Mat2) : ℕ :=
  Nat.card {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ // γ.1 * M = M * γ.1} / 2

/-- Popa–Zagier's weight `w(M)`: `1/6` (scalar), `-1/|Γ_M|` (elliptic, `tr² < 4 det`),
`1` (split hyperbolic: `tr² - 4 det` a positive square), `0` otherwise. -/
def pzWeight (M : Mat2) : ℚ :=
  let t := M.trace
  let D := t ^ 2 - 4 * M.det
  if M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 then 1 / 6
  else if D < 0 then -1 / (centralizerCard M : ℚ)
  else if 0 < D ∧ IsSquare D then 1 else 0

open Classical in
/-- Property (C): for every `M₀` of determinant `n`, the sum of the coefficients of `ξ` over the
`±`-conjugacy class of `M₀` is `w(M₀)`. -/
def PropC (n : ℕ) (ξ : HeckeAlg) : Prop :=
  ∀ M₀ : Mat2, M₀.det = n →
    ∑ M ∈ ξ.coeff.support with PMConj M₀ M, ξ.coeff M = pzWeight M₀

/-- The weight `-10` right action of `M = [[a, b], [c, d]]` on `ℂ[X]_{≤ 10}`:
`P ↦ ∑_{i ≤ 10} pᵢ (aX + b)ⁱ (cX + d)¹⁰⁻ⁱ`. -/
def polyAct (M : Mat2) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun P := ∑ i ∈ Finset.range 11, C (P.coeff i) *
    (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i)
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, C_mul]; ring

/-- The action of `ξ ∈ ℚ[M₂(ℤ)]` on `ℂ[X]`. -/
def algAct (ξ : HeckeAlg) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) • polyAct M

/-- `V10 = ℂ[X]_{≤ 10}`. -/
def V10 : Submodule ℂ ℂ[X] := Polynomial.degreeLT ℂ 11

/-- The period polynomials `W10 = {P ∈ V10 : P|(1 + S) = 0, P|(1 + U + U²) = 0}`. -/
def W10 : Submodule ℂ ℂ[X] :=
  V10 ⊓ LinearMap.ker (algAct (1 + hk matS)) ⊓
    LinearMap.ker (algAct (1 + hk matU + hk (matU * matU)))

/-- The Hurwitz class number extended to negative arguments: `H(-u²) = -u/2` for `u > 0`, `0`
for other negative `D`. -/
def hurwitzExt (D : ℤ) : ℚ :=
  if 0 ≤ D then hurwitz D else if IsSquare (-D) then -(Int.sqrt (-D) : ℚ) / 2 else 0

end RamanujanPetersson
