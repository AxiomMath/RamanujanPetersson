module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The coefficients of the addition-subtraction map for `y² = x³ + a x + b`

Explicit quadratic forms for the addition-subtraction map `σ` of the curve `y² = x³ + a x + b`
(Mathlib's `WeierstrassCurve.addSubMap` with `b₂ = 0`, `b₄ = 2a`, `b₆ = 4b`, `b₈ = -a²`) and for
the coefficients `cᵢⱼ` of `WeierstrassCurve.addSubMapCoeff`, with the identity
`∑ⱼ cᵢⱼ(v) σⱼ(v) = -16 (4a³ + 27b²) vᵢ⁴`.

## Main definitions

* `monoV`: the six quadratic monomials in `v₀, v₁, v₂`.
* `quadF`: the quadratic form with given coefficients, mapped into a ring `S`.
* `sigF`: the coefficients of the three quadratic forms `σⱼ`.
* `kapF`: the coefficients of the quadratic forms `cᵢⱼ`.

## Main results

* `key_identity`: `∑ⱼ cᵢⱼ(v) σⱼ(v) = -16 (4a³ + 27b²) vᵢ⁴`.
* `natDegree_quadF_le`: a quadratic form in polynomials of degree `≤ m` has degree `≤ 2m`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open Polynomial

/-- The six quadratic monomials `v₀², v₀v₁, v₀v₂, v₁², v₁v₂, v₂²`. -/
def monoV {S : Type*} [CommRing S] (v : Fin 3 → S) : Fin 6 → S :=
  ![v 0 * v 0, v 0 * v 1, v 0 * v 2, v 1 * v 1, v 1 * v 2, v 2 * v 2]

/-- The quadratic form `∑ₖ φ (c k) * monoV v k` in `v : Fin 3 → S`, with coefficients
`c : Fin 6 → F` mapped into `S` by `φ`. -/
def quadF {F S : Type*} [CommRing F] [CommRing S] (φ : F →+* S) (c : Fin 6 → F)
    (v : Fin 3 → S) : S := ∑ k, φ (c k) * monoV v k

/-- The coefficients, in the monomials `monoV`, of the three quadratic forms of the
addition-subtraction map for `y² = x³ + a x + b`. -/
def sigF {F : Type*} [CommRing F] (a b : F) : Fin 3 → Fin 6 → F :=
  ![![1, 0, -2 * a, 0, -4 * b, a ^ 2], ![0, 2, 0, 0, 2 * a, 4 * b], ![0, 0, -4, 1, 0, 0]]

/-- The coefficients, in the monomials `s², st, su, t², tu, u²`, of the quadratic forms
`WeierstrassCurve.addSubMapCoeff` for `y² = x³ + a x + b` (`b₂ = 0`, `b₄ = 2a`, `b₆ = 4b`,
`b₈ = -a²`). -/
def kapF {F : Type*} [CommRing F] (a b : F) : Fin 3 → Fin 3 → Fin 6 → F :=
  let B2 : F := 0
  let B4 : F := 2 * a
  let B6 : F := 4 * b
  let B8 : F := -a ^ 2
  ![![![(-B2^2*B8 + 9*B2*B4*B6 - 8*B4^3 - 27*B6^2), (2*B2*B4*B8 - 2*B4^2*B6 - 10*B6*B8),
        (-B2*B6*B8 + B4*B6^2), (3*B4^2*B8 - 3*B4*B6^2), (3*B4*B6*B8 - 3*B6^3), (0)],
      ![(-B2*B4*B8 + B4^2*B6 + 5*B6*B8), (2*B2*B6*B8 - 2*B4*B6^2 - 10*B8^2),
        (-B2*B8^2 + B4*B6*B8), (3*B4*B6*B8 - 3*B6^3), (3*B4*B8^2 - 3*B6^2*B8), (0)],
      ![(B2*B6*B8 - 8*B4^2*B8 + 7*B4*B6^2), (-6*B4*B6*B8 + 6*B6^3), (-8*B4*B8^2 + 8*B6^2*B8),
        (0), (0), (0)]],
    ![![(0), (96*B6), (0), (12*B2*B6 - 64*B8), (16*B4*B6), (0)],
      ![(-48*B6), (32*B8), (0), (-4*B2*B8 + 16*B4*B6), (16*B4*B8), (0)],
      ![(-12*B2*B6), (8*B2*B8 - 32*B4*B6), (-12*B6^2), (-B2^2*B8 + 9*B2*B4*B6 - 8*B4^3 - 27*B6^2),
        (4*B2*B4*B8 - 4*B2*B6^2), (0)]],
    ![![(0), (0), (0), (-12), (-4*B2), (B2^2 - 32*B4)],
      ![(0), (6), (-B2), (0), (-5*B4), (B2*B4 - 27*B6)],
      ![(0), (0), (-8*B4), (0), (-12*B6), (B4^2 - 28*B8)]]]


/-- `∑ⱼ quadF φ (kapF a b i j) v * quadF φ (sigF a b j) v = φ (-16 (4a³ + 27b²)) * v i ^ 4`. -/
theorem key_identity {F S : Type*} [CommRing F] [CommRing S] (φ : F →+* S) (a b : F)
    (v : Fin 3 → S) (i : Fin 3) :
    ∑ j, quadF φ (kapF a b i j) v * quadF φ (sigF a b j) v =
      φ (-16 * (4 * a ^ 3 + 27 * b ^ 2)) * v i ^ 4 := by
  fin_cases i <;>
  · simp [Fin.sum_univ_three, quadF, Fin.sum_univ_six, monoV, kapF, sigF, map_add, map_mul,
      map_pow, map_neg, map_sub, map_ofNat, -Fin.isValue]
    ring

/-- If every entry of `v : Fin 3 → F[X]` has degree at most `m`, then `quadF C c v` has degree at
most `2 * m`. -/
theorem natDegree_quadF_le {F : Type*} [CommRing F] (c : Fin 6 → F) (v : Fin 3 → F[X]) (m : ℕ)
    (hv : ∀ i, (v i).natDegree ≤ m) : (quadF Polynomial.C c v).natDegree ≤ 2 * m := by
  unfold quadF
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  have h : ∀ i j, (v i * v j).natDegree ≤ 2 * m := fun i j =>
    (natDegree_mul_le).trans (by have := hv i; have := hv j; omega)
  fin_cases k <;> simp only [Fin.reduceFinMk, Fin.isValue, ge_iff_le] <;> exact h _ _

end RamanujanPetersson.Hasse
