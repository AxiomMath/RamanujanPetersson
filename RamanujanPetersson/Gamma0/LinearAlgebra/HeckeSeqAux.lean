module

public import RamanujanPetersson.Gamma0.Defs
public import TauCeti.LinearAlgebra.Trace.Exact
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The sequence `heckeSeq` for scalars and along intertwining maps

`heckeSeq Tp D p k` is the sequence `P₀ = 2`, `P₁ = Tp`, `P_{n+2} = Tp P_{n+1} - p^(k-1) D Pₙ` of
operators. For scalars `Tp = t` and `D = d` it is the scalar sequence `hsScalar q t d` with
`q = p^(k-1)`, which equals `αⁿ + βⁿ` for the roots `α`, `β` of `X² - t X + q d`.

## Main definitions

* `hsScalar`: the scalar sequence `x₀ = 2`, `x₁ = t`, `x_{n+2} = t x_{n+1} - q d xₙ`.

## Main results

* `hsScalar_eq_pow_add_pow`: `hsScalar q t d n = αⁿ + βⁿ` when `α + β = t` and `α β = q d`.
* `heckeSeq_intertwine`: a linear map intertwining `(T, D)` with `(T', D')` intertwines their
  sequences `heckeSeq`.
* `heckeSeq_scalar`: `heckeSeq` of scalar operators is the scalar `hsScalar`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

/-- The scalar sequence `x₀ = 2`, `x₁ = t`, `x_{n+2} = t x_{n+1} - q d xₙ`: the sequence `heckeSeq`
for `Tp = t` and `D = d` when `q = p ^ (k - 1)`. -/
def hsScalar (q t d : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => t
  | (n + 2) => t * hsScalar q t d (n + 1) - q * d * hsScalar q t d n

/-- If `α + β = t` and `α β = q d`, then `hsScalar q t d n = α ^ n + β ^ n`. -/
theorem hsScalar_eq_pow_add_pow (q t d α β : ℂ) (h1 : α + β = t) (h2 : α * β = q * d) (n : ℕ) :
    hsScalar q t d n = α ^ n + β ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hsScalar]; norm_num
  | one => simp [hsScalar, h1]
  | more n ih1 ih2 =>
    rw [hsScalar, ih1, ih2, ← h1, ← h2]; ring

/-- There are complex numbers `α`, `β` with `α + β = t` and `α β = q d`. -/
theorem exists_roots (q t d : ℂ) : ∃ y : ℂ × ℂ, y.1 + y.2 = t ∧ y.1 * y.2 = q * d := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 - 4 * (q * d))
  refine ⟨((t + s) / 2, (t - s) / 2), by ring, ?_⟩
  simp only
  linear_combination (1 / 4 : ℂ) * hs

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- If `φ ∘ₗ T = T' ∘ₗ φ` and `φ ∘ₗ D = D' ∘ₗ φ`, then
`φ ∘ₗ heckeSeq T D p k n = heckeSeq T' D' p k n ∘ₗ φ`. -/
theorem heckeSeq_intertwine (φ : V →ₗ[ℂ] W) (T D : V →ₗ[ℂ] V) (T' D' : W →ₗ[ℂ] W) (p : ℕ) (k : ℤ)
    (hT : φ ∘ₗ T = T' ∘ₗ φ) (hD : φ ∘ₗ D = D' ∘ₗ φ) (n : ℕ) :
    φ ∘ₗ heckeSeq T D p k n = heckeSeq T' D' p k n ∘ₗ φ := by
  induction n using Nat.twoStepInduction with
  | zero => ext x; simp [heckeSeq]
  | one => simpa [heckeSeq] using hT
  | more n ih1 ih2 =>
    rw [heckeSeq, heckeSeq]
    ext x
    have a := congr($ih1 x)
    have b := congr($ih2 x)
    have c := congr($hT (heckeSeq T D p k (n + 1) x))
    have d := congr($hD (heckeSeq T D p k n x))
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
      map_smul] at a b c d ⊢
    rw [c, d, a, b]

/-- For scalar operators,
`heckeSeq (c • id) (d • id) p k n = hsScalar (p ^ (k - 1)) c d n • id`. -/
theorem heckeSeq_scalar (c d : ℂ) (p : ℕ) (k : ℤ) (n : ℕ) :
    heckeSeq (c • (LinearMap.id : V →ₗ[ℂ] V)) (d • LinearMap.id) p k n
      = hsScalar ((p : ℂ) ^ (k - 1)) c d n • LinearMap.id := by
  induction n using Nat.twoStepInduction with
  | zero => simp [heckeSeq, hsScalar]
  | one => simp [heckeSeq, hsScalar]
  | more n ih1 ih2 =>
    rw [heckeSeq, ih1, ih2, hsScalar]
    ext x
    simp [mul_smul, sub_smul]

end RamanujanPeterssonGeneral
