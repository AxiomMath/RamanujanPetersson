module

public import RamanujanPetersson.CuspFormCoeff
public import RamanujanPetersson.EllipticSums
public import Mathlib.LinearAlgebra.Trace

/-!
# Definitions for the Ramanujan–Petersson bound on `Γ₀(N)`

## Main definitions

* `levelPointCount`: the number of points of exact order `N` of `W(F)`.
* `ellSumLevel`: `ellSumLevel F N g = ∑_{W/F elliptic} g(a_W) · #{P ∈ W(F) : ord P = N}`, over all
  Weierstrass equations `W` with `Δ ≠ 0` (as in `RamanujanPetersson.ellSum`).
* `ramanujanRadius`: `ramanujanRadius p k = p^((k-1)/2)`.
* `heckeSeq`: the operators `P₀ = 2`, `P₁ = Tp`, `P_{n+2} = Tp P_{n+1} - p^(k-1) D Pₙ`; on a joint
  eigenvector with `Tp = α + β` and `D = αβ / p^(k-1)` it is `αⁿ + βⁿ` (on cusp forms it is
  `T_{pⁿ} - p^(k-1) ⟨p⟩ T_{pⁿ⁻²}`).
* `bigMain`: the main term `{p}` in weight `2` (the `H²_c` / `q + 1` term), empty otherwise.
* `symTr`: the symmetric-power trace `symTr k q t = symTrace (k - 2) t q`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- The number of points of exact order `N` in `W(F)`. -/
def levelPointCount {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) (N : ℕ) : ℕ :=
  Nat.card {P : W.toAffine.Point // addOrderOf P = N}

/-- `∑_{W/F elliptic} g(a_W) · #{P ∈ W(F) : ord P = N}` over all Weierstrass equations with
`Δ ≠ 0`. -/
def ellSumLevel (F : Type*) [Field F] [Fintype F] [DecidableEq F] (N : ℕ) (g : ℤ → ℤ) : ℤ :=
  ellSum F (fun W => g (traceFrob W) * (levelPointCount W N : ℤ))

/-- The Ramanujan radius `p^((k-1)/2)`. -/
def ramanujanRadius (p : ℕ) (k : ℤ) : ℝ := (p : ℝ) ^ (((k : ℝ) - 1) / 2)

/-- The sequence of operators `P₀ = 2`, `P₁ = Tp`, `P_{n+2} = Tp P_{n+1} - p^(k-1) D Pₙ`. -/
def heckeSeq {V : Type*} [AddCommGroup V] [Module ℂ V] (Tp D : V →ₗ[ℂ] V) (p : ℕ) (k : ℤ) :
    ℕ → (V →ₗ[ℂ] V)
  | 0 => (2 : ℂ) • LinearMap.id
  | 1 => Tp
  | (n + 2) => Tp ∘ₗ heckeSeq Tp D p k (n + 1) - ((p : ℂ) ^ (k - 1)) • (D ∘ₗ heckeSeq Tp D p k n)

/-- The main term of the trace identity: `{p}` in weight `2`, nothing otherwise. -/
def bigMain (p : ℕ) (k : ℤ) : Multiset ℂ := if k = 2 then {(p : ℂ)} else 0

/-- The weight-`(k-2)` symmetric-power trace `h_{k-2}(t, q)`. -/
def symTr (k : ℤ) (q : ℕ) (t : ℤ) : ℤ := symTrace (k - 2).toNat t q

end RamanujanPeterssonGeneral
