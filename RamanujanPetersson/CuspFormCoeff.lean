module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! # Cusp-form coefficients, Hecke eigenforms and nebentypus

The definitions in which the main theorems are stated: `q`-expansion coefficients of cusp forms
for `Γ₀(N)` and `Γ₁(N)`, Hecke eigenforms stated on `q`-expansions, and nebentypus.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open ModularForm UpperHalfPlane CongruenceSubgroup

/-- The `n`-th `q`-expansion coefficient of a cusp form of level `Γ₀(N)` (cusp width `1`). -/
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- `f` is an eigenform of the Hecke operator `T_p` with eigenvalue `c`, stated on
`q`-expansions: `a_{pn} + p^(k-1) a_{n/p} = c aₙ` for all `n`, the second term only when
`p ∣ n` (the action of `T_p` on `S_k(Γ₀(N))` for `p ∤ N`). -/
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p * n) + (if p ∣ n then (p : ℂ) ^ (k - 1) * coeff f (n / p) else 0) =
    c * coeff f n

end RamanujanPeterssonGeneral

namespace RamanujanPeterssonNebentypus

open ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- The `n`-th `q`-expansion coefficient of a cusp form of level `Γ₁(N)` (cusp width `1`). -/
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma1 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- `f` has nebentypus `χ`: `f ∣[k] σ = χ(d) f` for every `σ = [[a, b], [c, d]] ∈ Γ₀(N)`. -/
def HasNebentypus {N : ℕ} {k : ℤ} (χ : DirichletCharacter ℂ N)
    (f : CuspForm (Gamma1 N) k) : Prop :=
  ∀ σ : SL(2, ℤ), σ ∈ Gamma0 N →
    (⇑f ∣[k] σ) = (χ ((σ 1 1 : ℤ) : ZMod N)) • (⇑f : UpperHalfPlane → ℂ)

/-- `f` is an eigenform of the Hecke operator `T_p` with eigenvalue `c` for the character `χ`,
stated on `q`-expansions: `a_{pn} + χ(p) p^(k-1) a_{n/p} = c aₙ` for all `n`, the second term
only when `p ∣ n`. -/
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (χ : DirichletCharacter ℂ N)
    (f : CuspForm (Gamma1 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p*n) + (if p ∣ n then χ p * (p : ℂ) ^ (k-1) * coeff f (n/p) else 0) = c * coeff f n

/-- A cusp form of weight `k` for `Γ₁(N)` with nebentypus `χ`, normalized by `a₁ = 1`, which is an
eigenform of `T_p` for every prime `p ∤ N`. No newform (primitivity) condition is imposed. -/
structure HolomorphicNewform (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) where
  toCuspForm : CuspForm (Gamma1 N) k
  nebentypus : HasNebentypus χ toCuspForm
  normalized : coeff toCuspForm 1 = 1
  heckeEigen : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ c : ℂ, IsHeckeEigenformAt χ toCuspForm p c

end RamanujanPeterssonNebentypus
