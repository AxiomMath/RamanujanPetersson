module

public import RamanujanPetersson.CuspFormCoeff

/-!
# Cusp forms with nebentypus and their Hecke eigenrelations

Cusp forms of weight `k` for `Γ₁(N)` with nebentypus `χ`, their `q`-expansion coefficients, and the
eigenrelation of the Hecke operator `T_p` in terms of these coefficients.

## Main definitions

* `NebentypusCuspForm`: a cusp form of weight `k` for `Γ₁(N)` with nebentypus `χ`.
* `coeffχ`: the `n`-th `q`-expansion coefficient `aₙ(f)`.
* `IsHeckeEigenformAtχ`: `f` is an eigenform of `T_p` with a given eigenvalue.

## Main results

* `eigenvalue_eq_coeffχ`: if `a₁(f) = 1`, the `T_p`-eigenvalue of `f` is `a_p(f)`.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

open ModularForm UpperHalfPlane CongruenceSubgroup

/-- A cusp form of weight `k` for `Γ₁(N)` with nebentypus `χ`: `f ∣[k] σ = χ(d) f` for every
`σ = [[a, b], [c, d]] ∈ Γ₀(N)`. -/
structure NebentypusCuspForm (N : ℕ) (k : ℤ)
    (χ : DirichletCharacter ℂ N) where
  toCuspForm : CuspForm (Gamma1 N) k
  nebentypus : HasNebentypus χ toCuspForm

/-- The `n`-th `q`-expansion coefficient `aₙ(f)` of `f` (cusp width `1`). -/
noncomputable def coeffχ {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) (n : ℕ) : ℂ :=
  coeff f.toCuspForm n

/-- `f` is an eigenform of `T_p` with eigenvalue `c`: for every `n`,
`a_{pn}(f) + χ(p) p^(k-1) a_{n/p}(f) = c aₙ(f)`, the second term only when `p ∣ n`. -/
def IsHeckeEigenformAtχ {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ,
    coeffχ f (p * n) +
      (if p ∣ n then χ p * (p : ℂ) ^ (k - 1) * coeffχ f (n / p) else 0) =
        c * coeffχ f n

/-- The cusp form with nebentypus underlying a `HolomorphicNewform`. -/
def HolomorphicNewform.toNebentypusCuspForm {N : ℕ} {k : ℤ}
    {χ : DirichletCharacter ℂ N} (f : HolomorphicNewform N k χ) :
    NebentypusCuspForm N k χ :=
  ⟨f.toCuspForm, f.nebentypus⟩

/-- The coefficients of `f.toNebentypusCuspForm` are those of `f.toCuspForm`. -/
@[simp] theorem coeffχ_toNebentypusCuspForm {N : ℕ} {k : ℤ}
    {χ : DirichletCharacter ℂ N} (f : HolomorphicNewform N k χ) (n : ℕ) :
    coeffχ f.toNebentypusCuspForm n = coeff f.toCuspForm n := rfl

/-- If `a₁(f) = 1` and `f` is a `T_p`-eigenform with eigenvalue `c` for a prime `p`, then
`c = a_p(f)`. -/
lemma eigenvalue_eq_coeffχ {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    {f : NebentypusCuspForm N k χ} (h1 : coeffχ f 1 = 1)
    {p : ℕ} (hp : p.Prime) {c : ℂ} (he : IsHeckeEigenformAtχ f p c) :
    c = coeffχ f p := by
  have h := he 1
  simp [hp.not_dvd_one, h1] at h
  simpa [mul_comm] using h.symm

/-- A `HolomorphicNewform` `f` has `a₁(f) = 1` and is a `T_p`-eigenform for every prime `p ∤ N`. -/
theorem HolomorphicNewform.to_branch_data {N : ℕ} {k : ℤ}
    {χ : DirichletCharacter ℂ N} (f : HolomorphicNewform N k χ) :
    coeffχ f.toNebentypusCuspForm 1 = 1 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∃ c : ℂ, IsHeckeEigenformAtχ f.toNebentypusCuspForm p c := by
  refine ⟨f.normalized, ?_⟩
  intro p hp hpN
  obtain ⟨c, hc⟩ := f.heckeEigen p hp hpN
  exact ⟨c, hc⟩

end RamanujanPeterssonNebentypus
