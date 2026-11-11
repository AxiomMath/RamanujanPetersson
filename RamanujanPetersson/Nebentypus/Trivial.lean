module

public import RamanujanPetersson.CuspFormCoeff
public import RamanujanPetersson.Gamma0.Statement
public import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# The Ramanujan–Petersson bound for the trivial nebentypus

A cusp form for `Γ₁(N)` with trivial nebentypus is a cusp form for `Γ₀(N)` with the same
`q`-expansion coefficients, and its `T_p`-eigenform relations for `p ∤ N` are those of `Γ₀(N)`.
Hence the bound `|a_p(f)| ≤ 2 p^((k-1)/2)` for `Γ₀(N)`
(`RamanujanPeterssonGeneral.ramanujan_petersson`) holds for `f`, for every prime `p ∤ N`.

## Main definitions

* `toGamma0CuspForm`: a `HolomorphicNewform` with trivial nebentypus as a cusp form for `Γ₀(N)`.

## Main results

* `ramanujan_petersson_trivial`: `‖a_p(f)‖ ≤ 2 p^((k-1)/2)` for `k ≥ 2`, `f` a
  `HolomorphicNewform N k 1` and every prime `p ∤ N`.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

open ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- A `HolomorphicNewform` of weight `k` with trivial nebentypus, as a cusp form of weight `k` for
`Γ₀(N)`: the same function. -/
noncomputable def toGamma0CuspForm {N : ℕ} [NeZero N] {k : ℤ}
    (f : HolomorphicNewform N k (1 : DirichletCharacter ℂ N)) :
    CuspForm (Gamma0 N) k where
  toFun := f.toCuspForm
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    change (⇑f.toCuspForm ∣[k]
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) = _
    rw [← ModularForm.SL_slash]
    have hdunit : IsUnit (((γ 1 1 : ℤ) : ZMod N)) := by
      change IsUnit (Gamma0Map N ⟨γ, hγ⟩)
      refine ⟨⟨Gamma0Map N ⟨γ, hγ⟩, Gamma0Map N ⟨γ⁻¹, inv_mem hγ⟩, ?_, ?_⟩, rfl⟩
      · rw [← map_mul, ← (Gamma0Map N).map_one]
        congr 1
        ext i j
        simp
      · rw [← map_mul, ← (Gamma0Map N).map_one]
        congr 1
        ext i j
        simp
    have hone : (1 : DirichletCharacter ℂ N) ((γ 1 1 : ℤ) : ZMod N) = 1 := by
      rw [← hdunit.unit_spec]
      exact MulChar.one_apply_coe hdunit.unit
    simpa [hone] using f.nebentypus γ hγ
  holo' := f.toCuspForm.holo'
  zero_at_cusps' hc := by
    apply f.toCuspForm.zero_at_cusps'
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (Gamma1 N : Subgroup (GL (Fin 2) ℝ))]
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ))] at hc
    exact hc

/-- `toGamma0CuspForm f` and `f` have the same `n`-th `q`-expansion coefficient. -/
@[simp] theorem coeff_toGamma0CuspForm {N : ℕ} [NeZero N] {k : ℤ}
    (f : HolomorphicNewform N k (1 : DirichletCharacter ℂ N)) (n : ℕ) :
    RamanujanPeterssonGeneral.coeff (toGamma0CuspForm f) n = coeff f.toCuspForm n := rfl

/-- For a prime `p ∤ N`, if `f` is a `T_p`-eigenform with eigenvalue `c` for the trivial character,
then so is `toGamma0CuspForm f` for `Γ₀(N)`. -/
lemma heckeEigen_toGamma0CuspForm {N : ℕ} [NeZero N] {k : ℤ}
    (f : HolomorphicNewform N k (1 : DirichletCharacter ℂ N))
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {c : ℂ}
    (h : IsHeckeEigenformAt (1 : DirichletCharacter ℂ N) f.toCuspForm p c) :
    RamanujanPeterssonGeneral.IsHeckeEigenformAt (toGamma0CuspForm f) p c := by
  intro n
  have hpunit : IsUnit (p : ZMod N) := ZMod.isUnit_prime_of_not_dvd hp hpN
  have hone : (1 : DirichletCharacter ℂ N) p = 1 := by
    rw [← hpunit.unit_spec]
    exact MulChar.one_apply_coe hpunit.unit
  simpa [RamanujanPeterssonGeneral.IsHeckeEigenformAt, hone] using h n

/-- For `k ≥ 2` and a `HolomorphicNewform` `f` of weight `k` and level `N` with trivial nebentypus,
`‖a_p(f)‖ ≤ 2 p ^ ((k - 1) / 2)` for every prime `p ∤ N`. -/
theorem ramanujan_petersson_trivial
    (N : ℕ) [NeZero N] (k : ℤ) (hk : 2 ≤ k)
    (f : HolomorphicNewform N k (1 : DirichletCharacter ℂ N)) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ‖coeff f.toCuspForm p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  have hgeneral := RamanujanPeterssonGeneral.ramanujan_petersson N k hk
    (toGamma0CuspForm f) (by simpa using f.normalized)
    (fun p hp hpN => by
      obtain ⟨c, hc⟩ := f.heckeEigen p hp hpN
      exact ⟨c, heckeEigen_toGamma0CuspForm f hp hpN hc⟩)
  simpa using hgeneral

end RamanujanPeterssonNebentypus
