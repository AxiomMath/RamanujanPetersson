module

public import RamanujanPetersson.Nebentypus.Statement
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.NumberTheory.MulChar.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector

/-! # The Ramanujan–Petersson coefficient bound for TauCeti newforms -/

public section

open CongruenceSubgroup HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup ModularForm TauCeti
  UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace RamanujanPeterssonNebentypus

private noncomputable def ofTauCetiNewform {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k) :
    HolomorphicNewform N k f.dirichletLift where
  toCuspForm := f.toCuspForm
  nebentypus := by
    intro σ hσ
    let g : Gamma0 N := ⟨σ, hσ⟩
    have h := (mem_cuspFormCharSpace_iff_nebentypus k f.χ f.toCuspForm).mp f.mem_charSpace g
    rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      ← Gamma0Map_apply g, ← MonoidHom.coe_toHomUnits (Gamma0Map N) g,
      Newform.dirichletLift_def, MulChar.ofUnitHom_coe]
    exact h
  normalized := f.isNorm
  heckeEigen := by
    intro p hp hpN
    let hpN' := (hp.coprime_iff_not_dvd).mpr hpN
    let m : ℕ+ := ⟨p, hp.pos⟩
    exact ⟨f.eigenvalue m hpN', fun n ↦ by
      have h := qExpansion_coeff_prime_mul_of_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_eq_smul
        hp hpN' (f.isEigen m hpN') n
      simpa only [IsHeckeEigenformAt, coeff, f.dirichletLift_apply_of_coprime hpN'] using
        (eq_sub_iff_add_eq.mp h)⟩

/-- For a TauCeti newform of weight at least two, the Ramanujan–Petersson coefficient bound
holds at primes not dividing the level. -/
theorem norm_qExpansion_coeff_le_of_coprime {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    (f : Newform N k) {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    ‖(qExpansion 1 f.toCuspForm).coeff p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) :=
  ramanujan_petersson N k hk f.dirichletLift (ofTauCetiNewform f) p hp
    ((hp.coprime_iff_not_dvd).mp hpN)

end RamanujanPeterssonNebentypus
