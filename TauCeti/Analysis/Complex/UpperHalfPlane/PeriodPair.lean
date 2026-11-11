/- Adapted from TauCetiProject/TauCeti
   (https://github.com/TauCetiProject/TauCeti), commit 12f052f135ad64b77f5eb238c44a85138a7b175d, Apache-2.0 license
   (see TauCeti/LICENSE). Authors: The Tau Ceti contributors. Modifications: adapted to
   Mathlib 16edf57de79 / Lean v4.34.0-rc2; trimmed dependencies. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# The period lattice of a point of the upper half-plane (trimmed)

* `UpperHalfPlane.periodPair`: the period pair `(z, 1)`, with lattice `ℤ z + ℤ`.
* `PeriodPair.lattice_smul`, `PeriodPair.G_smul`, `PeriodPair.g₂_smul`, `PeriodPair.g₃_smul`,
  `PeriodPair.weierstrassP_smul`, `PeriodPair.derivWeierstrassP_smul`: rescaling by `ℂˣ`.
* `PeriodPair.exists_lattice_eq_smul_periodPair`: every lattice is homothetic to `ℤ τ + ℤ`.
-/

public section

noncomputable section

open Complex PeriodPair Filter
open scoped Real UpperHalfPlane

namespace UpperHalfPlane


/-- The period pair `(z, 1)` of a point `z` of the upper half-plane; its lattice is `ℤ z + ℤ`. -/
def periodPair (z : ℍ) : PeriodPair where
  ω₁ := z
  ω₂ := 1
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t h ↦ ?_
    have hs : s = 0 := by
      have him := congrArg Complex.im h
      simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_one, Complex.zero_im] at him
      exact (mul_eq_zero.mp him).resolve_right z.im_pos.ne'
    subst hs
    simpa using h

@[simp]
lemma periodPair_ω₁ (z : ℍ) : z.periodPair.ω₁ = z := (rfl)

@[simp]
lemma periodPair_ω₂ (z : ℍ) : z.periodPair.ω₂ = 1 := (rfl)


end UpperHalfPlane


namespace PeriodPair

@[ext]
lemma ext {L L' : PeriodPair} (h₁ : L.ω₁ = L'.ω₁) (h₂ : L.ω₂ = L'.ω₂) : L = L' := by
  cases L
  cases L'
  congr

/-- Multiplying a period pair by a nonzero complex number: `c • (ω₁, ω₂) = (c ω₁, c ω₂)`. Its
lattice is `c Λ` (`PeriodPair.lattice_smul`). -/
instance instSMulUnitsComplex : SMul ℂˣ PeriodPair where
  smul c L :=
    { ω₁ := c * L.ω₁
      ω₂ := c * L.ω₂
      indep := by
        have h : ![c * L.ω₁, c * L.ω₂] = (LinearMap.mulLeft ℝ (c : ℂ)) ∘ ![L.ω₁, L.ω₂] := by
          ext i
          fin_cases i <;> rfl
        rw [h]
        exact L.indep.map' (LinearMap.mulLeft ℝ (c : ℂ))
          (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ c.ne_zero)) }

variable (L : PeriodPair) (c : ℂˣ)

@[simp]
lemma smul_ω₁ : (c • L).ω₁ = c * L.ω₁ := rfl

@[simp]
lemma smul_ω₂ : (c • L).ω₂ = c * L.ω₂ := rfl

/-- The rescaling action of `ℂˣ` on period pairs. -/
instance instMulActionUnitsComplex : MulAction ℂˣ PeriodPair where
  one_smul L := by ext <;> simp
  mul_smul c d L := by ext <;> simp [mul_assoc]

/-- The lattice of `c • L` is the image of the lattice of `L` under multiplication by `c`. -/
lemma lattice_smul : (c • L).lattice = L.lattice.map (LinearMap.mulLeft ℤ (c : ℂ)) := by
  simp [lattice, Submodule.map_span]

/-- Multiplication by `c` identifies the lattices of `L` and of `c • L`. -/
def latticeSMulEquiv : L.lattice ≃ₗ[ℤ] (c • L).lattice :=
  (Submodule.equivMapOfInjective _ (mul_right_injective₀ c.ne_zero) L.lattice).trans
    (LinearEquiv.ofEq _ _ (L.lattice_smul c).symm)

@[simp]
lemma coe_latticeSMulEquiv (l : L.lattice) : (L.latticeSMulEquiv c l : ℂ) = c * l := by
  simp only [latticeSMulEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact Submodule.coe_equivMapOfInjective_apply ..

@[simp]
lemma mul_mem_lattice_smul_iff {x : ℂ} : (c : ℂ) * x ∈ (c • L).lattice ↔ x ∈ L.lattice := by
  rw [lattice_smul, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ mul_right_injective₀ c.ne_zero hyx ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩

/-- The lattice sums `G n` are homogeneous of degree `-n` in the lattice. -/
@[simp]
lemma G_smul (n : ℕ) : (c • L).G n = L.G n / (c : ℂ) ^ n := by
  rw [G, G, ← (L.latticeSMulEquiv c).toEquiv.tsum_eq, div_eq_mul_inv, ← tsum_mul_right]
  simp [mul_pow, mul_comm]

@[simp]
lemma g₂_smul : (c • L).g₂ = L.g₂ / (c : ℂ) ^ 4 := by
  rw [g₂, g₂, G_smul, mul_div_assoc]

@[simp]
lemma g₃_smul : (c • L).g₃ = L.g₃ / (c : ℂ) ^ 6 := by
  rw [g₃, g₃, G_smul, mul_div_assoc]

/-- `℘(c z; c Λ) = c⁻² ℘(z; Λ)`. -/
@[simp]
lemma weierstrassP_smul (z : ℂ) : ℘[c • L] (c * z) = ℘[L] z / (c : ℂ) ^ 2 := by
  rw [weierstrassP, weierstrassP, ← (L.latticeSMulEquiv c).toEquiv.tsum_eq, div_eq_mul_inv,
    ← tsum_mul_right]
  congr 1 with l
  simp only [LinearEquiv.coe_toEquiv, coe_latticeSMulEquiv, ← mul_sub, mul_pow, one_div, mul_inv]
  ring

/-- `℘'(c z; c Λ) = c⁻³ ℘'(z; Λ)`. -/
@[simp]
lemma derivWeierstrassP_smul (z : ℂ) : ℘'[c • L] (c * z) = ℘'[L] z / (c : ℂ) ^ 3 := by
  rw [derivWeierstrassP, derivWeierstrassP, ← (L.latticeSMulEquiv c).toEquiv.tsum_eq,
    neg_div, div_eq_mul_inv, ← tsum_mul_right]
  congr 2 with l
  simp only [LinearEquiv.coe_toEquiv, coe_latticeSMulEquiv, ← mul_sub, mul_pow, div_eq_mul_inv,
    mul_inv]
  ring

/-- The lattice sums `G n` depend only on the lattice, not on the chosen basis. -/
lemma G_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) : L.G = L'.G := by
  ext n
  rw [G, G, h]

/-- `℘` depends only on the lattice, not on the chosen basis. -/
lemma weierstrassP_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    ℘[L] = ℘[L'] := by
  ext z
  rw [weierstrassP, weierstrassP, h]

/-- `℘'` depends only on the lattice, not on the chosen basis. -/
lemma derivWeierstrassP_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    ℘'[L] = ℘'[L'] := by
  ext z
  rw [derivWeierstrassP, derivWeierstrassP, h]

/-- Rescaling preserves equality of lattices. -/
lemma lattice_smul_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    (c • L).lattice = (c • L').lattice := by
  rw [lattice_smul, lattice_smul, h]

lemma ω₁_ne_zero : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

lemma ω₂_ne_zero : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

/-- The lattice of a period pair is countable. -/
lemma countable_lattice : (L.lattice : Set ℂ).Countable :=
  countable_of_Lindelof_of_discrete (X := L.lattice)

/-- Every point has a punctured neighbourhood avoiding the lattice. -/
lemma eventually_notMem_lattice (l₀ : ℂ) : ∀ᶠ u in nhdsWithin l₀ {l₀}ᶜ, u ∉ L.lattice := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds l₀),
    self_mem_nhdsWithin] with u hu hne using fun h ↦ hu ⟨h, hne⟩

/-- The ratio of the two periods is not real. -/
lemma im_ω₁_div_ω₂_ne_zero : (L.ω₁ / L.ω₂).im ≠ 0 := by
  intro h
  have hr : ((L.ω₁ / L.ω₂).re : ℂ) = L.ω₁ / L.ω₂ := Complex.ext (by simp) (by simp [h])
  obtain ⟨hs, -⟩ := LinearIndependent.pair_iff.mp L.indep 1 (-(L.ω₁ / L.ω₂).re) (by
    rw [one_smul, Complex.real_smul, Complex.ofReal_neg, hr, neg_mul,
      div_mul_cancel₀ _ L.ω₂_ne_zero, add_neg_cancel])
  exact one_ne_zero hs

/-- **Every lattice is homothetic to `ℤ τ + ℤ`** for some `τ` in the upper half-plane: take
`τ = ω₁ / ω₂` or `τ = ω₂ / ω₁`, whichever has positive imaginary part. -/
lemma exists_lattice_eq_smul_periodPair :
    ∃ (c : ℂˣ) (τ : ℍ), L.lattice = (c • τ.periodPair).lattice := by
  rcases L.im_ω₁_div_ω₂_ne_zero.lt_or_gt with h | h
  · have h' : 0 < (L.ω₂ / L.ω₁).im := by
      rw [← inv_div, Complex.inv_im]
      exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr (div_ne_zero L.ω₁_ne_zero L.ω₂_ne_zero))
    refine ⟨Units.mk0 L.ω₁ L.ω₁_ne_zero, .mk _ h', ?_⟩
    simp only [lattice, smul_ω₁, smul_ω₂, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Units.val_mk0,
      mul_div_cancel₀ _ L.ω₁_ne_zero, mul_one, Set.pair_comm]
  · refine ⟨Units.mk0 L.ω₂ L.ω₂_ne_zero, .mk _ h, ?_⟩
    simp only [lattice, smul_ω₁, smul_ω₂, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Units.val_mk0,
      mul_div_cancel₀ _ L.ω₂_ne_zero, mul_one]

end PeriodPair

namespace UpperHalfPlane

