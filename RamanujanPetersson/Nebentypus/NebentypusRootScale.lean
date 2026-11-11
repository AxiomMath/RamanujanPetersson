module

public import RamanujanPetersson.Nebentypus.HeckeSeqTrace
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Rescaling the Hecke roots by `χ(p)`

Let `χ` be a Dirichlet character mod `N` and `p` coprime to `N`, so that `‖χ(p)‖ = 1`. If
`α₀ + β₀ = χ(p)⁻¹ c` and `α₀ β₀ = p^(k-1) χ(p)⁻¹`, then `α = χ(p) α₀` and `β = χ(p) β₀` satisfy
`α + β = c` and `α β = χ(p) p^(k-1)`, and have the same norms as `α₀` and `β₀`. Multiplying a
multiset by `χ(p)` multiplies its `n`-th power sum by `χ(p)ⁿ`.

## Main results

* `exists_multiset_trace_heckeSeq_nebentypus_scaled`: if `Tp v = χ(p)⁻¹ c v` and `D v = χ(p)⁻¹ v`
  for some `v ≠ 0`, there is a multiset `B` with `∑_{γ ∈ B} γⁿ = χ(p)ⁿ tr (heckeSeq Tp D p k n)`
  containing roots `α`, `β` with `α + β = c` and `α β = χ(p) p^(k-1)`.
* `exists_nebentypus_roots_of_raw_bounds`: the norm bounds `‖α₀‖, ‖β₀‖ ≤ ‖r‖` pass to `α`, `β`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open Module Submodule
open RamanujanPeterssonGeneral

/-- Let `p` be coprime to `N`, and `Tp`, `D` commuting operators on a finite-dimensional complex
vector space with `Tp v = (χ p)⁻¹ c • v` and `D v = (χ p)⁻¹ • v` for some `v ≠ 0`. There are a
multiset `B` and `α, β, α₀, β₀ : ℂ` with `∑_{γ ∈ B} γ ^ n = (χ p) ^ n tr (heckeSeq Tp D p k n)` for
every `n`, `α = χ p * α₀`, `β = χ p * β₀`, `α + β = c`, `α β = χ p * p ^ (k - 1)`, `‖α‖ = ‖α₀‖`,
`‖β‖ = ‖β₀‖` and `{α, β} ≤ B`. -/
theorem exists_multiset_trace_heckeSeq_nebentypus_scaled
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Tp D : V →ₗ[ℂ] V) (hc : Commute Tp D)
    (p : ℕ) (hcop : p.Coprime N) (k : ℤ) (c : ℂ)
    (v : V) (hv : v ≠ 0)
    (hTv : Tp v = ((χ p)⁻¹ * c) • v)
    (hDv : D v = (χ p)⁻¹ • v) :
    ∃ (B : Multiset ℂ) (α β α₀ β₀ : ℂ),
      (∀ n,
        (B.map (· ^ n)).sum =
          (χ p) ^ n * LinearMap.trace ℂ V (heckeSeq Tp D p k n)) ∧
      α = χ p * α₀ ∧ β = χ p * β₀ ∧
      α + β = c ∧
      α * β = χ p * (p : ℂ) ^ (k - 1) ∧
      ‖α‖ = ‖α₀‖ ∧ ‖β‖ = ‖β₀‖ ∧
      ({α, β} : Multiset ℂ) ≤ B := by
  have hunit : IsUnit ((p : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).2 hcop
  have hχ0 : χ p ≠ 0 := (hunit.map χ).ne_zero
  have hχnorm : ‖χ p‖ = 1 := by
    simpa [ZMod.coe_unitOfCoprime] using
      χ.unit_norm_eq_one (ZMod.unitOfCoprime p hcop)
  obtain ⟨A, htrace, α₀, β₀, hsum, hprod, hsub⟩ :=
    exists_multiset_trace_heckeSeq Tp D hc p k
      ((χ p)⁻¹ * c) ((χ p)⁻¹) v hv hTv hDv
  let B : Multiset ℂ := A.map (fun z => χ p * z)
  refine ⟨B, χ p * α₀, χ p * β₀, α₀, β₀, ?_, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hscale (S : Multiset ℂ) :
        ((S.map (fun z => χ p * z)).map (· ^ n)).sum =
          (χ p) ^ n * (S.map (· ^ n)).sum := by
      induction S using Multiset.induction_on with
      | empty => simp
      | @cons a S ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_pow]
          ring
    rw [show B = A.map (fun z => χ p * z) from rfl, hscale A, htrace n]
  · calc
      χ p * α₀ + χ p * β₀ = χ p * (α₀ + β₀) := by ring
      _ = χ p * ((χ p)⁻¹ * c) := by rw [hsum]
      _ = c := by field_simp
  · calc
      (χ p * α₀) * (χ p * β₀) =
          (χ p) ^ 2 * (α₀ * β₀) := by ring
      _ = (χ p) ^ 2 * ((p : ℂ) ^ (k - 1) * (χ p)⁻¹) := by rw [hprod]
      _ = χ p * (p : ℂ) ^ (k - 1) := by field_simp
  · rw [norm_mul, hχnorm, one_mul]
  · rw [norm_mul, hχnorm, one_mul]
  · change ({χ p * α₀, χ p * β₀} : Multiset ℂ) ≤
      A.map (fun z => χ p * z)
    simpa using Multiset.map_le_map hsub

/-- Let `p` be coprime to `N`. If `α₀ + β₀ = (χ p)⁻¹ c`, `α₀ β₀ = p ^ (k - 1) * (χ p)⁻¹`,
`‖α₀‖ ≤ ‖r‖` and `‖β₀‖ ≤ ‖r‖`, then there are `α`, `β` with `α + β = c`, `α β = χ p * p ^ (k - 1)`,
`‖α‖ ≤ ‖r‖` and `‖β‖ ≤ ‖r‖`. -/
theorem exists_nebentypus_roots_of_raw_bounds
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (p : ℕ) (hcop : p.Coprime N) (k : ℤ) (c : ℂ)
    (α₀ β₀ r : ℂ)
    (hsum : α₀ + β₀ = (χ p)⁻¹ * c)
    (hprod : α₀ * β₀ = (p : ℂ) ^ (k - 1) * (χ p)⁻¹)
    (hα : ‖α₀‖ ≤ ‖r‖) (hβ : ‖β₀‖ ≤ ‖r‖) :
    ∃ α β : ℂ,
      α + β = c ∧ α * β = χ p * (p : ℂ) ^ (k - 1) ∧
      ‖α‖ ≤ ‖r‖ ∧ ‖β‖ ≤ ‖r‖ := by
  have hunit : IsUnit ((p : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).2 hcop
  have hχ0 : χ p ≠ 0 := (hunit.map χ).ne_zero
  have hχnorm : ‖χ p‖ = 1 := by
    simpa [ZMod.coe_unitOfCoprime] using
      χ.unit_norm_eq_one (ZMod.unitOfCoprime p hcop)
  refine ⟨χ p * α₀, χ p * β₀, ?_, ?_, ?_, ?_⟩
  · calc
      χ p * α₀ + χ p * β₀ = χ p * (α₀ + β₀) := by ring
      _ = χ p * ((χ p)⁻¹ * c) := by rw [hsum]
      _ = c := by field_simp
  · calc
      (χ p * α₀) * (χ p * β₀) =
          (χ p) ^ 2 * (α₀ * β₀) := by ring
      _ = (χ p) ^ 2 * ((p : ℂ) ^ (k - 1) * (χ p)⁻¹) := by rw [hprod]
      _ = χ p * (p : ℂ) ^ (k - 1) := by field_simp
  · simpa [norm_mul, hχnorm] using hα
  · simpa [norm_mul, hχnorm] using hβ

end RamanujanPeterssonNebentypus
