module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.Setup
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Class groups: recognising a quadratic order `ℤ ⊕ ℤω`

A commutative domain `R` that is a finitely generated `ℤ`-module of rank `2`, in which `1` is
primitive (`n • r ∈ ℤ ⇒ r ∈ ℤ`) and in which every `u ∉ ℤ` with `u² = su - m` has `s² - 4m < 0`,
carries a `QOrd` structure.

## Main results

* `exists_qord`: such a ring `R` is `ℤ ⊕ ℤω` with `ω² = sω - m` and `s² - 4m < 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Submodule

/-- Let `R` be a commutative domain of characteristic `0`, finite of rank `2` over `ℤ`, in which
`n • r ∈ ℤ` with `n ≠ 0` forces `r ∈ ℤ`, and in which every `u ∉ ℤ` with `u² = su - m` satisfies
`s² - 4m < 0`. Then `R` carries a `QOrd` structure: `R = ℤ ⊕ ℤω` with `ω² = sω - m`, `s² - 4m < 0`.
-/
theorem exists_qord (R : Type*) [CommRing R] [IsDomain R] [Module.Finite ℤ R]
    (hrank : Module.finrank ℤ R = 2)
    (hprim : ∀ (n : ℤ) (r : R), n ≠ 0 → n • r ∈ Set.range (Int.cast : ℤ → R) →
      r ∈ Set.range (Int.cast : ℤ → R))
    (hneg : ∀ (s m : ℤ) (u : R), u ^ 2 = (s : R) * u - m →
      u ∉ Set.range (Int.cast : ℤ → R) → s ^ 2 - 4 * m < 0) [CharZero R] :
    Nonempty (QOrd R) := by
  classical
  set L : Submodule ℤ R := Submodule.span ℤ {(1 : R)} with hLdef
  have hL : ∀ z : R, z ∈ L ↔ z ∈ Set.range (Int.cast : ℤ → R) := fun z => by
    rw [hLdef, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
  have hL1 : Module.finrank ℤ L = 1 := by
    have h1 := finrank_span_eq_card (R := ℤ)
      (linearIndependent_unique_iff.2 one_ne_zero : LinearIndependent ℤ ![(1 : R)])
    rw [Matrix.range_cons_empty, Fintype.card_fin] at h1
    exact h1
  have hM : Module.finrank ℤ (R ⧸ L) = 1 := by
    have := Submodule.finrank_quotient_add_finrank L
    omega
  have : NoZeroSMulDivisors ℤ (R ⧸ L) := ⟨by
    intro n x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hL] at hx
    rw [Submodule.Quotient.mk_eq_zero, hL]
    exact hprim n r hn hx⟩
  have : Module.Finite ℤ (R ⧸ L) := inferInstance
  have : Module.Free ℤ (R ⧸ L) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ (R ⧸ L) hM
  obtain ⟨ω, hω⟩ := Submodule.Quotient.mk_surjective L (b 0)
  have hcoord : ∀ z : R, ∃ n k : ℤ, z = (n : R) + (k : R) * ω := by
    intro z
    have hz := b.sum_repr (Submodule.Quotient.mk z)
    rw [Fin.sum_univ_one] at hz
    set k := b.repr (Submodule.Quotient.mk z) 0 with hk
    have hmem : z - k • ω ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
        hω, hz, sub_self]
    obtain ⟨n, hn⟩ := (hL _).1 hmem
    exact ⟨n, k, by rw [hn]; simp [zsmul_eq_mul]⟩
  have hmkcast : ∀ n : ℤ, (Submodule.Quotient.mk (n : R) : R ⧸ L) = 0 := fun n =>
    (Submodule.Quotient.mk_eq_zero L).2 ((hL _).2 ⟨n, rfl⟩)
  have hmk : ∀ n k : ℤ, (Submodule.Quotient.mk ((n : R) + (k : R) * ω) : R ⧸ L) = k • b 0 := by
    intro n k
    rw [Submodule.Quotient.mk_add, hmkcast, zero_add, ← zsmul_eq_mul, Submodule.Quotient.mk_smul,
      hω]
  have huniq : ∀ n k n' k' : ℤ, (n : R) + (k : R) * ω = (n' : R) + (k' : R) * ω →
      n = n' ∧ k = k' := by
    intro n k n' k' h
    have h1 := congrArg (Submodule.Quotient.mk (p := L)) h
    rw [hmk, hmk] at h1
    have h2 := congrArg (fun v => b.repr v 0) h1
    simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at h2
    subst h2
    refine ⟨?_, rfl⟩
    have : (n : R) = n' := by simpa using h
    exact Int.cast_injective this
  obtain ⟨n, k, hsq⟩ := hcoord (ω ^ 2)
  have hrel : ω ^ 2 = (k : R) * ω - ((-n : ℤ) : R) := by rw [hsq]; push_cast; ring
  have hωnot : ω ∉ Set.range (Int.cast : ℤ → R) := by
    rintro ⟨j, hj⟩
    have : (Submodule.Quotient.mk ω : R ⧸ L) = 0 := by rw [← hj]; exact hmkcast j
    rw [hω] at this
    exact b.ne_zero 0 this
  exact ⟨{ ω := ω, s := k, m := -n
           basis := fun z => by
             obtain ⟨n', k', hz⟩ := hcoord z
             exact ⟨(n', k'), hz, fun uv huv => by
               have := huniq _ _ _ _ (hz.symm.trans huv)
               exact Prod.ext this.1.symm this.2.symm⟩
           rel := hrel
           neg := hneg k (-n) ω hrel hωnot }⟩

end RamanujanPetersson
