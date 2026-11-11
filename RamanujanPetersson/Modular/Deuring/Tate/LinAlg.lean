module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A two-dimensional subalgebra of `End(V)` acts cyclically on a plane

If `V` is a plane over a field `k` and `A ⊆ End_k(V)` is a subalgebra of dimension `2`, then some
vector `v` has `A v = V` (pick `x ∈ A` not scalar; `v, x v` are independent for a suitable `v`).

## Main results

* `cyclic_of_linearIndependent_pair`: if `v` and `x v` are independent with `x ∈ A`, then
  `A v = V`.
* `exists_cyclic_vector_of_finrank_subalgebra`: a `2`-dimensional subalgebra of `End_k(V)` has a
  cyclic vector.
-/

@[expose] public section

namespace RamanujanPetersson

/-- Let `V` be a plane over `k` and `A` a subalgebra of `End_k(V)` containing `x`. If `v` and `x v`
are linearly independent, then `A v = V`: every `w ∈ V` is `a v` for some `a ∈ A`. -/
theorem cyclic_of_linearIndependent_pair {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (hV : Module.finrank k V = 2) (A : Subalgebra k (Module.End k V))
    {x : Module.End k V} (hx : x ∈ A) {v : V} (hv : LinearIndependent k ![v, x v]) :
    ∀ w : V, ∃ a ∈ A, a v = w := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  let ev : (Fin 2 → k) →ₗ[k] V := Fintype.linearCombination k ![v, x v]
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.1 hv c
      (by simpa [ev, Fintype.linearCombination_apply] using hc) i
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj]
    simp [hV]
  intro w
  obtain ⟨c, hc⟩ := hsurj w
  refine ⟨c 0 • 1 + c 1 • x, A.add_mem (A.smul_mem A.one_mem _) (A.smul_mem hx _), ?_⟩
  rw [← hc]
  simp [ev, Fintype.linearCombination_apply, Fin.sum_univ_two]

/-- If `V` is a plane over a field `k` and `A` is a `2`-dimensional subalgebra of `End_k(V)`, then
some `v ∈ V` satisfies `A v = V`. -/
theorem exists_cyclic_vector_of_finrank_subalgebra {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (hV : Module.finrank k V = 2) (A : Subalgebra k (Module.End k V))
    (hA : Module.finrank k A = 2) : ∃ v : V, ∀ w : V, ∃ a ∈ A, a v = w := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x, hxA, hx⟩ : ∃ x ∈ A, x ∉ (⊥ : Subalgebra k (Module.End k V)) := by
    by_contra h
    push Not at h
    have hle : A ≤ ⊥ := fun y hy => h y hy
    have h1 : Module.finrank k A ≤ Module.finrank k (⊥ : Subalgebra k (Module.End k V)) := by
      rw [← Subalgebra.finrank_toSubmodule, ← Subalgebra.finrank_toSubmodule]
      exact Submodule.finrank_mono (fun y hy => hle hy)
    rw [Subalgebra.finrank_bot] at h1
    omega
  by_contra hcon
  have hno : ∀ v : V, ¬ LinearIndependent k ![v, x v] := fun v hv =>
    hcon ⟨v, cyclic_of_linearIndependent_pair hV A hxA hv⟩
  have heig : ∀ v : V, v ≠ 0 → ∃ c : k, x v = c • v := by
    intro v hv
    by_contra hc
    apply hno v
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right hv, rfl⟩
    · exfalso
      apply hc
      refine ⟨-s / t, ?_⟩
      have : t • x v = -(s • v) := eq_neg_of_add_eq_zero_right hst
      calc x v = t⁻¹ • (t • x v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = (-s / t) • v := by rw [this, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
  let b := Module.finBasisOfFinrankEq k V hV
  have hb : LinearIndependent k b := b.linearIndependent
  have hne : ∀ i, b i ≠ 0 := fun i => hb.ne_zero i
  have hsum : b 0 + b 1 ≠ 0 := by
    intro h
    have := Fintype.linearIndependent_iff.1 hb ![1, 1] (by simpa [Fin.sum_univ_two] using h) 0
    simp at this
  obtain ⟨c1, h1⟩ := heig _ (hne 0)
  obtain ⟨c2, h2⟩ := heig _ (hne 1)
  obtain ⟨c, h3⟩ := heig _ hsum
  rw [map_add, h1, h2] at h3
  have h4 : (c - c1) • b 0 + (c - c2) • b 1 = 0 := by
    rw [sub_smul, sub_smul, smul_add] at *
    have : c • b 0 + c • b 1 = c1 • b 0 + c2 • b 1 := h3.symm
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  have h5 := Fintype.linearIndependent_iff.1 hb ![c - c1, c - c2]
    (by simpa [Fin.sum_univ_two] using h4)
  have hc1 : c - c1 = 0 := by simpa using h5 0
  have hc2 : c - c2 = 0 := by simpa using h5 1
  apply hx
  rw [Algebra.mem_bot]
  refine ⟨c1, ?_⟩
  rw [Module.algebraMap_end_eq_smul_id]
  refine (b.ext fun i => ?_).symm
  fin_cases i
  · simpa using h1
  · have : c2 = c1 := by rw [← sub_eq_zero.mp hc1, ← sub_eq_zero.mp hc2]
    simp [h2, this]


end RamanujanPetersson
