module

public import Mathlib

/-!
# Traces of maps exchanging two subspaces

For an endomorphism `f` of a finite-dimensional vector space `M`: the trace of `f` is the sum of
its traces on an invariant subspace and on the quotient by it; and if `f` maps `A → B` and `B → A`
with `A ⊔ B = ⊤`, then `tr(f | A ⊓ B) = tr f`.

## Main results

* `trace_eq_restrict_add_mapQ`: `tr f = tr(f | W) + tr(f | M ⧸ W)` for `f`-invariant `W`.
* `trace_inf_eq_trace`: `tr(f | A ⊓ B) = tr f` if `f` exchanges `A` and `B` and `A ⊔ B = ⊤`.
-/

@[expose] public section

namespace RamanujanPetersson

open Module LinearMap

section SubQuot

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- The trace of `f` is its trace on an `f`-invariant subspace `W` plus the trace of the induced
map on `M ⧸ W`. -/
theorem trace_eq_restrict_add_mapQ (W : Submodule K M) (f : M →ₗ[K] M) (hf : W ≤ W.comap f) :
    trace K M f = trace K W (f.restrict hf) + trace K (M ⧸ W) (W.mapQ W f hf) := by
  classical
  let m := Module.Free.ChooseBasisIndex K W
  let bW : Basis m K W := Module.Free.chooseBasis K W
  let n := Module.Free.ChooseBasisIndex K (M ⧸ W)
  let bQ : Basis n K (M ⧸ W) := Module.Free.chooseBasis K (M ⧸ W)
  let b := Basis.sumQuot bW bQ
  let A : Matrix m m K := LinearMap.toMatrix bW bW (f.restrict hf)
  let B : Matrix m n K := Matrix.of fun i l ↦
    ((Basis.sumQuot bW bQ).repr (f ((Basis.sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n K := LinearMap.toMatrix bQ bQ (W.mapQ W f hf)
  have key : LinearMap.toMatrix b b f = Matrix.fromBlocks A B 0 D := by
    ext u v
    cases u with
    | inl i =>
      cases v with
      | inl k =>
        simp only [b, Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
        apply Basis.sumQuot_repr_inl_of_mem
      | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
    | inr j =>
      cases v with
      | inl k =>
        suffices W.mkQ (f (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hf (Submodule.coe_mem (bW k))
      | inr l =>
        simp only [LinearMap.toMatrix_apply, Basis.sumQuot_repr_inr,
          Matrix.fromBlocks_apply₂₂, b, D]
        rw [← Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
        simp
  rw [LinearMap.trace_eq_matrix_trace K b, key, LinearMap.trace_eq_matrix_trace K bW,
    LinearMap.trace_eq_matrix_trace K bQ]
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks, A, D]

/-- If `f` swaps `A` and `B` (maps `A → B`, `B → A`) and `A ⊔ B = ⊤`, then `tr(f | A ⊓ B) = tr f`.
-/
theorem trace_inf_eq_trace (A B : Submodule K M) (f : M →ₗ[K] M)
    (hAB : ∀ x ∈ A, f x ∈ B) (hBA : ∀ x ∈ B, f x ∈ A) (htop : A ⊔ B = ⊤)
    (hC : ∀ x ∈ A ⊓ B, f x ∈ A ⊓ B) :
    trace K (A ⊓ B : Submodule K M) (f.restrict hC) = trace K M f := by
  classical
  set C := A ⊓ B with hCdef
  have hf : C ≤ C.comap f := fun x hx => hC x hx
  rw [trace_eq_restrict_add_mapQ C f hf]
  suffices h0 : trace K (M ⧸ C) (C.mapQ C f hf) = 0 by rw [h0, add_zero]
  let N : Bool → Submodule K (M ⧸ C) := fun i => if i then A.map C.mkQ else B.map C.mkQ
  have hint : DirectSum.IsInternal N := by
    rw [DirectSum.isInternal_submodule_iff_isCompl N (i := true) (j := false) (by simp)
      (by ext b; cases b <;> simp)]
    simp only [N, ite_true, Bool.false_eq_true, ite_false]
    constructor
    · rw [disjoint_iff]
      refine eq_bot_iff.2 ?_
      rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have h1 : a - b ∈ C := by
        rw [← Submodule.Quotient.mk_eq_zero]
        simp only [Submodule.mkQ_apply] at hab
        rw [Submodule.Quotient.mk_sub, hab, sub_self]
      have h2 : a ∈ C := ⟨ha, by simpa using B.add_mem hb (h1.2)⟩
      simp [(Submodule.Quotient.mk_eq_zero C).2 h2]
    · rw [codisjoint_iff, ← Submodule.map_sup, htop, Submodule.map_top, Submodule.range_mkQ]
  refine LinearMap.trace_eq_zero_of_mapsTo_ne hint (fun b => !b) (by simp) ?_
  intro b
  cases b
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hBA x hx, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hAB x hx, by simp⟩

end SubQuot

end RamanujanPetersson
