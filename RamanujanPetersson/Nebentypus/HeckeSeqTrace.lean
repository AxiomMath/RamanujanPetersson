module

public import RamanujanPetersson.Gamma0.LinearAlgebra.HeckeSeqTrace

/-!
# The trace of `heckeSeq` for an arbitrary diamond eigenvalue

For commuting operators `Tp`, `D` on a finite-dimensional complex vector space, the trace of
`heckeSeq Tp D p k n` is a power sum `∑_{γ ∈ A} γⁿ` over a multiset `A`; when `Tp v = c v` and
`D v = d v` for some `v ≠ 0`, the multiset `A` can be chosen to contain the two roots of
`X² - c X + p^(k-1) d`.

## Main results

* `exists_multiset_trace_heckeSeq`: `tr (heckeSeq Tp D p k n) = ∑_{γ ∈ A} γⁿ` for every `n`, for a
  multiset `A` containing `{α, β}` with `α + β = c` and `α β = p^(k-1) d`.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

open Module Submodule
open RamanujanPeterssonGeneral

/-- For commuting `Tp`, `D` on a finite-dimensional complex vector space and `v ≠ 0` with
`Tp v = c • v` and `D v = d • v`, there is a multiset `A` with
`tr (heckeSeq Tp D p k n) = ∑_{γ ∈ A} γ ^ n` for every `n`, and `A` contains `{α, β}` for some `α`,
`β` with `α + β = c` and `α β = p ^ (k - 1) d`. -/
theorem exists_multiset_trace_heckeSeq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Tp D : V →ₗ[ℂ] V) (hc : Commute Tp D) (p : ℕ) (k : ℤ)
    (c d : ℂ) (v : V) (hv : v ≠ 0) (hTv : Tp v = c • v) (hDv : D v = d • v) :
    ∃ A : Multiset ℂ,
      (∀ n, LinearMap.trace ℂ V (heckeSeq Tp D p k n) = (A.map (· ^ n)).sum) ∧
      ∃ α β : ℂ, α + β = c ∧ α * β = (p : ℂ) ^ (k - 1) * d ∧
        ({α, β} : Multiset ℂ) ≤ A := by
  set S := span ℂ {v} with hS
  obtain ⟨M, hM⟩ := RamanujanPeterssonGeneral.exists_multiset_trace_aux p k
    (finrank ℂ (V ⧸ S)) (V := V ⧸ S) rfl
    (S.mapQ _ Tp (RamanujanPeterssonGeneral.span_le_comap_of_eigen Tp hTv))
    (S.mapQ _ D (RamanujanPeterssonGeneral.span_le_comap_of_eigen D hDv))
    (RamanujanPeterssonGeneral.commute_mapQ hc _ _)
  have hr : ∀ x : ℂ × ℂ, ∃ y : ℂ × ℂ,
      y.1 + y.2 = x.1 ∧ y.1 * y.2 = (p : ℂ) ^ (k - 1) * x.2 :=
    fun x => RamanujanPeterssonGeneral.exists_roots _ x.1 x.2
  choose r hr1 hr2 using hr
  refine ⟨{(r (c, d)).1, (r (c, d)).2} +
    M.bind (fun x => ({(r x).1, (r x).2} : Multiset ℂ)), ?_,
    (r (c, d)).1, (r (c, d)).2, hr1 (c, d), hr2 (c, d),
    Multiset.le_add_right _ _⟩
  intro n
  rw [RamanujanPeterssonGeneral.trace_heckeSeq_split p k Tp D v hv c d hTv hDv n, hM n,
    RamanujanPeterssonGeneral.hsScalar_eq_pow_add_pow _ c d _ _ (hr1 (c, d)) (hr2 (c, d))]
  have key : (M.map fun x => RamanujanPeterssonGeneral.hsScalar
      ((p : ℂ) ^ (k - 1)) x.1 x.2 n).sum =
      (M.map fun x => (r x).1 ^ n + (r x).2 ^ n).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl fun x _ =>
      RamanujanPeterssonGeneral.hsScalar_eq_pow_add_pow _ x.1 x.2 _ _
        (hr1 x) (hr2 x) n)
  rw [key]
  simp [Multiset.map_bind, Multiset.sum_bind]
  ring

end RamanujanPeterssonNebentypus
