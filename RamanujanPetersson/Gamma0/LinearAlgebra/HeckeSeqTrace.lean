module

public import RamanujanPetersson.Gamma0.Defs
public import RamanujanPetersson.Gamma0.LinearAlgebra.HeckeSeqAux
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The trace of `heckeSeq` is a power sum over joint eigenvalues

For commuting operators `Tp`, `D` on a finite-dimensional complex vector space, the trace of
`heckeSeq Tp D p k n` is the sum of `αⁿ + βⁿ` over the joint eigenvalues `(t, d)` of `(Tp, D)`,
counted with multiplicity, where `α`, `β` are the roots of `X² - t X + p^(k-1) d`.

## Main results

* `exists_multiset_trace_aux`: `tr (heckeSeq Tp D p k n)` is a sum of `hsScalar (p^(k-1)) t d n`
  over a multiset of pairs `(t, d)`.
* `exists_multiset_trace_heckeSeq`: `tr (heckeSeq Tp D p k n) = ∑_{γ ∈ A} γⁿ` for a multiset `A`
  containing the roots of `X² - c X + p^(k-1)` whenever `Tp v = c v` and `D v = v` for some
  `v ≠ 0`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open Module Submodule

section aux

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The line spanned by an eigenvector `v` of `T` is `T`-stable. -/
theorem span_le_comap_of_eigen (T : V →ₗ[ℂ] V) {v : V} {c : ℂ} (h : T v = c • v) :
    span ℂ {v} ≤ (span ℂ {v}).comap T := by
  intro x hx
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
  rw [mem_comap, map_smul, h, smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_span_singleton_self v))

/-- Commuting endomorphisms that preserve a submodule `N` induce commuting endomorphisms of
`V ⧸ N`. -/
theorem commute_mapQ {N : Submodule ℂ V} {T D : V →ₗ[ℂ] V} (hc : Commute T D)
    (hT : N ≤ N.comap T) (hD : N ≤ N.comap D) :
    Commute (N.mapQ N T hT) (N.mapQ N D hD) := by
  have : ∀ x : V, (N.mapQ N T hT * N.mapQ N D hD) (N.mkQ x) = (N.mapQ N D hD * N.mapQ N T hT) (N.mkQ x) := by
    intro x
    have := congr($(hc.eq) x)
    simp only [Module.End.mul_apply, mapQ_apply, mkQ_apply] at this ⊢
    rw [this]
  exact LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact this x

/-- Commuting endomorphisms of a nonzero finite-dimensional complex vector space have a common
eigenvector. -/
theorem exists_common_eigenvector [FiniteDimensional ℂ V] [Nontrivial V] (T D : V →ₗ[ℂ] V)
    (hc : Commute T D) : ∃ w : V, w ≠ 0 ∧ ∃ t d : ℂ, T w = t • w ∧ D w = d • w := by
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue T
  let E := Module.End.eigenspace T t
  have hE : ∀ x ∈ E, D x ∈ E := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have := congr($(hc.eq) x)
    simp only [Module.End.mul_apply] at this
    rw [this, hx, map_smul]
  haveI : Nontrivial E := ht.exists_hasEigenvector.elim fun w hw =>
    ⟨⟨w, hw.1⟩, 0, fun h => hw.2 (congrArg Subtype.val h)⟩
  obtain ⟨d, hd⟩ := Module.End.exists_eigenvalue (D.restrict hE)
  obtain ⟨w, hw⟩ := hd.exists_hasEigenvector
  refine ⟨(w : V), fun h => hw.2 (Subtype.ext h), t, d, Module.End.mem_eigenspace_iff.mp w.2, ?_⟩
  have := congr(Subtype.val $(hw.apply_eq_smul))
  simpa using this

end aux

variable (p : ℕ) (k : ℤ)

/-- If `v ≠ 0` is a common eigenvector of `Tp` and `D`, with eigenvalues `c` and `d`, then the
trace of `heckeSeq Tp D p k n` is `hsScalar (p ^ (k - 1)) c d n` plus the trace of the `heckeSeq`
of the induced operators on `V ⧸ span ℂ {v}`. -/
theorem trace_heckeSeq_split {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Tp D : V →ₗ[ℂ] V) (v : V) (hv : v ≠ 0) (c d : ℂ) (hT : Tp v = c • v) (hD : D v = d • v)
    (n : ℕ) :
    LinearMap.trace ℂ V (heckeSeq Tp D p k n) =
      hsScalar ((p : ℂ) ^ (k - 1)) c d n +
        LinearMap.trace ℂ (V ⧸ span ℂ {v})
          (heckeSeq ((span ℂ {v}).mapQ _ Tp (span_le_comap_of_eigen Tp hT))
            ((span ℂ {v}).mapQ _ D (span_le_comap_of_eigen D hD)) p k n) := by
  set N := span ℂ {v} with hN
  have hT' := span_le_comap_of_eigen Tp hT
  have hD' := span_le_comap_of_eigen D hD
  have rT : ∀ x ∈ N, Tp x = c • x := by
    intro x hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    rw [map_smul, hT, smul_comm]
  have rD : ∀ x ∈ N, D x = d • x := by
    intro x hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    rw [map_smul, hD, smul_comm]
  have h1 : Tp ∘ₗ N.subtype = N.subtype ∘ₗ (c • LinearMap.id) := by
    ext x; simp [rT x x.2]
  have h2 : D ∘ₗ N.subtype = N.subtype ∘ₗ (d • LinearMap.id) := by
    ext x; simp [rD x x.2]
  have h3 : N.mkQ ∘ₗ Tp = N.mapQ N Tp hT' ∘ₗ N.mkQ := by ext x; simp
  have h4 : N.mkQ ∘ₗ D = N.mapQ N D hD' ∘ₗ N.mkQ := by ext x; simp
  have e1 := heckeSeq_intertwine N.subtype (c • LinearMap.id) (d • LinearMap.id) Tp D p k
    h1.symm h2.symm n
  have e2 := heckeSeq_intertwine N.mkQ Tp D (N.mapQ N Tp hT') (N.mapQ N D hD') p k h3 h4 n
  haveI : Nontrivial N := ⟨⟨⟨v, mem_span_singleton_self v⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have hfr : finrank ℂ N = 1 := finrank_span_singleton hv
  rw [LinearMap.trace_eq_add_of_exact (R := ℂ) (i := N.subtype) (π := N.mkQ)
    N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
    (fN := heckeSeq (c • LinearMap.id) (d • LinearMap.id) p k n)
    (fQ := heckeSeq (N.mapQ N Tp hT') (N.mapQ N D hD') p k n) e1.symm e2]
  congr 1
  rw [heckeSeq_scalar, map_smul, LinearMap.trace_id, hfr]
  simp

/-- For commuting `Tp`, `D` on a complex vector space of finite dimension `m`, there is a multiset
`M` of pairs `(t, d)` such that, for every `n`, the trace of `heckeSeq Tp D p k n` is the sum of
`hsScalar (p ^ (k - 1)) t d n` over `M`. -/
theorem exists_multiset_trace_aux : ∀ (m : ℕ) {V : Type _} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V], finrank ℂ V = m → ∀ (Tp D : V →ₗ[ℂ] V), Commute Tp D →
    ∃ M : Multiset (ℂ × ℂ), ∀ n, LinearMap.trace ℂ V (heckeSeq Tp D p k n) =
      (M.map fun x => hsScalar ((p : ℂ) ^ (k - 1)) x.1 x.2 n).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ _ _ hm Tp D hc
    rcases subsingleton_or_nontrivial V with hs | hnt
    · refine ⟨0, fun n => ?_⟩
      have : heckeSeq Tp D p k n = 0 := Subsingleton.elim _ _
      simp [this]
    · obtain ⟨w, hw, t, d, hT, hD⟩ := exists_common_eigenvector Tp D hc
      have hlt : finrank ℂ (V ⧸ span ℂ {w}) < m := by
        rw [← hm]
        have := Submodule.finrank_quotient_add_finrank (span ℂ {w}) (R := ℂ)
        have h1 : finrank ℂ (span ℂ {w}) = 1 := finrank_span_singleton hw
        omega
      obtain ⟨M, hM⟩ := ih _ hlt rfl
        ((span ℂ {w}).mapQ _ Tp (span_le_comap_of_eigen Tp hT))
        ((span ℂ {w}).mapQ _ D (span_le_comap_of_eigen D hD))
        (commute_mapQ hc _ _)
      refine ⟨(t, d) ::ₘ M, fun n => ?_⟩
      rw [trace_heckeSeq_split p k Tp D w hw t d hT hD n, hM n]
      simp

/-- For commuting `Tp`, `D` on a finite-dimensional complex vector space and `v ≠ 0` with
`Tp v = c • v` and `D v = v`, there is a multiset `A` with
`tr (heckeSeq Tp D p k n) = ∑_{γ ∈ A} γ ^ n` for every `n`, and `A` contains `{α, β}` for some `α`,
`β` with `α + β = c` and `α β = p ^ (k - 1)`. -/
theorem exists_multiset_trace_heckeSeq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Tp D : V →ₗ[ℂ] V) (hc : Commute Tp D) (p : ℕ) (k : ℤ) (c : ℂ)
    (v : V) (hv : v ≠ 0) (hTv : Tp v = c • v) (hDv : D v = v) :
    ∃ A : Multiset ℂ, (∀ n, LinearMap.trace ℂ V (heckeSeq Tp D p k n) = (A.map (· ^ n)).sum) ∧
      ∃ α β : ℂ, α + β = c ∧ α * β = (p : ℂ) ^ (k - 1) ∧ ({α, β} : Multiset ℂ) ≤ A := by
  have hD1 : D v = (1 : ℂ) • v := by rw [hDv, one_smul]
  set N := span ℂ {v} with hN
  obtain ⟨M, hM⟩ := exists_multiset_trace_aux p k (finrank ℂ (V ⧸ N)) (V := V ⧸ N) rfl
    (N.mapQ _ Tp (span_le_comap_of_eigen Tp hTv)) (N.mapQ _ D (span_le_comap_of_eigen D hD1))
    (commute_mapQ hc _ _)
  have hr : ∀ x : ℂ × ℂ, ∃ y : ℂ × ℂ, y.1 + y.2 = x.1 ∧ y.1 * y.2 = (p : ℂ) ^ (k - 1) * x.2 :=
    fun x => exists_roots _ x.1 x.2
  choose r hr1 hr2 using hr
  refine ⟨{(r (c, 1)).1, (r (c, 1)).2} +
    M.bind (fun x => ({(r x).1, (r x).2} : Multiset ℂ)), ?_, (r (c, 1)).1, (r (c, 1)).2,
    hr1 (c, 1), by simpa using hr2 (c, 1), Multiset.le_add_right _ _⟩
  intro n
  rw [trace_heckeSeq_split p k Tp D v hv c 1 hTv hD1 n, hM n,
    hsScalar_eq_pow_add_pow _ c 1 _ _ (hr1 (c, 1)) (hr2 (c, 1))]
  have key : (M.map fun x => hsScalar ((p : ℂ) ^ (k - 1)) x.1 x.2 n).sum =
      (M.map fun x => (r x).1 ^ n + (r x).2 ^ n).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl fun x _ =>
      hsScalar_eq_pow_add_pow _ x.1 x.2 _ _ (hr1 x) (hr2 x) n)
  rw [key]
  simp [Multiset.map_bind, Multiset.sum_bind]
  ring

end RamanujanPeterssonGeneral
