module

public import RamanujanPetersson.Modular.ES.TraceWAux

/-!
# Trace identities for linear maps

Trace identities over `ℂ`: the trace of a restriction to a submodule of a submodule; the trace of
an endomorphism `f` that maps `A` into `B` and `B` into `A`,
`tr f = tr(f | A ⊓ B) + tr(f | M / (A ⊔ B))`; the trace `c` on the line `M / ker λ` for a
surjective functional with `λ ∘ f = c λ`; and `tr g = tr(g | ker ψ) + tr f` for a surjection `ψ`
with `ψ ∘ g = f ∘ ψ`.

## Main results

* `trace_eq_inf_add_quot_trw`: `tr f = tr(f | A ⊓ B) + tr(f | M / (A ⊔ B))`.
* `trace_mapQ_of_functional_trw`: the trace on `M / ker λ` is `c`.
* `trace_eq_ker_add_trw`: `tr g = tr(g | ker ψ) + tr f`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Module LinearMap

/-- For `A ≤ B` both preserved by `f`, the trace of `f` on `A`, viewed as the submodule
`A.comap B.subtype` of `B`, equals the trace of `f` on `A`. -/
theorem trace_comap_eq_trw {E : Type*} [AddCommGroup E] [Module ℂ E] {A B : Submodule ℂ E}
    (hAB : A ≤ B) (f : E →ₗ[ℂ] E) (hB : ∀ x ∈ B, f x ∈ B) (hA : ∀ x ∈ A, f x ∈ A) :
    LinearMap.trace ℂ (A.comap B.subtype)
        ((f.restrict hB).restrict (p := A.comap B.subtype) (q := A.comap B.subtype)
          (fun x hx => hA x hx)) =
      LinearMap.trace ℂ A (f.restrict hA) := by
  let e : (A.comap B.subtype) ≃ₗ[ℂ] A := Submodule.comapSubtypeEquivOfLe hAB
  rw [← LinearMap.trace_conj' _ e]
  congr 1

/-- If `f` maps `A` into `B` and `B` into `A`, then
`tr f = tr(f | A ⊓ B) + tr(f | M / (A ⊔ B))`. -/
theorem trace_eq_inf_add_quot_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (A B : Submodule ℂ M) (f : M →ₗ[ℂ] M)
    (hAB : ∀ x ∈ A, f x ∈ B) (hBA : ∀ x ∈ B, f x ∈ A)
    (hK : A ⊔ B ≤ (A ⊔ B).comap f) (hC : ∀ x ∈ A ⊓ B, f x ∈ A ⊓ B) :
    LinearMap.trace ℂ M f =
      LinearMap.trace ℂ (A ⊓ B : Submodule ℂ M) (f.restrict hC) +
        LinearMap.trace ℂ (M ⧸ (A ⊔ B)) ((A ⊔ B).mapQ (A ⊔ B) f hK) := by
  rw [trace_eq_restrict_add_mapQ (A ⊔ B) f hK]
  congr 1
  set K := A ⊔ B with hKdef
  let A' : Submodule ℂ K := A.comap K.subtype
  let B' : Submodule ℂ K := B.comap K.subtype
  have hK' : ∀ x ∈ K, f x ∈ K := fun x hx => hK hx
  have hAB' : ∀ x ∈ A', f.restrict hK' x ∈ B' := fun x hx => hAB x hx
  have hBA' : ∀ x ∈ B', f.restrict hK' x ∈ A' := fun x hx => hBA x hx
  have htop : A' ⊔ B' = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    have : (⟨x, hx⟩ : K) = ⟨a, Submodule.mem_sup_left ha⟩ + ⟨b, Submodule.mem_sup_right hb⟩ :=
      Subtype.ext hab.symm
    rw [this]
    exact Submodule.add_mem_sup (show (⟨a, _⟩ : K) ∈ A' from ha) (show (⟨b, _⟩ : K) ∈ B' from hb)
  have hC' : ∀ x ∈ A' ⊓ B', f.restrict hK' x ∈ A' ⊓ B' := fun x hx => hC x hx
  have key := trace_inf_eq_trace A' B' (f.restrict hK') hAB' hBA' htop hC'
  have hle : A ⊓ B ≤ K := fun x hx => Submodule.mem_sup_left hx.1
  have hcomap : A' ⊓ B' = (A ⊓ B).comap K.subtype := by
    ext x; rfl
  rw [← key]
  let e : (A' ⊓ B' : Submodule ℂ K) ≃ₗ[ℂ] (A ⊓ B : Submodule ℂ M) :=
    (LinearEquiv.ofEq _ _ hcomap).trans (Submodule.comapSubtypeEquivOfLe hle)
  rw [← LinearMap.trace_conj' ((f.restrict hK').restrict hC') e]
  congr 1

/-- The trace on `M / ker λ` for a surjective functional with `λ ∘ f = c λ` is `c`. -/
theorem trace_mapQ_of_functional_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (l : M →ₗ[ℂ] ℂ) (hl : Function.Surjective l) (f : M →ₗ[ℂ] M) (c : ℂ)
    (hf : ∀ x, l (f x) = c * l x) (h : LinearMap.ker l ≤ (LinearMap.ker l).comap f) :
    LinearMap.trace ℂ (M ⧸ LinearMap.ker l) ((LinearMap.ker l).mapQ (LinearMap.ker l) f h) = c := by
  let e : (M ⧸ LinearMap.ker l) ≃ₗ[ℂ] ℂ := l.quotKerEquivOfSurjective hl
  rw [← LinearMap.trace_conj' _ e]
  have : (e : (M ⧸ LinearMap.ker l) →ₗ[ℂ] ℂ) ∘ₗ ((LinearMap.ker l).mapQ (LinearMap.ker l) f h) ∘ₗ
      (e.symm : ℂ →ₗ[ℂ] (M ⧸ LinearMap.ker l)) = c • LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, hx⟩ := hl z
    subst hx
    have : e.symm (l x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [this, e, hf]
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, this]
  simp

/-- For a surjective functional `λ` with `λ ∘ f = c λ` and a submodule `K = ker λ`, the trace of
`f` on `M ⧸ K` is `c`. -/
theorem trace_mapQ_of_functional_ker_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (l : M →ₗ[ℂ] ℂ) (hl : Function.Surjective l) (f : M →ₗ[ℂ] M) (c : ℂ)
    (hf : ∀ x, l (f x) = c * l x) (K : Submodule ℂ M) (hKe : K = LinearMap.ker l)
    (h : K ≤ K.comap f) : LinearMap.trace ℂ (M ⧸ K) (K.mapQ K f h) = c := by
  subst hKe
  exact trace_mapQ_of_functional_trw l hl f c hf h

/-- If `p = q`, the restrictions of `T` to `p` and to `q` have the same trace. -/
theorem trace_restrict_congr_trw {M : Type*} [AddCommGroup M] [Module ℂ M] {p q : Submodule ℂ M}
    (h : p = q) (T : M →ₗ[ℂ] M) (hp : ∀ x ∈ p, T x ∈ p) (hq : ∀ x ∈ q, T x ∈ q) :
    LinearMap.trace ℂ p (T.restrict hp) = LinearMap.trace ℂ q (T.restrict hq) := by
  subst h; rfl

/-- For a surjection `ψ : M → N` with `ψ ∘ g = f ∘ ψ`: `tr g = tr(g | ker ψ) + tr f`. -/
theorem trace_eq_ker_add_trw {M N : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] (ψ : M →ₗ[ℂ] N) (hψ : Function.Surjective ψ) (g : M →ₗ[ℂ] M)
    (f : N →ₗ[ℂ] N) (h : ∀ x, ψ (g x) = f (ψ x)) :
    LinearMap.trace ℂ M g =
      LinearMap.trace ℂ (LinearMap.ker ψ) (g.restrict (p := LinearMap.ker ψ) (q := LinearMap.ker ψ)
        (fun x hx => by
          simp only [LinearMap.mem_ker] at hx ⊢
          rw [h, hx, map_zero])) +
      LinearMap.trace ℂ N f := by
  have hk : LinearMap.ker ψ ≤ (LinearMap.ker ψ).comap g := fun x hx => by
    simp only [Submodule.mem_comap, LinearMap.mem_ker] at hx ⊢
    rw [h, hx, map_zero]
  rw [trace_eq_restrict_add_mapQ (LinearMap.ker ψ) g hk]
  congr 1
  let e : (M ⧸ LinearMap.ker ψ) ≃ₗ[ℂ] N := ψ.quotKerEquivOfSurjective hψ
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := hψ z
  have : e.symm (ψ x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp [e, LinearEquiv.conj_apply, this, h]

/-- The trace on a subsingleton module vanishes. -/
theorem trace_of_subsingleton_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [Subsingleton M]
    (f : M →ₗ[ℂ] M) : LinearMap.trace ℂ M f = 0 := by
  rw [Subsingleton.elim f 0, map_zero]

end RamanujanPeterssonGeneral
