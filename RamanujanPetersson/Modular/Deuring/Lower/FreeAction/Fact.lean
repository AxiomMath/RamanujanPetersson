module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.GeomKer
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Sep
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation

/-!
# Factorisation of isogenies of degree prime to `p` through geometric kernels

Over a finite field `F` of characteristic `p`, if `ψ₁ : A → B` and `ψ₂ : A → C` are isogenies of
degree prime to `p` with `geomKer ψ₁ ≤ geomKer ψ₂`, then `ψ₂ = θ ∘ ψ₁` for an isogeny `θ : B → C`
defined over `F`.

## Main results

* `Waterhouse.exists_comp_of_geomKer_le`: the factorisation `ψ₂ = θ ∘ ψ₁`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Waterhouse

open TauCeti TauCeti.Isogeny
open scoped WeierstrassCurve

variable {F : Type*} [Field F] [Finite F] [DecidableEq (AlgebraicClosure F)]

/-- Let `F` be a finite field of characteristic `p`. If `ψ₁ : A → B` and `ψ₂ : A → C` are isogenies
of degree prime to `p` with `geomKer ψ₁ ≤ geomKer ψ₂`, then `θ ∘ ψ₁ = ψ₂` for some isogeny
`θ : B → C`. -/
theorem exists_comp_of_geomKer_le {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (ψ₁ : Isogeny A.toAffine B.toAffine) (ψ₂ : Isogeny A.toAffine C.toAffine)
    (h₁ : Nat.Coprime ψ₁.degree p) (h₂ : Nat.Coprime ψ₂.degree p)
    (h : geomKer ψ₁ ≤ geomKer ψ₂) :
    ∃ θ : Isogeny B.toAffine C.toAffine, θ.comp ψ₁ = ψ₂ := by
  classical
  let ι := algebraMap F (AlgebraicClosure F)
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap ι.injective p
  have s₁ : Algebra.IsSeparable ψ₁.fieldPullback.fieldRange A.toAffine.FunctionField :=
    (inseparableDegree_eq_one_iff_isSeparable ψ₁).1 (inseparableDegree_eq_one_of_coprime ψ₁ h₁)
  have s₂ : Algebra.IsSeparable ψ₂.fieldPullback.fieldRange A.toAffine.FunctionField :=
    (inseparableDegree_eq_one_iff_isSeparable ψ₂).1 (inseparableDegree_eq_one_of_coprime ψ₂ h₂)
  have := isSeparable_map ψ₁ ι
  have := isSeparable_map ψ₂ ι
  have hcard : Nat.card (ψ₁.map ι).ker = (ψ₁.map ι).degree :=
    Isogeny.card_ker_eq_degree (ψ₁.map ι)
  have hk : (ψ₁.map ι).ker ≤ (ψ₂.map ι).ker := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).surjective Q
    rw [← mem_geomKer_iff ψ₁ P] at hQ
    rw [← mem_geomKer_iff ψ₂ P]
    exact h hQ
  obtain ⟨χ, hχ, huniq⟩ := (Isogeny.existsUnique_comp_eq_iff_ker_le hcard (ψ₂.map ι)).2 hk
  let χ' : Isogeny (B⁄(AlgebraicClosure F)).toAffine (C⁄(AlgebraicClosure F)).toAffine := χ
  let ψ₁m : Isogeny (A⁄(AlgebraicClosure F)).toAffine (B⁄(AlgebraicClosure F)).toAffine :=
    ψ₁.map ι
  let ψ₂m : Isogeny (A⁄(AlgebraicClosure F)).toAffine (C⁄(AlgebraicClosure F)).toAffine :=
    ψ₂.map ι
  have hχ' : χ'.comp ψ₁m = ψ₂m := hχ
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, χ'.galoisConj B C σ = χ' := by
    intro σ
    refine huniq _ ?_
    have h3 : (χ'.comp ψ₁m).galoisConj A C σ = ψ₂m.galoisConj A C σ := by rw [hχ']
    rw [Isogeny.galoisConj_comp, Isogeny.galoisConj_map_algebraMap A B ψ₁ σ,
      Isogeny.galoisConj_map_algebraMap A C ψ₂ σ] at h3
    exact h3
  obtain ⟨θ, hθ, -⟩ := (existsUnique_map_eq_iff_galoisFixed B C χ').2 hfix
  refine ⟨θ, ?_⟩
  obtain ⟨u, -, huu⟩ := (existsUnique_map_eq_iff_galoisFixed A C (ψ₂.map ι)).2
    (fun σ => Isogeny.galoisConj_map_algebraMap A C ψ₂ σ)
  have e1 : (θ.comp ψ₁).map ι = ψ₂.map ι := by rw [Isogeny.comp_map, hθ]; exact hχ'
  exact (huu _ e1).trans (huu _ rfl).symm

end RamanujanPetersson.Waterhouse
