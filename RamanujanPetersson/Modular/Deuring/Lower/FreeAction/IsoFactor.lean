module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.GeomKer
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Sep
public import RamanujanPetersson.Modular.Deuring.Waterhouse.Module
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential

/-!
# Factorisation through an isogeny of degree prime to `p`: the separable case

Over a finite field `F` of characteristic `p`: if `ψ₁ : A → B` is an isogeny of degree prime to
`p`, `ψ₂ : A → C` a separable isogeny, and `geomKer ψ₁ ≤ geomKer ψ₂`, then `ψ₂ = θ ∘ ψ₁` for an
isogeny `θ : B → C`. Consequently, if `φ : A → B` has degree prime to `p` and some `N` with
`(N : F) ≠ 0` kills `geomKer φ`, every endomorphism of `A` that kills `geomKer φ` factors through
`φ`. The action `act` of `Hom` on `Ω`-points, `Ω = F̄`, is additive and functorial.

## Main results

* `Waterhouse.exists_comp_of_geomKer_le_sep`: the factorisation `ψ₂ = θ ∘ ψ₁` for separable `ψ₂`.
* `Waterhouse.factor_of_sep`: a nonzero separable morphism killing `geomKer φ` factors through `φ`.
* `Waterhouse.factor_end`: an endomorphism killing `geomKer φ` factors through `φ`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Waterhouse

open TauCeti TauCeti.Isogeny
open scoped WeierstrassCurve

variable {F : Type*} [Field F] [Finite F] [DecidableEq (AlgebraicClosure F)]

/-- Let `F` be a finite field of characteristic `p`. If `ψ₁ : A → B` and `ψ₂ : A → C` are isogenies
with `ψ₁` of degree prime to `p`, `ψ₂` separable and `geomKer ψ₁ ≤ geomKer ψ₂`, then `θ ∘ ψ₁ = ψ₂`
for some isogeny `θ : B → C`. -/
theorem exists_comp_of_geomKer_le_sep {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (ψ₁ : Isogeny A.toAffine B.toAffine) (ψ₂ : Isogeny A.toAffine C.toAffine)
    (h₁ : Nat.Coprime ψ₁.degree p)
    (s₂ : Algebra.IsSeparable ψ₂.fieldPullback.fieldRange A.toAffine.FunctionField)
    (h : geomKer ψ₁ ≤ geomKer ψ₂) :
    ∃ θ : Isogeny B.toAffine C.toAffine, θ.comp ψ₁ = ψ₂ := by
  classical
  let ι := algebraMap F (AlgebraicClosure F)
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap ι.injective p
  have s₁ : Algebra.IsSeparable ψ₁.fieldPullback.fieldRange A.toAffine.FunctionField :=
    (inseparableDegree_eq_one_iff_isSeparable ψ₁).1 (inseparableDegree_eq_one_of_coprime ψ₁ h₁)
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

/-- Let `φ : A → B` be an isogeny of degree prime to `p = char F`. A nonzero separable
`β ∈ Hom(A, C)` that kills `geomKer φ` is `g ∘ φ` for some `g ∈ Hom(B, C)`. -/
theorem factor_of_sep {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine) (hφ : Nat.Coprime φ.degree p)
    (β : Hom A.toAffine C.toAffine) (hβ0 : β ≠ 0)
    (hs : Algebra.IsSeparable (Hom.toIsogeny hβ0).fieldPullback.fieldRange
      A.toAffine.FunctionField)
    (hk : ∀ P ∈ geomKer φ, act β P = 0) :
    ∃ g : Hom B.toAffine C.toAffine, β = g.comp (Hom.ofIsogeny φ) := by
  have hle : geomKer φ ≤ geomKer (Hom.toIsogeny hβ0) := by
    intro P hP
    change act (Hom.ofIsogeny (Hom.toIsogeny hβ0)) P = 0
    rw [Hom.ofIsogeny_toIsogeny hβ0]
    exact hk P hP
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le_sep φ (Hom.toIsogeny hβ0) hφ hs hle
  refine ⟨Hom.ofIsogeny θ, ?_⟩
  rw [Hom.ofIsogeny_comp_ofIsogeny, hθ, Hom.ofIsogeny_toIsogeny]

omit [Finite F] in
/-- The action on `Ω`-points respects subtraction of morphisms:
`act (f - g) P = act f P - act g P`. -/
theorem act_sub {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    (f g : Hom A.toAffine B.toAffine) (P : GeomPt A) : act (f - g) P = act f P - act g P := by
  change (Hom.pointMapHom ((f - g).map _)) P =
    (Hom.pointMapHom (f.map _)) P - (Hom.pointMapHom (g.map _)) P
  rw [Hom.map_sub, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.sub_pointMap]

omit [Finite F] in
/-- The identity morphism acts on `Ω`-points as the identity: `act (Hom.id A) P = P`. -/
theorem act_id (A : WeierstrassCurve F) [A.IsElliptic] (P : GeomPt A) :
    act (Hom.id A.toAffine) P = P := by
  change (Hom.pointMapHom ((Hom.id A.toAffine).map _)) P = P
  rw [Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]

/-- Let `φ : A → B` be an isogeny of degree prime to `p = char F`, and `N` a natural number with
`(N : F) ≠ 0` and `N • P = 0` for all `P ∈ geomKer φ`. Every endomorphism `β` of `A` that kills
`geomKer φ` is `g ∘ φ` for some `g ∈ Hom(B, A)`. -/
theorem factor_end {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine) (hφ : Nat.Coprime φ.degree p)
    (N : ℕ) (hN : (N : F) ≠ 0) (hNk : ∀ P ∈ geomKer φ, N • P = 0)
    (β : Hom A.toAffine A.toAffine) (hk : ∀ P ∈ geomKer φ, act β P = 0) :
    ∃ g : Hom B.toAffine A.toAffine, β = g.comp (Hom.ofIsogeny φ) := by
  classical
  have := Fintype.ofFinite F
  by_cases hβ : β.pullbackDifferential
      (WeierstrassCurve.Affine.invariantDifferential A.toAffine) = 0
  · have hs : (((-(N : ℤ) : ℤ)) : F) ≠ 0 := by simpa using hN
    have key : ∀ r : ℤ, ∃ g : Hom B.toAffine A.toAffine,
        r • β - (-(N : ℤ)) • Hom.id A.toAffine = g.comp (Hom.ofIsogeny φ) := fun r => by
      have hg0 := Hom.zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero hβ r (-(N : ℤ)) hs
      have := (Hom.isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero
        hβ r (-(N : ℤ)) hg0).2 hs
      refine factor_of_sep (p := p) φ hφ _ hg0 inferInstance (fun P hP => ?_)
      rw [act_sub, act_zsmul, act_zsmul, act_id, hk P hP]
      have := hNk P hP
      simp [natCast_zsmul, this]
    obtain ⟨g₁, h₁⟩ := key 1
    obtain ⟨g₂, h₂⟩ := key 0
    refine ⟨g₁ - g₂, ?_⟩
    rw [Hom.sub_comp, ← h₁, ← h₂]
    simp
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      exact hβ (by simp)
    have : Algebra.IsSeparable (Hom.toIsogeny hβ0).fieldPullback.fieldRange
        A.toAffine.FunctionField := by
      rw [isSeparable_iff_pullbackDifferential_ne_zero, ← Hom.pullbackDifferential_ofIsogeny,
        Hom.ofIsogeny_toIsogeny]
      exact hβ
    exact factor_of_sep (p := p) φ hφ β hβ0 inferInstance hk

end RamanujanPetersson.Waterhouse
