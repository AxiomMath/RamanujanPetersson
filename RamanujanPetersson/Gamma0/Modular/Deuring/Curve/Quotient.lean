module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Bridge
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Quotient

/-!
# The Vélu quotient `W/G` over `F`

Let `W` be an elliptic curve over a finite field `F` of characteristic `p` and `G` a finite
subgroup of `W(F̄)` of order prime to `p` that is stable under the Frobenius endomorphism. Vélu's
construction over a finite extension of `F` containing the points of `G`, followed by Galois
descent, gives an elliptic curve `W'` over `F` and an `F`-isogeny `W → W'` with geometric kernel
`G` and degree `#G`. This holds for every prime `p`.

## Main results

* `exists_quotientW`: the quotient curve `W'` and the isogeny `W → W'`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson TauCeti Waterhouse
open scoped WeierstrassCurve

/-- For an elliptic curve `W` over a finite field of characteristic `p` and a finite subgroup `G`
of `W(F̄)` of order prime to `p` that is stable under the Frobenius endomorphism, there are an
elliptic curve `W'` over `F` and an isogeny `φ : W → W'` with geometric kernel `G` and degree
`#G`. -/
theorem exists_quotientW {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq (AlgebraicClosure F)] {p : ℕ} [Fact p.Prime] [ExpChar F p]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (G : AddSubgroup (GeomPt W)) (hGfin : Finite G) (hGp : (Nat.card G).Coprime p)
    (hG : ∀ P ∈ G, act (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny W.toAffine)) P ∈ G) :
    ∃ (W' : WeierstrassCurve F) (_ : W'.IsElliptic) (φ : Isogeny W.toAffine W'.toAffine),
      geomKer φ = G ∧ φ.degree = Nat.card G := by
  classical
  haveI : CharP F p := by
    rcases ‹ExpChar F p› with _ | ⟨_, hc⟩
    · exact absurd (Fact.out : Nat.Prime 1) Nat.not_prime_one
    · assumption
  let Φ : AddSubgroup ((W⁄(AlgebraicClosure F)).toAffine.Point) := G
  haveI : Finite Φ := hGfin
  have hΦ : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ P ∈ Φ,
      Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ := fun σ =>
    galois_stable_of_frob_stable (p := p) W G hG σ
  obtain ⟨V₀, hV₀, ψ, hdeg, hinsep, hker⟩ :=
    exists_velu_descent (K := AlgebraicClosure F) W Φ hΦ
  haveI : Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (Isogeny.inseparableDegree_eq_one_iff_isSeparable ψ).1 hinsep
  haveI : Algebra.IsSeparable (ψ.map (algebraMap F (AlgebraicClosure F))).fieldPullback.fieldRange
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))).FunctionField :=
    Isogeny.isSeparable_map ψ _
  have hgk : geomKer ψ = G := by
    ext P
    rw [mem_geomKer_iff ψ P, hker]
    exact AddSubgroup.mem_map_iff_mem
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W⁄(AlgebraicClosure F)).toAffine).injective
  exact ⟨V₀, hV₀, ψ, hgk, hdeg⟩

end RamanujanPeterssonGeneral
