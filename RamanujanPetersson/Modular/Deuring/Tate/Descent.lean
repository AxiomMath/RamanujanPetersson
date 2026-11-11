module

public import RamanujanPetersson.Modular.Deuring.Tate.Action
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
public import RamanujanPetersson.Modular.Deuring.Tate.DescentSep
public import RamanujanPetersson.Modular.Deuring.Tate.DescentGalois

/-!
# Saturation: an endomorphism killing `E[N]` is divisible by `N`

Let `E` be an elliptic curve over a finite field `F` and `N ≠ 0` in `F`. Over `F̄` (separably
closed, `N` invertible) `[N]` is separable with `#ker = N² = deg`, so by the factorisation theorem
(`TauCeti.Isogeny.existsUnique_comp_eq_iff_ker_le`) an endomorphism `ψ` with `E[N] ⊆ ker ψ` is
`γ̄ ∘ [N]` for a unique `γ̄`. Uniqueness makes `γ̄` Galois-invariant (`ψ` and `[N]` are defined
over `F`), so it descends (`TauCeti.Isogeny.existsUnique_map_eq_iff_galoisFixed`) to
`γ ∈ End_F(E)`, and `β = N • γ` by injectivity of base change (`TauCeti.Isogeny.Hom.map_inj`).
Equivalently, `End_F(E)/N End_F(E) → End(E[N])` is injective.

## Main results

* `exists_eq_comp_mulBy_of_torsion_le_ker`: over `F̄`, an endomorphism killing `E[N]` factors
  uniquely through `[N]`.
* `exists_eq_nsmul_of_torsion_pointMap_eq_zero`: an `F`-rational endomorphism killing `E(F̄)[N]` is
  `N` times an `F`-rational endomorphism.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

/-- Right cancellation by a nonzero endomorphism `f` of an elliptic curve: `g₁ ∘ f = g₂ ∘ f`
implies `g₁ = g₂`. -/
theorem hom_comp_right_cancel {K : Type*} [Field K] {V : WeierstrassCurve.Affine K}
    [V.IsElliptic] {f : Hom V V} (hf : f ≠ 0) {g₁ g₂ : Hom V V}
    (h : g₁.comp f = g₂.comp f) : g₁ = g₂ := by
  have : (g₁ - g₂).comp f = 0 := by rw [Hom.sub_comp, h, sub_self]
  rcases Hom.comp_eq_zero_iff.1 this with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 hf

variable {F : Type*} [Field F] [Finite F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

omit [Finite F] [DecidableEq F] in
/-- Let `N ≠ 0` in `F̄`. An endomorphism `ψ` of the base change of `W` to `F̄` that kills
`E(F̄)[N]` factors as `ψ = γ ∘ [N]` for a unique endomorphism `γ`. -/
theorem exists_eq_comp_mulBy_of_torsion_le_ker
    (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) (hN : (N : AlgebraicClosure F) ≠ 0)
    (ψ : Hom (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))))
    (h : ∀ P : EPts W, N • P = 0 → ψ.pointMap P = 0) :
    ∃! γ : Hom (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))),
      ψ = γ.comp (((N : ℕ) : ℤ) • Hom.id _) := by
  have hN0 : ((N : ℕ) : ℤ) ≠ 0 := by
    intro h0
    apply hN
    have : N = 0 := by exact_mod_cast h0
    simp [this]
  obtain ⟨γ, hγ⟩ := exists_hom_comp_mulBy_eq (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
    N hN hN0 ψ h
  refine ⟨γ, hγ, fun γ' hγ' => ?_⟩
  have hne : (((N : ℕ) : ℤ) • Hom.id (W.toAffine.map (algebraMap F (AlgebraicClosure F)))) ≠ 0 := by
    rw [← ofIsogeny_mulByIntIsogenyOfNeZero' _ _ hN0]
    exact Hom.ofIsogeny_ne_zero _
  exact hom_comp_right_cancel hne (hγ'.symm.trans hγ)

omit [DecidableEq F] in
/-- Saturation of `End_F(E)` at `N`: if `N ≠ 0` in `F̄` and `β ∈ End_F(E)` kills `E(F̄)[N]`, then
`β = N • γ` for some `γ ∈ End_F(E)`. -/
theorem exists_eq_nsmul_of_torsion_pointMap_eq_zero
    (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) (hN : (N : AlgebraicClosure F) ≠ 0)
    (β : Hom W.toAffine W.toAffine) (h : ∀ P : EPts W, N • P = 0 → endAct W β P = 0) :
    ∃ γ : Hom W.toAffine W.toAffine, β = N • γ := by
  classical
  have hN0 : ((N : ℕ) : ℤ) ≠ 0 := by
    intro h0
    apply hN
    have : N = 0 := by exact_mod_cast h0
    simp [this]
  obtain ⟨γK, hγK, -⟩ := exists_eq_comp_mulBy_of_torsion_le_ker W N hN
    (β.map (algebraMap F (AlgebraicClosure F))) (fun P hP => by
      rw [← endAct_apply]; exact h P hP)
  obtain ⟨γ, hγ⟩ := exists_hom_map_eq_of_comp_mulBy W ((N : ℕ) : ℤ) hN0 β γK hγK
  refine ⟨γ, Hom.map_injective (algebraMap F (AlgebraicClosure F)) ?_⟩
  change β.map (algebraMap F (AlgebraicClosure F)) = (N • γ).map (algebraMap F (AlgebraicClosure F))
  rw [hγK, ← hγ, ← natCast_zsmul γ N, Hom.map_zsmul, Hom.comp_zsmul, Hom.comp_id]

end RamanujanPetersson
