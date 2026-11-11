module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Defs
public import RamanujanPetersson.Modular.Deuring.Waterhouse.Module
public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import Mathlib.RingTheory.ClassGroup.Basic

/-!
# Torsion of an ideal and annihilator of a subgroup

For an ordinary elliptic curve `W` over a finite field `F`, the ring `O = End_F(W)`
(`TauCeti.OrdinaryEnd hW`) acts on the points of `W` over `Ω = F̄` (`Waterhouse.actEnd`).

## Main definitions

* `frobEndW W`: the Frobenius endomorphism `π` of `W`.
* `actOW W hW α`: the action of `α ∈ O` on `W(Ω)`.
* `torsionIdealW W hW 𝔞`: `W[𝔞] = ⋂_{α ∈ 𝔞} ker α`.
* `annOfW W hW G`: the ideal `{α ∈ O | α G = 0}`.

## Main results

* `act_mem_torsionIdealW`: `W[𝔞]` is stable under every endomorphism of `W`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson TauCeti TauCeti.Isogeny Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- The Frobenius endomorphism `π ∈ End_F(W)`. -/
def frobEndW {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom W.toAffine W.toAffine :=
  Hom.ofIsogeny (frobeniusIsogeny W.toAffine)

/-- The action of `α ∈ O = OrdinaryEnd hW` on the points of `W` over `Ω = F̄`. -/
def actOW (W : WeierstrassCurve F) [W.IsElliptic] (hW : (W).IsOrdinary p)
    (α : OrdinaryEnd hW) : AddMonoid.End (GeomPt (W)) :=
  actEnd (W) (OrdinaryEnd.ringEquiv hW α)

/-- `W[𝔞] = {P ∈ W(Ω) | α P = 0 for all α ∈ 𝔞}`. -/
def torsionIdealW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW)) :
    AddSubgroup (GeomPt (W)) where
  carrier := {P | ∀ α ∈ 𝔞, actOW W hW α P = 0}
  zero_mem' := fun α _ => map_zero _
  add_mem' := fun {P Q} hP hQ α hα => by rw [map_add, hP α hα, hQ α hα, add_zero]
  neg_mem' := fun {P} hP α hα => by rw [map_neg, hP α hα, neg_zero]

/-- `Ann(G) = {α ∈ O | α G = 0}`, an ideal of `O`. -/
def annOfW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (G : AddSubgroup (GeomPt (W))) :
    Ideal (OrdinaryEnd hW) where
  carrier := {α | ∀ P ∈ G, actOW W hW α P = 0}
  zero_mem' := fun P _ => by simp [actOW]
  add_mem' := fun {α β} hα hβ P hP => by
    have h1 := hα P hP
    have h2 := hβ P hP
    have e : actOW W hW (α + β) P = actOW W hW α P + actOW W hW β P := by
      simp only [actOW, map_add]; rfl
    show actOW W hW (α + β) P = 0
    rw [e, h1, h2, add_zero]
  smul_mem' := fun c {α} hα P hP => by
    have h1 := hα P hP
    have e : actOW W hW (c • α) P = actOW W hW c (actOW W hW α P) := by
      simp only [actOW, smul_eq_mul, map_mul]; rfl
    show actOW W hW (c • α) P = 0
    rw [e, h1, map_zero]

/-- `W[𝔞]` is stable under every endomorphism of `W`, since `O` is commutative. -/
theorem act_mem_torsionIdealW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (α : Isogeny.Hom (W).toAffine (W).toAffine)
    {P : GeomPt (W)} (hP : P ∈ torsionIdealW W hW 𝔞) :
    act α P ∈ torsionIdealW W hW 𝔞 := by
  intro γ hγ
  set α' : OrdinaryEnd hW := (OrdinaryEnd.ringEquiv hW).symm α with hα'
  have e1 : act α = actOW W hW α' := by
    simp only [actOW, hα', RingEquiv.apply_symm_apply]; rfl
  have hm : ∀ a b : OrdinaryEnd hW, actOW W hW (a * b) = actOW W hW a * actOW W hW b :=
    fun a b => by simp only [actOW, map_mul]
  have e2 : (actOW W hW γ * actOW W hW α') P = (actOW W hW α' * actOW W hW γ) P := by
    rw [← hm, ← hm, mul_comm]
  show actOW W hW γ (act α P) = 0
  rw [e1]
  have e3 : actOW W hW γ (actOW W hW α' P) = (actOW W hW γ * actOW W hW α') P := rfl
  have e4 : (actOW W hW α' * actOW W hW γ) P = actOW W hW α' (actOW W hW γ P) := rfl
  exact e3.trans (e2.trans (e4.trans (by rw [hP γ hγ]; exact (actOW W hW α').map_zero)))

end RamanujanPeterssonGeneral
