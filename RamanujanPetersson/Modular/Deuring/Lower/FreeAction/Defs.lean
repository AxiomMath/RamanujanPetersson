module

public import RamanujanPetersson.Modular.Deuring.Waterhouse.Module
public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import Mathlib.RingTheory.ClassGroup.Basic

/-!
# The torsion of an ideal, the annihilator of a subgroup, and the class of an ideal

For an ordinary elliptic curve `E_x = shortW x.1 x.2` over a finite field `F`, the ring
`O = End_F(E_x)` (`TauCeti.OrdinaryEnd hW`) acts on `E_x(Ω)`, `Ω = F̄`, through
`Waterhouse.actEnd`.

## Main definitions

* `actO`: the action of `O` on `E_x(Ω)`.
* `torsionIdeal`: the `𝔞`-torsion `E_x[𝔞] = ⋂_{α ∈ 𝔞} ker α` of an ideal `𝔞` of `O`.
* `annOf`: the annihilator `{α ∈ O | α G = 0}` of a subgroup `G` of `E_x(Ω)`.
* `invClass`: the class in `ClassGroup R` of an invertible ideal of a domain `R`.

## Main results

* `act_mem_torsionIdeal`: `E_x[𝔞]` is stable under every endomorphism of `E_x`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- The action of `α ∈ O = End_F(E_x)` (`OrdinaryEnd hW`, `E_x` ordinary) on `E_x(Ω)`, `Ω = F̄`, as
an additive endomorphism. -/
def actO (x : F × F) [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p)
    (α : OrdinaryEnd hW) : AddMonoid.End (GeomPt (shortW x.1 x.2)) :=
  actEnd (shortW x.1 x.2) (OrdinaryEnd.ringEquiv hW α)

/-- `E_x[𝔞] = {P ∈ E_x(Ω) | α P = 0 for all α ∈ 𝔞}` for an ideal `𝔞` of `O = OrdinaryEnd hW`. -/
def torsionIdeal (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW)) :
    AddSubgroup (GeomPt (shortW x.1 x.2)) where
  carrier := {P | ∀ α ∈ 𝔞, actO x hW α P = 0}
  zero_mem' := fun α _ => map_zero _
  add_mem' := fun {P Q} hP hQ α hα => by rw [map_add, hP α hα, hQ α hα, add_zero]
  neg_mem' := fun {P} hP α hα => by rw [map_neg, hP α hα, neg_zero]

/-- The annihilator `Ann(G) = {α ∈ O | α P = 0 for all P ∈ G}` of a subgroup `G` of `E_x(Ω)`, an
ideal of `O = OrdinaryEnd hW`. -/
def annOf (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (G : AddSubgroup (GeomPt (shortW x.1 x.2))) :
    Ideal (OrdinaryEnd hW) where
  carrier := {α | ∀ P ∈ G, actO x hW α P = 0}
  zero_mem' := fun P _ => by simp [actO]
  add_mem' := fun {α β} hα hβ P hP => by
    have h1 := hα P hP
    have h2 := hβ P hP
    have e : actO x hW (α + β) P = actO x hW α P + actO x hW β P := by
      simp only [actO, map_add]; rfl
    change actO x hW (α + β) P = 0
    rw [e, h1, h2, add_zero]
  smul_mem' := fun c {α} hα P hP => by
    have h1 := hα P hP
    have e : actO x hW (c • α) P = actO x hW c (actO x hW α P) := by
      simp only [actO, smul_eq_mul, map_mul]; rfl
    change actO x hW (c • α) P = 0
    rw [e, h1, map_zero]

/-- The class in `ClassGroup R` of an ideal `𝔞` of a domain `R` that is invertible as a fractional
ideal. -/
def invClass {R : Type*} [CommRing R] [IsDomain R] (𝔞 : Ideal R)
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) : ClassGroup R :=
  ClassGroup.mk (K := FractionRing R) h.unit

omit [Fintype F] [DecidableEq F] [Fact p.Prime] in
/-- `E_x[𝔞]` is stable under every endomorphism `α` of `E_x`: `P ∈ E_x[𝔞]` implies `α P ∈ E_x[𝔞]`,
for an ideal `𝔞` of `O = OrdinaryEnd hW`. -/
theorem act_mem_torsionIdeal (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (α : Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    {P : GeomPt (shortW x.1 x.2)} (hP : P ∈ torsionIdeal x hW 𝔞) :
    act α P ∈ torsionIdeal x hW 𝔞 := by
  intro γ hγ
  set α' : OrdinaryEnd hW := (OrdinaryEnd.ringEquiv hW).symm α with hα'
  have e1 : act α = actO x hW α' := by
    simp only [actO, hα', RingEquiv.apply_symm_apply]; rfl
  have hm : ∀ a b : OrdinaryEnd hW, actO x hW (a * b) = actO x hW a * actO x hW b :=
    fun a b => by simp only [actO, map_mul]
  have e2 : (actO x hW γ * actO x hW α') P = (actO x hW α' * actO x hW γ) P := by
    rw [← hm, ← hm, mul_comm]
  change actO x hW γ (act α P) = 0
  rw [e1]
  have e3 : actO x hW γ (actO x hW α' P) = (actO x hW γ * actO x hW α') P := rfl
  have e4 : (actO x hW α' * actO x hW γ) P = actO x hW α' (actO x hW γ P) := rfl
  exact e3.trans (e2.trans (e4.trans (by rw [hP γ hγ]; exact (actO x hW α').map_zero)))

end RamanujanPetersson
