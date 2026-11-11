module

public import RamanujanPetersson.Modular.Deuring.Waterhouse.Module
public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.SSEnd
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Defs

/-!
# The torsion of an ideal and the annihilator of a subgroup, for `a_E² < 4q`

For an elliptic curve `E_x = shortW x.1 x.2` over a finite field `F` with `a_{E_x}² < 4q`,
`q = #F`, the ring `O = End_F(E_x)` (`SSEnd x hW`) acts on `E_x(Ω)`, `Ω = F̄`, through
`Waterhouse.actEnd`.

## Main definitions

* `FSS.actO`: the action of `O` on `E_x(Ω)`.
* `FSS.torsionIdeal`: the `𝔞`-torsion `E_x[𝔞] = ⋂_{α ∈ 𝔞} ker α` of an ideal `𝔞` of `O`.
* `FSS.annOf`: the annihilator `{α ∈ O | α G = 0}` of a subgroup `G` of `E_x(Ω)`.

## Main results

* `FSS.act_mem_torsionIdeal`: `E_x[𝔞]` is stable under every endomorphism of `E_x`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace FSS

open TauCeti TauCeti.Isogeny Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- The action of `α ∈ O = End_F(E_x)` (`SSEnd x hW`, `a_{E_x}² < 4q`) on `E_x(Ω)`, `Ω = F̄`, as an
additive endomorphism. -/
def actO (x : F × F) [(shortW x.1 x.2).IsElliptic] (hW : SSHyp x)
    (α : SSEnd x hW) : AddMonoid.End (GeomPt (shortW x.1 x.2)) :=
  actEnd (shortW x.1 x.2) (SSEnd.ringEquiv x hW α)

/-- `E_x[𝔞] = {P ∈ E_x(Ω) | α P = 0 for all α ∈ 𝔞}` for an ideal `𝔞` of `O = SSEnd x hW`. -/
def torsionIdeal (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW)) :
    AddSubgroup (GeomPt (shortW x.1 x.2)) where
  carrier := {P | ∀ α ∈ 𝔞, actO x hW α P = 0}
  zero_mem' := fun α _ => map_zero _
  add_mem' := fun {P Q} hP hQ α hα => by rw [map_add, hP α hα, hQ α hα, add_zero]
  neg_mem' := fun {P} hP α hα => by rw [map_neg, hP α hα, neg_zero]

/-- The annihilator `Ann(G) = {α ∈ O | α P = 0 for all P ∈ G}` of a subgroup `G` of `E_x(Ω)`, an
ideal of `O = SSEnd x hW`. -/
def annOf (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (G : AddSubgroup (GeomPt (shortW x.1 x.2))) :
    Ideal (SSEnd x hW) where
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

omit [DecidableEq F] in
/-- `E_x[𝔞]` is stable under every endomorphism `α` of `E_x`: `P ∈ E_x[𝔞]` implies `α P ∈ E_x[𝔞]`,
for an ideal `𝔞` of `O = SSEnd x hW`. -/
theorem act_mem_torsionIdeal (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW))
    (α : Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    {P : GeomPt (shortW x.1 x.2)} (hP : P ∈ torsionIdeal x hW 𝔞) :
    act α P ∈ torsionIdeal x hW 𝔞 := by
  intro γ hγ
  set α' : SSEnd x hW := (SSEnd.ringEquiv x hW).symm α with hα'
  have e1 : act α = actO x hW α' := by
    simp only [actO, hα', RingEquiv.apply_symm_apply]; rfl
  have hm : ∀ a b : SSEnd x hW, actO x hW (a * b) = actO x hW a * actO x hW b :=
    fun a b => by simp only [actO, map_mul]
  have e2 : (actO x hW γ * actO x hW α') P = (actO x hW α' * actO x hW γ) P := by
    rw [← hm, ← hm, mul_comm]
  change actO x hW γ (act α P) = 0
  rw [e1]
  have e3 : actO x hW γ (actO x hW α' P) = (actO x hW γ * actO x hW α') P := rfl
  have e4 : (actO x hW α' * actO x hW γ) P = actO x hW α' (actO x hW γ P) := rfl
  exact e3.trans (e2.trans (e4.trans (by rw [hP γ hγ]; exact (actO x hW α').map_zero)))

end FSS

end RamanujanPetersson
