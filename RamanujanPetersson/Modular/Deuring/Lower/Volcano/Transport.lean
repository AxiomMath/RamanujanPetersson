module

public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Quotient
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.EndRing
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Iso

/-!
# Subgroups stable under the endomorphism ring

A subgroup `G` of the geometric points of `E_x` is `EndStable` if every `F`-endomorphism of `E_x`
maps it into itself. Such a subgroup is stable under the Frobenius endomorphism.

## Main definitions

* `EndStable`: stability of `G` under `End_F(E_x)`.

## Main results

* `frob_mem_of_endStable`: an `EndStable` subgroup is stable under the Frobenius endomorphism.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- The subgroup `G` of the geometric points of `E_x` is mapped into itself by every
`α ∈ End_F(E_x)`. -/
def EndStable (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (G : AddSubgroup (GeomPt (shortW x.1 x.2))) : Prop :=
  ∀ α : EndF x, ∀ P ∈ G, act α P ∈ G

omit [Fintype F] [DecidableEq F] in
/-- A subgroup `G` of the geometric points of `E_x` that is stable under `End_F(E_x)` is stable
under the Frobenius endomorphism. -/
theorem frob_mem_of_endStable [Finite F] (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (G : AddSubgroup (GeomPt (shortW x.1 x.2))) (hG : EndStable x G) :
    ∀ P ∈ G, act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine)) P ∈ G :=
  fun P hP => hG _ P hP

end RamanujanPetersson
