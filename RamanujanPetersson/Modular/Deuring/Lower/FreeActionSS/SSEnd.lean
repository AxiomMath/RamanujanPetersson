module

public import RamanujanPetersson.Modular.Deuring.Tate.SSEnd
public import RamanujanPetersson.Modular.Deuring.Bridge.Basic

/-!
# The endomorphism ring of a curve with `a_E² < 4q` as a commutative ring

For an elliptic curve `y² = x³ + ax + b` over a finite field `F` whose trace of Frobenius `a_E`
satisfies `a_E² < 4 #F`, the endomorphism ring is commutative. `SSEnd` is this endomorphism ring
with its commutative ring structure, the analogue of `TauCeti.OrdinaryEnd` for ordinary curves.

## Main definitions

* `SSHyp`: the hypothesis `a_E² < 4 #F`.
* `SSEnd`: the endomorphism ring, a commutative domain of characteristic zero.
* `SSEnd.ringEquiv`: its identification with `Hom E E`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The hypothesis `a² < 4 #F` on the trace of Frobenius `a` of the curve `shortW x.1 x.2`. -/
def SSHyp (x : F × F) [(shortW x.1 x.2).IsElliptic] : Prop :=
  (shortW x.1 x.2).frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ)

/-- The endomorphism ring of `shortW x.1 x.2`, a type synonym of `Hom` carrying the commutative
ring structure that exists under `SSHyp x`. -/
def SSEnd (x : F × F) [(shortW x.1 x.2).IsElliptic] (_h : SSHyp x) : Type _ :=
  Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine

namespace SSEnd

variable (x : F × F) [(shortW x.1 x.2).IsElliptic] (h : SSHyp x)

/-- Under `SSHyp x` the endomorphism ring of `shortW x.1 x.2` is commutative. -/
instance : CommRing (SSEnd x h) where
  toRing := inferInstanceAs (Ring (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))
  mul_comm := by
    dsimp only [SSEnd]
    exact SS.hom_mul_comm _ (SS.frobenius_notMem_range_of_sq_lt _ h)

/-- `SSEnd x h` is a domain. -/
instance : IsDomain (SSEnd x h) :=
  inferInstanceAs (IsDomain (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))

/-- `SSEnd x h` has characteristic zero. -/
instance : CharZero (SSEnd x h) :=
  inferInstanceAs (CharZero (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))

/-- The ring isomorphism (the identity) between `SSEnd x h` and the endomorphism ring `Hom` of
`shortW x.1 x.2`. -/
def ringEquiv : SSEnd x h ≃+* Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
  RingEquiv.refl _

end SSEnd

end RamanujanPetersson
