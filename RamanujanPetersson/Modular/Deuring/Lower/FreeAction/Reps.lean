module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.RepsAux

/-!
# Ideal classes of `End_F(E)` have representatives prime to `p`

For an ordinary elliptic curve `E` over a finite field of characteristic `p`, every class in the
class group of the endomorphism ring `O = TauCeti.OrdinaryEnd` is the class of an invertible
integral ideal `𝔞` with `#(O / 𝔞)` prime to `p`.

## Main results

* `exists_rep_coprime`: the representative `𝔞` of a given class.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- For an ordinary curve `shortW x.1 x.2` over a finite field of characteristic `p`, every class
`c` in the class group of `O = OrdinaryEnd hW` is `invClass 𝔞 h` for an invertible ideal `𝔞` of `O`
with `Nat.card (O ⧸ 𝔞)` prime to `p`. -/
theorem exists_rep_coprime (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (c : ClassGroup (OrdinaryEnd hW)) :
    ∃ (𝔞 : Ideal (OrdinaryEnd hW))
      (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW)))),
      invClass 𝔞 h = c ∧ (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p := by
  obtain ⟨Q⟩ := qord_ordinaryEnd (shortW x.1 x.2) hW
  obtain ⟨I, hI, hcls, hcop⟩ := Q.exists_invt_coprime p (Fact.out : p.Prime).pos c
  exact ⟨I, hI.isUnit, hcls, hcop⟩

end RamanujanPetersson
