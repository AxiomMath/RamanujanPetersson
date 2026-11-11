module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.RepsAux

/-!
# Ideal classes of the endomorphism ring have representatives prime to `p`

For an elliptic curve `E` over a finite field of characteristic `p` with `a_E² < 4q`, every class
in the class group of the endomorphism ring `O = SSEnd` is the class of an invertible integral
ideal `𝔞` with `#(O / 𝔞)` prime to `p`.

## Main results

* `FSS.exists_rep_coprime`: the representative `𝔞` of a given class.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace FSS

open TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

omit [DecidableEq F] [DecidableEq (AlgebraicClosure F)] [ExpChar F p] in
/-- For the curve `shortW x.1 x.2` with `a² < 4 #F` (`SSHyp x`) over a finite field of
characteristic `p`, every class `c` in the class group of `O = SSEnd x hW` is `invClass 𝔞 h` for an
invertible ideal `𝔞` of `O` with `Nat.card (O ⧸ 𝔞)` prime to `p`. -/
theorem exists_rep_coprime (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (c : ClassGroup (SSEnd x hW)) :
    ∃ (𝔞 : Ideal (SSEnd x hW))
      (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
        (FractionRing (SSEnd x hW)))),
      invClass 𝔞 h = c ∧ (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p := by
  classical
  obtain ⟨Q⟩ := qord_ssEnd x hW
  obtain ⟨I, hI, hcls, hcop⟩ := Q.exists_invt_coprime p (Fact.out : p.Prime).pos c
  exact ⟨I, hI.isUnit, hcls, hcop⟩

end FSS

end RamanujanPetersson
