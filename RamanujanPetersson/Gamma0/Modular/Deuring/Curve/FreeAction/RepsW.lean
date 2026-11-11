module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.DefsW
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.RepsAux

/-!
# Every class of `Cl(O)` has an invertible integral ideal prime to `p`

Let `O` be the endomorphism ring of an ordinary elliptic curve over a finite field of
characteristic `p`, an order in an imaginary quadratic field whose conductor is prime to `p`. For a
class `c` and the finitely many primes `𝔭 ∣ p` of `O`, choose a representative `𝔟` and `β ∈ 𝔟⁻¹`
outside every `𝔭𝔟⁻¹` (Chinese remainder theorem); then `β𝔟` is an integral ideal in the class `c`
of norm prime to `p`.

## Main results

* `exists_rep_coprimeW`: every class of `Cl(O)` contains an invertible integral ideal of norm prime
  to `p`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- For an ordinary elliptic curve `W` over a finite field of characteristic `p`, every class `c`
of `ClassGroup (OrdinaryEnd hW)` is `invClass 𝔞` of an invertible integral ideal `𝔞` with `#(O/𝔞)`
prime to `p`. -/
theorem exists_rep_coprimeW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (c : ClassGroup (OrdinaryEnd hW)) :
    ∃ (𝔞 : Ideal (OrdinaryEnd hW))
      (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW)))),
      invClass 𝔞 h = c ∧ (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p := by
  obtain ⟨Q⟩ := qord_ordinaryEnd (W) hW
  obtain ⟨I, hI, hcls, hcop⟩ := Q.exists_invt_coprime p (Fact.out : p.Prime).pos c
  exact ⟨I, hI.isUnit, hcls, hcop⟩

end RamanujanPeterssonGeneral
