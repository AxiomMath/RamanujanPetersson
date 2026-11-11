module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.TorsionGeom
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The torsion `E[𝔞]` of an invertible ideal prime to `p`

Let `E : y² = x³ + ax + b` be an ordinary elliptic curve over a finite field of characteristic
`p ≥ 5`, and `O = TauCeti.OrdinaryEnd` its endomorphism ring. For an invertible ideal `𝔞` of `O`
with `#(O / 𝔞)` prime to `p`, the `𝔞`-torsion `E[𝔞]` has `#(O / 𝔞)` geometric points, and its
annihilator in `O` is `𝔞`.

## Main results

* `natCard_cast_quot_eq_zero`: `#(R / I) = 0` in `R / I` when `R / I` is finite.
* `card_torsionIdeal`: `#E[𝔞] = #(O / 𝔞)`.
* `annOf_torsionIdeal`: the annihilator of `E[𝔞]` is `𝔞`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti Waterhouse

variable {F : Type*} [Field F] [Finite F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- For an ideal `I` of a commutative ring `R` with `R ⧸ I` finite, `Nat.card (R ⧸ I)` is `0` in
`R ⧸ I`. -/
theorem natCard_cast_quot_eq_zero {R : Type*} [CommRing R] (I : Ideal R) [Finite (R ⧸ I)] :
    (Nat.card (R ⧸ I) : R ⧸ I) = 0 := by
  have := Fintype.ofFinite (R ⧸ I)
  have h := card_nsmul_eq_zero (G := R ⧸ I) (x := 1)
  rw [← Nat.card_eq_fintype_card, nsmul_one] at h
  exact h

/-- For an ordinary curve `shortW x.1 x.2` over a finite field of characteristic `p ≥ 5` and an
invertible ideal `𝔞` of `O = OrdinaryEnd hW` with `Nat.card (O ⧸ 𝔞)` prime to `p`,
`Nat.card (torsionIdeal x hW 𝔞) = Nat.card (O ⧸ 𝔞)`. -/
theorem card_torsionIdeal (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (_h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hcop : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p) :
    Nat.card (torsionIdeal x hW 𝔞) = Nat.card (OrdinaryEnd hW ⧸ 𝔞) := by
  classical
  obtain ⟨Q⟩ := nonempty_qBasis_ordinaryEnd (shortW x.1 x.2) hW
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hcop
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hcop)
  have : NeZero (Nat.card (OrdinaryEnd hW ⧸ 𝔞)) := ⟨hN0⟩
  have : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  obtain ⟨e, he⟩ := exists_torsion_equiv hp5 x hW Q N hcop
  have hmem := mem_torsionIdeal_iff x hW N e he 𝔞 hN𝔞
  refine Eq.trans ?_ (card_ann Q N 𝔞 hN𝔞)
  let g : {z : QuotN N (O := OrdinaryEnd hW) //
      ∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z = 0} →
      torsionIdeal x hW 𝔞 := fun z => ⟨(e z.1).1, (hmem _).2 ⟨z.1, z.2, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun z z' hzz => ?_, fun R => ?_⟩
    · have h1 : (e z.1).1 = (e z'.1).1 := congrArg (fun r : torsionIdeal x hW 𝔞 => r.1) hzz
      exact Subtype.ext (e.injective (Subtype.ext h1))
    · obtain ⟨z, hz, hzR⟩ := (hmem R.1).1 R.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzR⟩
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

/-- For an ordinary curve `shortW x.1 x.2` over a finite field of characteristic `p ≥ 5` and an
invertible ideal `𝔞` of `O = OrdinaryEnd hW` with `Nat.card (O ⧸ 𝔞)` prime to `p`, the annihilator
of the `𝔞`-torsion is `𝔞`: `annOf x hW (torsionIdeal x hW 𝔞) = 𝔞`. -/
theorem annOf_torsionIdeal (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (_h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hcop : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p) :
    annOf x hW (torsionIdeal x hW 𝔞) = 𝔞 := by
  classical
  obtain ⟨Q⟩ := nonempty_qBasis_ordinaryEnd (shortW x.1 x.2) hW
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hcop
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hcop)
  have : NeZero (Nat.card (OrdinaryEnd hW ⧸ 𝔞)) := ⟨hN0⟩
  have : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  obtain ⟨e, he⟩ := exists_torsion_equiv hp5 x hW Q N hcop
  have hmem := mem_torsionIdeal_iff x hW N e he 𝔞 hN𝔞
  have e0 : (e 0 : GeomPt (shortW x.1 x.2)) = 0 := by
    have := he 0 0
    rw [map_zero, zero_mul] at this
    rw [this]
    simp only [actO, map_zero]; rfl
  have einj : ∀ z, (e z : GeomPt (shortW x.1 x.2)) = 0 → z = 0 := fun z hz =>
    e.injective (Subtype.ext (hz.trans e0.symm))
  ext α
  have key : α ∈ annOf x hW (torsionIdeal x hW 𝔞) ↔
      ∀ z : QuotN N (O := OrdinaryEnd hW),
        (∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z = 0) →
          Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) α * z = 0 := by
    constructor
    · intro hα z hz
      apply einj
      rw [he]
      exact hα _ ((hmem _).2 ⟨z, hz, rfl⟩)
    · intro hα R hR
      obtain ⟨z, hz, rfl⟩ := (hmem R).1 hR
      rw [← he, hα z hz]
      exact e0
  rw [key, ann_ann Q N 𝔞 (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) α)]
  have hle : (nIdeal N : Ideal (OrdinaryEnd hW)) ≤ 𝔞 := by
    rw [Ideal.span_le]; simpa using hN𝔞
  constructor
  · intro h
    obtain ⟨a, ha, haα⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h
    rw [Ideal.Quotient.eq] at haα
    have := hle (Ideal.neg_mem_iff _ |>.2 haα)
    have h2 : α = a - (a - α) := by ring
    rw [h2]
    exact 𝔞.sub_mem ha (hle haα)
  · intro h
    exact Ideal.mem_map_of_mem _ h

end RamanujanPetersson
