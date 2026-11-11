module

public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import RamanujanPetersson.Modular.Deuring.PrimForms
public import RamanujanPetersson.Modular.Deuring.Bridge.QuadBasis
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.EndomorphismField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

/-!
# The endomorphism order of an ordinary curve

For an ordinary `E = E_{a,b}` over `F = F_q` with trace `t`, `End_F(E)` (TauCeti's `Hom W W`) is an
order `O ⊇ ℤ[π]` in `ℚ(√(t² - 4q))` (TauCeti `OrdinaryEnd.order`, `finrank_hom_of_isOrdinary`). Its
*conductor relative to `ℤ[π]`* is `f = [O : ℤ[π]]`, and `disc O = (t² - 4q)/f²`. We show
`f² ∣ 4q - t²` and `#Oˣ = w((4q - t²)/f²)` (`w = 6, 4, 2`), and that the weighted number `H'(N)` of
primitive reduced forms of discriminant `-N` is `2 h(N)/w(N)`.

## Main definitions

* `EndF`: `End_F(E_{a,b})`, TauCeti's endomorphism ring of `shortW a b`.
* `frobEnd`: the Frobenius endomorphism `π ∈ End_F(E_{a,b})`.
* `endIndex`: the index `[End_F(E) : ℤ[π]]`.
* `primFormCount`: the number `h(N)` of primitive reduced forms `[a, b, c]` with `4ac - b² = N`.

## Main results

* `hurwitzPrim_eq`: `H'(N) = 2 h(N)/w(N)` for `N > 0`.
* `endIndex_spec`: for ordinary `E` over `F_{pⁿ}` with trace `t`, `f = [End_F(E) : ℤ[π]]` is
  positive, `f² ∣ 4pⁿ - t²`, and `#End_F(E)ˣ = w((4pⁿ - t²)/f²)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Finset

/-- `End_F(E_{a,b})`, TauCeti's endomorphism ring. -/
abbrev EndF {F : Type*} [Field F] (x : F × F) : Type _ :=
  TauCeti.Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine

/-- The Frobenius endomorphism `π ∈ End_F(E)`. -/
def frobEnd {F : Type*} [Field F] [Finite F] (x : F × F) : EndF x :=
  TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny _)

open scoped Classical in
/-- The index `[End_F(E) : ℤ[π]]` (the conductor of `End_F(E)` relative to `ℤ[π]`); `0` if `E` is
singular (then `End_F(E)` carries no ring structure). -/
def endIndex {F : Type*} [Field F] [Finite F] (x : F × F) : ℕ :=
  if _ : (shortW x.1 x.2).IsElliptic then
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ {frobEnd x})).toAddSubgroup.index
  else 0

/-- The number of primitive reduced forms `[a, b, c]` with `4ac - b² = N` (the class number of the
order of discriminant `-N`). -/
def primFormCount (N : ℤ) : ℕ :=
  #{x ∈ Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N |
    IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = N ∧
      Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1}

/-- `H'(N) = 2 h(N)/w(N)` for `N > 0`: the only primitive reduced forms with weight `≠ 1` are
`[1,1,1]` (`N = 3`) and `[1,0,1]` (`N = 4`). -/
theorem hurwitzPrim_eq (N : ℤ) (hN : 0 < N) :
    hurwitzPrim N = 2 * (primFormCount N : ℚ) / unitCount N := by
  by_cases h3 : N = 3
  · subst h3
    have e1 : hurwitzPrim 3 = 1 / 3 := by decide +kernel
    have e2 : primFormCount 3 = 1 := by decide +kernel
    rw [e1, e2]; norm_num [unitCount]
  by_cases h4 : N = 4
  · subst h4
    have e1 : hurwitzPrim 4 = 1 / 2 := by decide +kernel
    have e2 : primFormCount 4 = 1 := by decide +kernel
    rw [e1, e2]; norm_num [unitCount]
  have hu : (unitCount N : ℚ) = 2 := by simp [unitCount, h3, h4]
  have hw : ∀ x ∈ Finset.filter (fun x : ℤ × ℤ × ℤ => IsReducedForm x.1 x.2.1 x.2.2 ∧
      4 * x.1 * x.2.2 - x.2.1 ^ 2 = N ∧ Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1)
      (Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N),
      hurwitzWeight x.1 x.2.1 x.2.2 = 1 := by
    rintro ⟨a, b, c⟩ hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨-, hred, hdisc, hg⟩ := hx
    dsimp only at hred hdisc hg ⊢
    have ha := hred.1
    unfold hurwitzWeight
    split_ifs with c1 c2
    · exfalso
      obtain ⟨h1, h2⟩ := c1
      subst h1; subst h2
      simp only [Int.gcd_self, Nat.cast_natAbs, Int.cast_abs, Int.cast_eq] at hg
      rw [abs_of_pos ha, Int.gcd_self] at hg
      have : a = 1 := by omega
      subst this; apply h3; linarith
    · exfalso
      obtain ⟨h1, h2⟩ := c2
      subst h1; subst h2
      simp only [Int.gcd_zero, Nat.cast_natAbs, Int.cast_abs, Int.cast_eq] at hg
      rw [abs_of_pos ha, Int.gcd_self] at hg
      have : a = 1 := by omega
      subst this; apply h4; linarith
    · rfl
  rw [hu, hurwitzPrim, Finset.sum_congr rfl hw, primFormCount]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- Structure of `End_F(E)` for an ordinary `E = E_{a,b}` over `F_{pⁿ}` (`p ≥ 5`) with trace `t`
(`p ∤ t`): the index `f = [End_F(E) : ℤ[π]]` is positive, `f² ∣ 4pⁿ - t²`, and
`#End_F(E)ˣ = unitCount ((4pⁿ - t²)/f²)`. -/
theorem endIndex_spec (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) [(shortW x.1 x.2).IsElliptic]
    (_hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2)) :
    0 < endIndex x ∧
      ((endIndex x : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) ∧
      Nat.card (EndF x)ˣ =
        unitCount ((4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) / (endIndex x : ℤ) ^ 2) := by
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have htr : traceFrob (shortW x.1 x.2) = (shortW x.1 x.2).frobeniusTrace :=
    traceFrob_eq_frobeniusTrace _
  have hW : (shortW x.1 x.2).IsOrdinary p := by
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← htr]; exact hpt
  have hend : endIndex x =
      (Subalgebra.toSubmodule
        (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic)]
  rw [hend]
  set t := traceFrob (shortW x.1 x.2) with ht
  have hdisc : t ^ 2 < 4 * (p : ℤ) ^ n := by
    have hle : t ^ 2 ≤ 4 * (p : ℤ) ^ n := by
      have := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card (W := shortW x.1 x.2)
      rw [hcard] at this; rw [htr]; exact_mod_cast this
    refine lt_of_le_of_ne hle fun h => hpt ?_
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact Int.Prime.dvd_pow' (p := p) Fact.out this
  have h' : frobEnd x * frobEnd x = (t : EndF x) * frobEnd x - ((p ^ n : ℕ) : EndF x) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      (shortW x.1 x.2).toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    unfold frobEnd
    rw [h, ← htr, zsmul_eq_mul, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  let ε := TauCeti.OrdinaryEnd.ringEquiv hW
  have hπ : (ε.symm (frobEnd x)) ^ 2 =
      (t : TauCeti.OrdinaryEnd hW) * ε.symm (frobEnd x) -
        (((p ^ n : ℕ) : ℤ) : TauCeti.OrdinaryEnd hW) := by
    apply ε.injective
    simp only [map_pow, map_sub, map_mul, map_intCast, RingEquiv.apply_symm_apply]
    rw [sq]; push_cast at h' ⊢; exact h'
  have hrank := TauCeti.OrdinaryEnd.finrank_eq_two hW
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := TauCeti.OrdinaryEnd hW) hrank (ε.symm (frobEnd x)) t ((p ^ n : ℕ) : ℤ)
      hπ (by push_cast; exact hdisc)
  have hind : (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index = c.natAbs := by
    have := index_adjoin_ringEquiv ε (ε.symm (frobEnd x))
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]; exact hidx
  rw [hind]
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
  have hsq : ((c.natAbs : ℕ) : ℤ) ^ 2 = c ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have hq' : (4 * (p : ℤ) ^ n - t ^ 2) = c ^ 2 * (4 * m - s ^ 2) := by
    have := hdq; push_cast at this; exact this
  refine ⟨hcpos, ?_, ?_⟩
  · rw [hsq, hq']; exact dvd_mul_right _ _
  · rw [hsq, hq', Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hc)]
    have := card_units_quadOrder (R := TauCeti.OrdinaryEnd hW) ω s m hω hN hb
    rw [← this]
    exact Nat.card_congr (Units.mapEquiv ε.toMulEquiv).toEquiv.symm

end RamanujanPetersson
