module

public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import RamanujanPetersson.Modular.Deuring.Tate.LocalTateSS
public import Mathlib.RingTheory.ClassGroup.Basic
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Reps
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Torsion
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.EndRing
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Iso
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Quotient
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Iso

/-!
# The free action of `Cl(O)` on curves of given trace, for `a_E² < 4q`

The analogue of `card_classGroup_le` for an elliptic short curve `E_x = shortW x.1 x.2` over a
finite field `F` of characteristic `p ≥ 5` whose trace satisfies `a_{E_x}² < 4q`, `q = #F`, in
place of ordinariness. Then `O = End_F(E_x)` is commutative (`commEnd`), and, up to
`F`-isomorphism, at least `#Cl(O)` curves of trace `a_{E_x}` have the index of `E_x`.

## Main results

* `card_classGroup_le_of_sq_lt`: if every nonsingular short curve of trace `a_{E_x}` is, up to
  `scaleAB`, in `X`, and no two distinct elements of `X` are related by `scaleAB`, then
  `#Cl(End_F(E_x)) ≤ #{z ∈ X | endIndex z = endIndex x}`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Finset

/-- If `scaleAB u z = y` and `4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0`, then
`4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0`. -/
theorem nonsing_of_scaleAB {F : Type*} [Field F] (z y : F × F) (u : Fˣ) (h : scaleAB u z = y)
    (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0) : 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0 := by
  intro h0
  apply hy
  rw [← h]
  simp only [scaleAB]
  linear_combination ((u : F) ^ 12) * h0

/-- Let `F` be a finite field of characteristic `p ≥ 5` and `E_x` an elliptic short curve over `F`
with `4a³ + 27b² ≠ 0` for `x = (a, b)` and `a_{E_x}² < 4 #F`. Let `X` be a finite set of pairs such
that every nonsingular `E_y` of trace `a_{E_x}` satisfies `scaleAB u z = y` for some `z ∈ X` and
`u`, and no two distinct elements of `X` are related by `scaleAB`. Then
`#Cl(End_F(E_x)) ≤ #{z ∈ X | endIndex z = endIndex x}`, for the commutative ring structure
`commEnd` on `End_F(E_x)`. -/
theorem card_classGroup_le_of_sq_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) (x : F × F)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) [(shortW x.1 x.2).IsElliptic]
    (ht : (shortW x.1 x.2).frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ))
    (X : Finset (F × F))
    (hcomplete : ∀ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) →
      ∃ z ∈ X, ∃ u : Fˣ, scaleAB u z = y)
    (_hdist : ∀ z ∈ X, ∀ w ∈ X, ∀ u : Fˣ, scaleAB u z = w → z = w) :
    letI := commEnd (shortW x.1 x.2) ht
    Nat.card (ClassGroup (TauCeti.Isogeny.Hom (shortW x.1 x.2).toAffine
        (shortW x.1 x.2).toAffine)) ≤
      Finset.card (X.filter fun z => endIndex z = endIndex x) := by
  classical
  have hW : SSHyp x := by unfold SSHyp; rwa [Nat.card_eq_fintype_card]
  have : ExpChar F p := ExpChar.prime Fact.out
  have hp2 : 2 < p := by omega
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 2).1 h2)
    omega
  have h3 : (3 : F) ≠ 0 := by
    intro h
    have h2 : ((3 : ℕ) : F) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 3).1 h2)
    omega
  choose 𝔞 h𝔞 hcl hcop using fun c => FSS.exists_rep_coprime (p := p) x hW c
  have hcard : ∀ c, Nat.card (FSS.torsionIdeal x hW (𝔞 c)) = Nat.card (SSEnd x hW ⧸ 𝔞 c) :=
    fun c => FSS.card_torsionIdeal hp5 x hW (𝔞 c) (h𝔞 c) (hcop c)
  have hfin : ∀ c, Finite (FSS.torsionIdeal x hW (𝔞 c)) := fun c => by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard c]
    intro h0
    have := hcop c
    rw [h0, Nat.coprime_zero_left] at this
    exact (Fact.out : p.Prime).one_lt.ne' this
  choose y hy φ hker using fun c =>
    exists_quotient hp5 h2 x hx (FSS.torsionIdeal x hW (𝔞 c)) (hfin c)
      (by rw [hcard c]; exact hcop c)
      (fun P hP => FSS.act_mem_torsionIdeal x hW (𝔞 c) _ hP)
  have hell : ∀ c, (shortW (y c).1 (y c).2).IsElliptic := fun c =>
    shortW_isElliptic h2 _ _ (hy c)
  have hrep : ∀ c, ∃ z ∈ X, ∃ u : Fˣ, scaleAB u z = y c := fun c =>
    hcomplete (y c) (hy c) (traceFrob_eq_of_isogeny x (y c) (φ c))
  choose z hzX u hu using hrep
  have hidx : ∀ c, endIndex (z c) = endIndex x := fun c =>
    (endIndex_eq_of_scaleAB (z c) (y c) (u c) (hu c)
      (nonsing_of_scaleAB _ _ _ (hu c) (hy c))).trans
      (FSS.endIndex_quotient hp5 x (y c) hW (𝔞 c) (h𝔞 c) (hcop c) (φ c) (hker c).1
        (by rw [(hker c).2, hcard c]; exact hcop c))
  let Φ : ClassGroup (SSEnd x hW) → {w // w ∈ X.filter fun w => endIndex w = endIndex x} :=
    fun c => ⟨z c, Finset.mem_filter.2 ⟨hzX c, hidx c⟩⟩
  have hinj : Function.Injective Φ := by
    intro c₁ c₂ h
    have hz : z c₁ = z c₂ := congrArg Subtype.val h
    have hs : scaleAB (u c₂ * (u c₁)⁻¹) (y c₁) = y c₂ := by
      rw [← hu c₁, ← hu c₂, hz]
      simp only [scaleAB, Units.val_mul, Units.val_inv_eq_inv_val, Prod.mk.injEq]
      have h1 : ((u c₁ : F)) ≠ 0 := (u c₁).ne_zero
      constructor <;> field_simp
    obtain ⟨θ, hθ⟩ := exists_degree_one_of_scaleAB (y c₁) (y c₂) _ hs
    have := FSS.invClass_eq_of_iso hp5 h2 x (y c₁) (y c₂) hW (𝔞 c₁) (𝔞 c₂) (h𝔞 c₁) (h𝔞 c₂)
      (hcop c₁) (hcop c₂) (φ c₁) (φ c₂) (hker c₁).1 (hker c₂).1
      ((hker c₁).2.trans (hcard c₁)) ((hker c₂).2.trans (hcard c₂)) θ hθ
    rw [hcl c₁, hcl c₂] at this
    exact this
  calc Nat.card (ClassGroup (SSEnd x hW))
      ≤ Nat.card {w // w ∈ X.filter fun w => endIndex w = endIndex x} :=
        Nat.card_le_card_of_injective Φ hinj
    _ = Finset.card (X.filter fun z => endIndex z = endIndex x) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end RamanujanPetersson
