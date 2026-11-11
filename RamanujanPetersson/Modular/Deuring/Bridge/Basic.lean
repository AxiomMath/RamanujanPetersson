module

public import RamanujanPetersson.Modular.Deuring.IsoClass
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Short Weierstrass curves in TauCeti's elliptic curve library

`traceFrob` agrees with TauCeti's `frobeniusTrace`, and the stabilizer of `(a, b)` under
`u • (a, b) = (u⁴a, u⁶b)` is the unit group of TauCeti's `Hom W W` (= `End_F(E)`): a degree-one
endomorphism is an isomorphism (`Isogeny.Hom.isUnit_iff_degree_eq_one`), and in characteristic
`≠ 2, 3` an `F`-isomorphism of short curves is `(x, y) ↦ (u²x, u³y)`.

## Main results

* `traceFrob_eq_frobeniusTrace`: `traceFrob W = W.frobeniusTrace` for an elliptic curve `W`.
* `shortW_isElliptic`: `y² = x³ + ax + b` is elliptic when `2 ≠ 0` and `4a³ + 27b² ≠ 0`.
* `autCard_eq_card_units`: `#Aut_F(E_{a,b}) = #End_F(E_{a,b})ˣ` in characteristic `≠ 2, 3`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- For an elliptic curve `W` over a finite field, `traceFrob W = #F + 1 - #W(F)` equals TauCeti's
`W.frobeniusTrace`. -/
theorem traceFrob_eq_frobeniusTrace {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic] : traceFrob W = W.frobeniusTrace := by
  rw [WeierstrassCurve.frobeniusTrace_eq_card_point, traceFrob, Nat.card_eq_fintype_card (α := F)]

/-- Over a field with `2 ≠ 0`, the curve `y² = x³ + ax + b` is elliptic when `4a³ + 27b² ≠ 0`. -/
theorem shortW_isElliptic {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F)
    (hx : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortW a b).IsElliptic := by
  refine ⟨?_⟩
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, shortW]
    ring
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  rw [hΔ]
  exact (isUnit_iff_ne_zero.2 (mul_ne_zero (neg_ne_zero.2 h16) hx))

/-- `#Aut_F(E_{a,b}) = #End_F(E_{a,b})ˣ`: over a finite field with `2 ≠ 0`, `3 ≠ 0`, if
`4a³ + 27b² ≠ 0` then `autCard (a, b)`, the number of `u ∈ Fˣ` with `(u⁴a, u⁶b) = (a, b)`, is the
number of units of TauCeti's `Hom E E` for `E = shortW a b`. -/
theorem autCard_eq_card_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (x : F × F) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) :
    autCard x =
      Nat.card (TauCeti.Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)ˣ := by
  obtain ⟨a, b⟩ := x
  simp only at hx ⊢
  have := shortW_isElliptic h2 a b hx
  have hmem : ∀ u : Fˣ, scaleAB u (a, b) = (a, b) →
      (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) ∈ (shortW a b).autGroup := by
    intro u hu
    rw [MulAction.mem_stabilizer_iff]
    simp only [scaleAB, Prod.mk.injEq] at hu
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
      simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.variableChange_a₆, shortW, hu.1, hu.2]
  have hback : ∀ C : WeierstrassCurve.VariableChange F, C ∈ (shortW a b).autGroup →
      C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ scaleAB C.u⁻¹ (a, b) = (a, b) := by
    intro C hC
    rw [MulAction.mem_stabilizer_iff] at hC
    have h1 := congrArg WeierstrassCurve.a₁ hC
    have h2' := congrArg WeierstrassCurve.a₂ hC
    have h3' := congrArg WeierstrassCurve.a₃ hC
    have h4 := congrArg WeierstrassCurve.a₄ hC
    have h6 := congrArg WeierstrassCurve.a₆ hC
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW] at h1 h2' h3' h4 h6
    have hu : ∀ n : ℕ, ((C.u⁻¹ : Fˣ) : F) ^ n ≠ 0 := fun n => pow_ne_zero _ (Units.ne_zero _)
    have hs : C.s = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) * (0 + 2 * C.s) = 0 := h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (Units.ne_zero _)
      · simpa [h2] using h
    have hr : C.r = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (0 - C.s * 0 + 3 * C.r - C.s ^ 2) = 0 := h2'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hu 2)
      · simpa [hs, h3] using h
    have ht : C.t = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (0 + C.r * 0 + 2 * C.t) = 0 := h3'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hu 3)
      · simpa [h2] using h
    refine ⟨hr, hs, ht, ?_⟩
    simp only [hr, hs, ht] at h4 h6
    simp only [scaleAB, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · simpa using h4
    · simpa using h6
  let f : {u : Fˣ // scaleAB u (a, b) = (a, b)} → (shortW a b).autGroup :=
    fun u => ⟨⟨u.1⁻¹, 0, 0, 0⟩, hmem u.1 u.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      have := congrArg (fun C : (shortW a b).autGroup => C.1.u) huv
      simp only [f] at this
      exact Subtype.ext (inv_injective this)
    · rintro ⟨C, hC⟩
      obtain ⟨hr, hs, ht, hab⟩ := hback C hC
      refine ⟨⟨C.u⁻¹, hab⟩, ?_⟩
      apply Subtype.ext
      cases C
      simp only at hr hs ht
      subst hr hs ht
      simp [f]
  calc autCard (a, b) = Nat.card {u : Fˣ // scaleAB u (a, b) = (a, b)} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    _ = Nat.card (shortW a b).autGroup := Nat.card_congr (Equiv.ofBijective f hf)
    _ = _ := Nat.card_congr (TauCeti.Isogeny.Hom.autGroupEquivUnits (shortW a b).toAffine).toEquiv

end RamanujanPetersson
