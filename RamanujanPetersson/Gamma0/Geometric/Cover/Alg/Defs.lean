module

public import RamanujanPetersson.Gamma0.Geometric.Count
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-!
# Fibres of a Tate family at field-valued points, and the polynomials `Φ_M`, `Φ_m - c ΨSq_m`

## Main definitions

* `TateFamily.fibreAt`: the fibre of the family at a field-valued point `ν` of `U`.
* `TateFamily.originAt`: the point `(0, 0)` of that fibre.
* `TateFamily.levPhi`: the division polynomial `Φ_M` of the family.
* `TateFamily.levG`: the polynomial `Φ_m - c ΨSq_m` of the family.
* `invMod`: a natural number inverse of `ℓ` modulo `N₀`.
-/

@[expose] public noncomputable section

open Polynomial

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime]

namespace TateFamily

variable (F : TateFamily p) [Fact (F.disc ≠ 0)]

/-- The fibre of the family at a field-valued point `ν` of `U`. -/
def fibreAt {L : Type} [Field L] (ν : baseRing F.disc →+* L) : WeierstrassCurve L :=
  tnf (ν (algebraMap _ _ F.a)) (ν (algebraMap _ _ F.b))

/-- The base change of `F.curve` along `ν` is `F.fibreAt ν`. -/
theorem curve_map_eq {L : Type} [Field L] (ν : baseRing F.disc →+* L) :
    F.curve.map ν = F.fibreAt ν := by
  unfold TateFamily.curve fibreAt tnf
  ext <;> simp

/-- The fibre of the family at a field-valued point has nonzero discriminant. -/
theorem fibreAt_Δ {L : Type} [Field L] (ν : baseRing F.disc →+* L) :
    (F.fibreAt ν).Δ ≠ 0 := by
  rw [← F.curve_map_eq ν, WeierstrassCurve.map_Δ]
  have : F.curve.Δ = algebraMap _ (baseRing F.disc) F.disc := by
    unfold TateFamily.curve TateFamily.disc
    rw [WeierstrassCurve.map_Δ]
  rw [this]
  exact ((IsLocalization.Away.algebraMap_isUnit F.disc).map ν).ne_zero

/-- The point `(0, 0)` of the fibre at `ν`. -/
def originAt {L : Type} [Field L] (ν : baseRing F.disc →+* L) : (F.fibreAt ν).toAffine.Point :=
  tnfOrigin _ _ (F.fibreAt_Δ ν)

/-- The fibre at the field-valued point `baseEval t` is `F.fibre t`. -/
theorem fibreAt_baseEval {n : ℕ} (t : BPoint F.disc n) : F.fibreAt (baseEval t) = F.fibre t := by
  have hev : ∀ f : (ZMod p)[X], baseEval t (algebraMap _ (baseRing F.disc) f) =
      f.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t.1 := fun f =>
    IsLocalization.Away.lift_eq _ _ f
  simp only [fibreAt, TateFamily.fibre, hev]

/-- The division polynomial `Φ_M` of the family, over `F_p[T][1/Δ]`. -/
def levPhi (M : ℕ) : (baseRing F.disc)[X] := F.curve.Φ (M : ℤ)

/-- `Φ_m - c ΨSq_m`, for the division polynomials `Φ_m`, `ΨSq_m` of the family over
`F_p[T][1/Δ]`. -/
def levG (m : ℕ) (c : baseRing F.disc) : (baseRing F.disc)[X] :=
  F.curve.Φ (m : ℤ) - C c * F.curve.ΨSq (m : ℤ)

end TateFamily

/-- A natural number inverse of `ℓ` modulo `N₀`. -/
def invMod (ℓ N₀ : ℕ) : ℕ := ((ℓ : ZMod N₀)⁻¹).val

/-- For distinct primes `ℓ` and `N₀`, `N₀` does not divide `invMod ℓ N₀`. -/
theorem not_dvd_invMod {N₀ ℓ : ℕ} (hN₀ : N₀.Prime) (hℓ : ℓ.Prime) (hne : ℓ ≠ N₀) :
    ¬ N₀ ∣ invMod ℓ N₀ := by
  haveI : Fact N₀.Prime := ⟨hN₀⟩
  intro hd
  have hlt : invMod ℓ N₀ < N₀ := ZMod.val_lt _
  have h0 : invMod ℓ N₀ = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
  have h1 : ((ℓ : ZMod N₀)⁻¹) = 0 := (ZMod.val_eq_zero _).mp h0
  have h2 : (ℓ : ZMod N₀) = 0 := inv_eq_zero.mp h1
  have h3 : N₀ ∣ ℓ := (ZMod.natCast_eq_zero_iff _ _).mp h2
  exact hne ((Nat.prime_dvd_prime_iff_eq hN₀ hℓ).mp h3).symm

end RamanujanPeterssonGeneral
