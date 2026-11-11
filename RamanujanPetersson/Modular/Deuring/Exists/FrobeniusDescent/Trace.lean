module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange

/-!
# The trace of an `F_q`-curve whose Frobenius is a root of `X² - tX + q`

If the base change `Φ` to `κ` of the `q`-power Frobenius of an elliptic curve `W₁` over `F_q`
satisfies `Φ² - tΦ + q = 0`, then `W₁` has trace `t`.

## Main results

* `frobeniusTrace_eq_of_rel`: `Φ² - tΦ + q = 0` gives `frobeniusTrace W₁ = t`.
-/

@[expose] public section

namespace RamanujanPetersson.PB

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

variable {F κ : Type*} [Field F] [Finite F] [Field κ] [Algebra F κ]

/-- For an elliptic curve `W₁` over a finite field `F` and `Φ` the base change to `κ` of its
`#F`-power Frobenius, if `Φ² - tΦ + #F = 0` in `End(W₁ ⊗ κ)`, then `W₁.frobeniusTrace = t`. -/
theorem frobeniusTrace_eq_of_rel (W₁ : WeierstrassCurve F) [W₁.IsElliptic] (t : ℤ)
    (Φ : Isogeny (W₁.map (algebraMap F κ)) (W₁.map (algebraMap F κ)))
    (hΦ : Φ = (frobeniusIsogeny W₁).map (algebraMap F κ))
    (hrel : Hom.ofIsogeny Φ * Hom.ofIsogeny Φ - t • Hom.ofIsogeny Φ +
      (Nat.card F : ℤ) • (1 : Hom (W₁.map (algebraMap F κ)) (W₁.map (algebraMap F κ))) = 0) :
    W₁.frobeniusTrace = t := by
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W₁
  have h2 : Hom.ofIsogeny (frobeniusIsogeny W₁) * Hom.ofIsogeny (frobeniusIsogeny W₁) =
      W₁.frobeniusTrace • Hom.ofIsogeny (frobeniusIsogeny W₁) -
        (Nat.card F : ℤ) • (1 : Hom W₁ W₁) := by
    rw [Hom.mul_def, h, Hom.one_def, natCast_zsmul]
  have h' := congrArg (Hom.mapRingHom (algebraMap F κ)) h2
  rw [map_mul, map_sub, map_zsmul, map_zsmul, map_one] at h'
  simp only [Hom.mapRingHom_apply, Hom.ofIsogeny_map] at h'
  rw [← hΦ] at h'
  have h3 : (W₁.frobeniusTrace - t) • Hom.ofIsogeny Φ = 0 := by
    rw [sub_smul]
    rw [h'] at hrel
    have key : W₁.frobeniusTrace • Hom.ofIsogeny Φ - t • Hom.ofIsogeny Φ =
        W₁.frobeniusTrace • Hom.ofIsogeny Φ - (Nat.card F : ℤ) • (1 : Hom _ _) -
          t • Hom.ofIsogeny Φ + (Nat.card F : ℤ) • (1 : Hom _ _) := by abel
    rw [key]; exact hrel
  rw [zsmul_eq_mul] at h3
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have : (W₁.frobeniusTrace - t : ℤ) = 0 := by exact_mod_cast h4
    omega
  · exact absurd h4 (Hom.ofIsogeny_ne_zero _)

end RamanujanPetersson.PB
