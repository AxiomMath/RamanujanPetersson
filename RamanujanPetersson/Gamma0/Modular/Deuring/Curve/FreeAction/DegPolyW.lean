module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.DefsW

/-!
# Translating an endomorphism to make its degree prime to `p`

Let `W` be an ordinary elliptic curve over a finite field of characteristic `p`, `f` an
endomorphism and `p ∤ c`. Among the four translates `f + k c + l c π`, `k, l ∈ {0, 1}`, one has
degree prime to `p`: the mixed second difference of the degree form `Q` at `(f; c, cπ)` is
`c² · polar(1, π) = c² a_W`, which is prime to `p` because `W` is ordinary. This holds for every
prime `p`, including `p = 2`.

## Main results

* `polar_one_frobEndW`: the polar form of the degree on `(1, π)` is the trace of Frobenius.
* `exists_degree_translateW`: one of the translates `f + k c + l c π` has degree prime to `p`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

/-- The polar form of the degree on `(1, π)` is the Frobenius trace. -/
theorem polar_one_frobEndW (W : WeierstrassCurve F) [W.IsElliptic] :
    QuadraticMap.polar (Hom.degreeForm W.toAffine W.toAffine) 1 (frobEndW W) =
      W.frobeniusTrace := by
  set Q := Hom.degreeForm W.toAffine W.toAffine with hQ
  have hfun : ∀ h, Q h = (h.degree : ℤ) := fun h => Hom.degreeForm_apply h
  have h3 : QuadraticMap.polar Q 1 (-frobEndW W) = - QuadraticMap.polar Q 1 (frobEndW W) :=
    QuadraticMap.polar_neg_right _ _ _
  have h2 := QuadraticMap.map_neg Q (frobEndW W)
  have h4 : ((1 + -frobEndW W : Hom W.toAffine W.toAffine).degree : ℤ) = W.pointCount := by
    have := congrArg (fun n : ℕ => (n : ℤ))
      (degree_oneSubFrobeniusIsogeny_eq_pointCount W.toAffine)
    simp only [← Hom.degree_ofIsogeny, ofIsogeny_oneSubFrobeniusIsogeny] at this
    rw [← sub_eq_add_neg]; exact this
  have h5 : ((1 : Hom W.toAffine W.toAffine).degree : ℤ) = 1 := by
    rw [Hom.one_def, Hom.degree_id]; rfl
  have h6 : ((frobEndW W).degree : ℤ) = Nat.card F := by
    simp [frobEndW, Hom.degree_ofIsogeny, degree_frobeniusIsogeny]
  have h7 : QuadraticMap.polar Q 1 (-frobEndW W) =
      Q (1 + -frobEndW W) - Q 1 - Q (-frobEndW W) := rfl
  rw [h7, h2, hfun, hfun, hfun, h4, h5, h6] at h3
  rw [WeierstrassCurve.frobeniusTrace_def]
  linarith

/-- For `W` ordinary at `p`, an endomorphism `f` and `p ∤ c`, one of the endomorphisms
`f + k c + l c π`, `k, l ∈ {0, 1}`, has degree prime to `p`, where `π = frobEndW W`. -/
theorem exists_degree_translateW {p : ℕ} [Fact p.Prime] [ExpChar F p] (W : WeierstrassCurve F)
    [W.IsElliptic] (hW : W.IsOrdinary p) (f : Hom W.toAffine W.toAffine) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) :
    ∃ k l : ℕ, k ≤ 1 ∧ l ≤ 1 ∧
      ¬ (p : ℤ) ∣ ((f + ((k : ℤ) * c) • (1 : Hom W.toAffine W.toAffine) +
        ((l : ℤ) * c) • frobEndW W).degree : ℤ) := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have ht : ¬ (p : ℤ) ∣ W.frobeniusTrace :=
    (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p W).1 hW
  set Q := Hom.degreeForm W.toAffine W.toAffine with hQ
  set e₁ : Hom W.toAffine W.toAffine := 1
  set e₂ := frobEndW W
  have hfun : ∀ h, Q h = (h.degree : ℤ) := fun h => Hom.degreeForm_apply h
  have key : Q (f + c • e₁ + c • e₂) - Q (f + c • e₁) - Q (f + c • e₂) + Q f =
      c * c * QuadraticMap.polar Q e₁ e₂ := by
    have a1 := QuadraticMap.map_add Q (f + c • e₁) (c • e₂)
    have a2 := QuadraticMap.map_add Q f (c • e₂)
    have a3 := QuadraticMap.polar_add_left Q f (c • e₁) (c • e₂)
    have a4 : QuadraticMap.polar Q (c • e₁) (c • e₂) = c * c * QuadraticMap.polar Q e₁ e₂ := by
      rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]; simp [smul_eq_mul]; ring
    rw [a1, a2, a3, a4]
    ring
  by_contra hcon
  push Not at hcon
  have d00 : (p : ℤ) ∣ Q f := by
    have := hcon 0 0 (by norm_num) (by norm_num)
    simpa [hfun] using this
  have d10 : (p : ℤ) ∣ Q (f + c • e₁) := by
    have := hcon 1 0 (by norm_num) (by norm_num)
    simpa [hfun] using this
  have d01 : (p : ℤ) ∣ Q (f + c • e₂) := by
    have := hcon 0 1 (by norm_num) (by norm_num)
    simpa [hfun, e₂] using this
  have d11 : (p : ℤ) ∣ Q (f + c • e₁ + c • e₂) := by
    have := hcon 1 1 (by norm_num) (by norm_num)
    simpa [hfun, e₂] using this
  have hd : (p : ℤ) ∣ c * c * QuadraticMap.polar Q e₁ e₂ := by
    rw [← key]
    exact dvd_add (dvd_sub (dvd_sub d11 d10) d01) d00
  rw [polar_one_frobEndW] at hd
  rcases hp.dvd_or_dvd hd with h | h
  · rcases hp.dvd_or_dvd h with h | h <;> exact hc h
  · exact ht h

end RamanujanPeterssonGeneral
