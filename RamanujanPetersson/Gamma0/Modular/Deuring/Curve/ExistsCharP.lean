module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Bridge
public import RamanujanPetersson.Modular.Deuring.Exists.CharP

/-!
# Deuring's characteristic-`p` argument

Let `W` be an elliptic curve over an algebraically closed field of characteristic `p` with an
endomorphism `π` satisfying `π² - tπ + q = 0`, where `q = pⁿ`, `p ∤ t` and `t² < 4q`. Then some
root of `X² - tX + q` in the endomorphism ring is represented by a purely inseparable isogeny of
degree `q`; such an isogeny is the `q`-power Frobenius of a model of `W` defined over `F_q`, and
that model is an elliptic curve over `F_q` with trace of Frobenius `t`. This holds for every prime
`p`.

## Main results

* `exists_traceFrob_eqW_of_root`: an elliptic curve over `F_q` with trace of Frobenius `t`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson RamanujanPetersson.PB TauCeti TauCeti.Isogeny WeierstrassCurve
  WeierstrassCurve.Affine

private theorem exists_traceFrob_eq_ofSepW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (φ : TauCeti.Isogeny W W)
    (hφ : φ.separableDegree = 1)
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W W) = 0) :
    ∃ W₁ : WeierstrassCurve (GaloisField p n), W₁.IsElliptic ∧ traceFrob W₁ = t := by
  have hp : p.Prime := Fact.out
  haveI : ExpChar κ p := ExpChar.prime hp
  have hq : (p : ℤ) ^ n = ((p ^ n : ℕ) : ℤ) := by push_cast; rfl
  have hdeg : φ.degree = p ^ n :=
    degree_eq_of_rel W φ t (p ^ n) (by rw [← hq]; exact ht) (by rw [← hq]; exact hrel)
  obtain ⟨C, V, hC, hC', h1, hEq⟩ := exists_descent p n hn hp.one_lt W φ hφ hdeg
  have hV : V.map (iterateFrobenius κ p n) = V := by rw [one_smul] at h1; exact h1
  letI : Algebra (ZMod p) κ := ZMod.algebra κ p
  let ι0 : GaloisField p n →ₐ[ZMod p] κ := IsAlgClosed.lift
  let ι : GaloisField p n →+* κ := ι0.toRingHom
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
  obtain ⟨W₁, hW₁⟩ := exists_model ι (iterateFrobenius κ p n)
    (fun x => by rw [iterateFrobenius_def, hcard]) V hV
  letI : Algebra (GaloisField p n) κ := ι.toAlgebra
  have hW₁' : W₁.map (algebraMap (GaloisField p n) κ) = V := hW₁
  have hell : (C • W).IsElliptic := inferInstance
  subst hW₁'
  haveI hell1 : (W₁.map (algebraMap (GaloisField p n) κ)).IsElliptic := hC ▸ hell
  haveI : W₁.IsElliptic := by
    rw [isElliptic_iff] at hell1 ⊢
    rw [map_Δ] at hell1
    rw [isUnit_iff_ne_zero] at hell1 ⊢
    intro h0; apply hell1; rw [h0, map_zero]
  have hq' : Nat.card (GaloisField p n) = p ^ n := by rw [Nat.card_eq_fintype_card]; exact hcard
  rw [match_frobenius p n hq' W₁ h1] at hEq
  have hinv2 : (C⁻¹)⁻¹ • W = W₁.map (algebraMap (GaloisField p n) κ) := by rw [inv_inv]; exact hC
  have e1 := variableChangeIsogeny_inv_comp C hC hC'
  have e2 := variableChangeIsogeny_inv_comp C⁻¹ hC' hinv2
  have e3 : variableChangeIsogeny (C⁻¹)⁻¹ hinv2 = variableChangeIsogeny C hC :=
    (variableChangeIsogeny_inj _ _ _ _).2 (inv_inv C)
  rw [e3] at e2
  have rel := conj_rel (variableChangeIsogeny C hC) (variableChangeIsogeny C⁻¹ hC') e1 e2 φ t
    ((p : ℤ) ^ n) hrel
  rw [hEq] at rel
  have htr : W₁.frobeniusTrace = t := by
    refine frobeniusTrace_eq_of_rel (κ := κ) W₁ t (baseChangeFrobenius κ W₁)
      (baseChangeFrobenius_def W₁) ?_
    have : (Nat.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by rw [hq']; push_cast; rfl
    rw [this]; exact rel
  exact ⟨W₁, inferInstance, by rw [traceFrob_eq_frobeniusTrace, htr]⟩

/-- For a prime `p`, `n ≥ 1` and `t` with `p ∤ t` and `t² < 4pⁿ`: if an elliptic curve `W` over an
algebraically closed field of characteristic `p` has an endomorphism `π` with
`π * π - t • π + pⁿ • 1 = 0`, then there is an elliptic curve `W₀` over `F_{pⁿ}` with
`traceFrob W₀ = t`. -/
theorem exists_traceFrob_eqW_of_root (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [DecidableEq κ]
    (W : WeierstrassCurve κ) [W.IsElliptic] (π : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hπ : π * π - t • π + ((p : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0) :
    ∃ W₀ : WeierstrassCurve (GaloisField p n), W₀.IsElliptic ∧ traceFrob W₀ = t := by
  obtain ⟨φ, hφ, hrel⟩ := exists_sepDeg_one_aux p n hn t hpt ht W π hπ
  exact exists_traceFrob_eq_ofSepW p n hn t ht W φ hφ hrel

end RamanujanPeterssonGeneral
