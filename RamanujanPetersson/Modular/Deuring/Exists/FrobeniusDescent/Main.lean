module

public import RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Descent
public import RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Match
public import RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Degree
public import RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Conj
public import RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Range
public import RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Trace
public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# From a purely inseparable root of `X² - tX + q` to a short curve over `F_q` of trace `t`

Let `κ` be algebraically closed of characteristic `p ≥ 5` and `q = pⁿ`. If an elliptic curve `W/κ`
has a purely inseparable endomorphism `φ` with `φ² - tφ + q = 0` and `t² < 4q`, then `W` has a
model `W₁` over `F_q` whose `q`-power Frobenius is `φ` up to conjugation, so `W₁` and a short
Weierstrass model of it have trace `t`.

## Main results

* `exists_short_of_trace`: every elliptic curve over `F_q` (`p ≠ 2, 3`) has the trace of a short
  Weierstrass curve.
* `exists_traceFrob_eq`: a short curve over `F_q` with trace `t`.
-/

@[expose] public section

namespace RamanujanPetersson.PB

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

/-- Over a finite field with `2 ≠ 0` and `3 ≠ 0`, every elliptic curve `W₁` has the trace of
Frobenius of some nonsingular short curve `y² = x³ + ax + b`. -/
theorem exists_short_of_trace {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (W₁ : WeierstrassCurve F) [W₁.IsElliptic] :
    ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = traceFrob W₁ := by
  let : Invertible (2 : F) := invertibleOfNonzero h2
  let : Invertible (3 : F) := invertibleOfNonzero h3
  set D := W₁.toShortNF
  have hS : (D • W₁).IsShortNF := W₁.toShortNF_spec
  have hV : shortW (D • W₁).a₄ (D • W₁).a₆ = D • W₁ := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ rfl rfl
    · exact (a₁_of_isShortNF _).symm
    · exact (a₂_of_isShortNF _).symm
    · exact (a₃_of_isShortNF _).symm
  refine ⟨((D • W₁).a₄, (D • W₁).a₆), ?_, ?_⟩
  · have h := (D • W₁).isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF] at h
    intro h0; apply h; simp only at h0; rw [h0]; ring
  · have : (shortW (D • W₁).a₄ (D • W₁).a₆).IsElliptic := by rw [hV]; infer_instance
    simp only
    rw [traceFrob_eq_frobeniusTrace, traceFrob_eq_frobeniusTrace, hV]
    exact variableChange_frobeniusTrace W₁ D

/-- Let `κ` be algebraically closed of characteristic `p ≥ 5`, `q = pⁿ` and `t² < 4q`. If an
isogeny `φ : W → W` of separable degree `1` satisfies `φ² - tφ + q = 0`, then some nonsingular
`y² = x³ + ax + b` over `GaloisField p n` has trace `t`. -/
theorem exists_traceFrob_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (φ : TauCeti.Isogeny W W)
    (hφ : φ.separableDegree = 1)
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W W) = 0) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  have hp : p.Prime := Fact.out
  have : ExpChar κ p := ExpChar.prime hp
  have hq : (p : ℤ) ^ n = ((p ^ n : ℕ) : ℤ) := by push_cast; rfl
  have hdeg : φ.degree = p ^ n :=
    degree_eq_of_rel W φ t (p ^ n) (by rw [← hq]; exact ht) (by rw [← hq]; exact hrel)
  obtain ⟨C, V, hC, hC', h1, hEq⟩ := exists_descent p n hn hp.one_lt W φ hφ hdeg
  have hV : V.map (iterateFrobenius κ p n) = V := by rw [one_smul] at h1; exact h1
  let : Algebra (ZMod p) κ := ZMod.algebra κ p
  let ι0 : GaloisField p n →ₐ[ZMod p] κ := IsAlgClosed.lift
  let ι : GaloisField p n →+* κ := ι0.toRingHom
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
  obtain ⟨W₁, hW₁⟩ := exists_model ι (iterateFrobenius κ p n)
    (fun x => by rw [iterateFrobenius_def, hcard]) V hV
  let : Algebra (GaloisField p n) κ := ι.toAlgebra
  have hW₁' : W₁.map (algebraMap (GaloisField p n) κ) = V := hW₁
  have hell : (C • W).IsElliptic := inferInstance
  subst hW₁'
  have hell1 : (W₁.map (algebraMap (GaloisField p n) κ)).IsElliptic := hC ▸ hell
  have : W₁.IsElliptic := by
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
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    have : ((2 : ℕ) : GaloisField p n) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (GaloisField p n) p]
      intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    exact_mod_cast this
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    have : ((3 : ℕ) : GaloisField p n) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (GaloisField p n) p]
      intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    exact_mod_cast this
  obtain ⟨x, hx, hxt⟩ := exists_short_of_trace h2 h3 W₁
  refine ⟨x, hx, ?_⟩
  rw [hxt, traceFrob_eq_frobeniusTrace, htr]

end RamanujanPetersson.PB
