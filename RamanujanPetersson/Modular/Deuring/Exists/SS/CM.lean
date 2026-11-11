module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import RamanujanPetersson.Modular.Deuring.Exists.CharZero
public import RamanujanPetersson.Modular.Deuring.Exists.CharP
public import RamanujanPetersson.Modular.Deuring.Exists.SS.Explicit
public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import RamanujanPetersson.Modular.Deuring.Exists.InseparableRoot.Main
public import RamanujanPetersson.Modular.Deuring.Exists.SS.CMTransfer

/-!
# A curve over `F_p` with trace `0` (every `p ≥ 5`)

* `p ≡ 3 mod 4`: `y² = x³ + x`; `p ≡ 2 mod 3`: `y² = x³ + 1`.
* `p ≡ 1 mod 12`: CM by `ℤ[√-p]`. Reducing the CM curve with `t = 0`, `c = 1`, `q = p`
  (`p ∤ 1 + p`) gives `γ` over an algebraically closed `κ` of characteristic `p` with
  `γ² - 2γ + (p + 1) = 0`, so `δ = γ - 1` has `δ² = -p`. Then `δ` is purely inseparable: its
  differential character `c(δ) ∈ κ` has `c(δ)² = c(-p) = 0`, so `δ` is inseparable, and `deg δ = p`
  (`deg δ² = p²`), so `sepDeg δ = 1`. A purely inseparable root of `X² + p` gives a curve over
  `GaloisField p 1 ≃ ZMod p` of trace `0`.

## Main results

* `exists_separableDegree_eq_one_of_sq_eq_neg`: a root of `X² + p` in `End(Ē)` is purely
  inseparable.
* `exists_traceFrob_zero_zmod`: a nonsingular short curve over `ZMod p` with trace `0`.
-/

@[expose] public section

namespace RamanujanPetersson

open TauCeti.Isogeny in
/-- A root of `X² + p` in `End(Ē)` is purely inseparable: over an algebraically closed field of
characteristic `p ≥ 5`, if an endomorphism `δ` satisfies `δ² + p = 0`, there is an isogeny
`φ : W → W` of separable degree `1` with `φ² - 0 · φ + p¹ = 0`. -/
theorem exists_separableDegree_eq_one_of_sq_eq_neg (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (δ : Hom W.toAffine W.toAffine)
    (hδ : δ * δ + (p : ℤ) • (1 : Hom W.toAffine W.toAffine) = 0) :
    ∃ φ : TauCeti.Isogeny W.toAffine W.toAffine, φ.separableDegree = 1 ∧
      Hom.ofIsogeny φ * Hom.ofIsogeny φ - (0 : ℤ) • Hom.ofIsogeny φ +
        ((p : ℤ) ^ 1) • (1 : Hom W.toAffine W.toAffine) = 0 := by
  have hpp : p.Prime := Fact.out
  have hrel : δ * δ - (0 : ℤ) • δ + (p : ℤ) • (1 : Hom W.toAffine W.toAffine) = 0 := by
    rw [zero_smul, sub_zero]; exact hδ
  have hd := degree_eq_of_quadratic 0 (p : ℤ) (by positivity) δ hrel
  have hne : δ ≠ 0 := fun h => by
    rw [h, Hom.degree_zero] at hd; simp at hd; omega
  set φ := Hom.toIsogeny hne with hφ
  have ho : Hom.ofIsogeny φ = δ := Hom.ofIsogeny_toIsogeny hne
  have hdeg : φ.degree = p := by
    have := Hom.degree_ofIsogeny φ
    rw [ho] at this; omega
  refine ⟨φ, ?_, by rw [ho, pow_one]; exact hrel⟩
  have hmul := separableDegree_mul_inseparableDegree φ
  rw [hdeg] at hmul
  have hdvd : φ.separableDegree ∣ p := ⟨_, hmul.symm⟩
  rcases (Nat.dvd_prime hpp).1 hdvd with h | h
  · exact h
  exfalso
  have hsep : Algebra.IsSeparable (φ.comp φ).fieldPullback.fieldRange W.toAffine.FunctionField := by
    rw [← separableDegree_eq_degree_iff_isSeparable, separableDegree_comp, degree_comp, h, hdeg]
  have h1 := (isSeparable_iff_pullbackDifferential_ne_zero (φ.comp φ)).1 hsep
  apply h1
  rw [← Hom.pullbackDifferential_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny, ho, ← Hom.mul_def]
  have : δ * δ = (-(p : ℤ)) • Hom.id W.toAffine := by
    rw [neg_smul, ← Hom.one_def]; exact eq_neg_of_add_eq_zero_left hδ
  rw [this, Hom.pullbackDifferential_zsmul_id_invariantDifferential,
    WeierstrassCurve.Affine.zsmul_invariantDifferential_eq_zero_iff]
  simp

private theorem natCast_ne_zero_zmod (p : ℕ) [Fact p.Prime] (_hp5 : 5 ≤ p) (m : ℕ) (_hm : 0 < m)
    (_hm' : m < 28) (hpm : ¬ p ∣ m) : ((m : ℕ) : ZMod p) ≠ 0 := fun h =>
  hpm ((ZMod.natCast_eq_zero_iff m p).1 h)

/-- For every prime `p ≥ 5`, some nonsingular `y² = x³ + ax + b` over `ZMod p` has trace `0`. -/
theorem exists_traceFrob_zero_zmod (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ x : ZMod p × ZMod p, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = 0 := by
  have hpp : p.Prime := Fact.out
  have hr : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have h4 : ((4 : ℕ) : ZMod p) ≠ 0 :=
    natCast_ne_zero_zmod p hp5 4 (by norm_num) (by norm_num) (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
  have h27 : ((27 : ℕ) : ZMod p) ≠ 0 :=
    natCast_ne_zero_zmod p hp5 27 (by norm_num) (by norm_num) (fun h => by
      have h3 : p ∣ 3 ^ 3 := by simpa using h
      have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h3); omega)
  by_cases h3 : p % 4 = 3
  · refine ⟨(1, 0), by simpa using h4, ?_⟩
    refine traceFrob_shortW_a_zero_of_not_isSquare hr ?_ 1 one_ne_zero
    intro h
    have := ZMod.exists_sq_eq_neg_one_iff.1 h
    omega
  by_cases h2 : p % 3 = 2
  · refine ⟨(0, 1), by simpa using h27, ?_⟩
    exact traceFrob_shortW_zero_b_of_card_mod_three hr (by rw [hcard]; exact h2) 1 one_ne_zero
  obtain ⟨κ, _, _, _, _, W, _, γ, hγ⟩ := exists_reduction_cm p hp5 0 1 p
    (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.ofNat_pos,
            mul_pos_iff_of_pos_left, Int.natCast_pos]; exact_mod_cast hpp.pos) (by
      intro h
      have : (p : ℤ) ∣ 1 := by
        have := (Int.dvd_add_right (dvd_refl (p : ℤ))).1 (by simpa [add_comm] using h)
        simpa using this
      have := Int.le_of_dvd one_pos this
      omega)
  have hδ : (γ - (1 : ℤ) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine)) *
      (γ - (1 : ℤ) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine)) +
      (p : ℤ) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
    rw [← hγ]
    simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, add_smul]
    module
  obtain ⟨φ, hφ, hrel⟩ := exists_separableDegree_eq_one_of_sq_eq_neg p hp5 W _ hδ
  obtain ⟨x, hx, htr⟩ := exists_traceFrob_eq_of_separableDegree_eq_one p hp5 1 le_rfl 0
    (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_one, Nat.ofNat_pos,
            mul_pos_iff_of_pos_left, Int.natCast_pos]; exact_mod_cast hpp.pos) W φ hφ hrel
  have hcard1 : Fintype.card (GaloisField p 1) = Fintype.card (ZMod p) := by
    rw [hcard, ← Nat.card_eq_fintype_card, GaloisField.card p 1 one_ne_zero, pow_one]
  let e : GaloisField p 1 ≃+* ZMod p := FiniteField.ringEquivOfCardEq hcard1
  refine ⟨(e x.1, e x.2), ?_, ?_⟩
  · intro h
    apply hx
    apply e.injective
    simpa [map_add, map_mul, map_pow, map_ofNat] using h
  · rw [← htr, ← traceFrob_map_ringEquiv (shortW x.1 x.2) e]
    congr 1
    simp [shortW, WeierstrassCurve.map]

end RamanujanPetersson
