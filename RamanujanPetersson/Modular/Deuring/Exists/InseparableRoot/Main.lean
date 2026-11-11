module

public import RamanujanPetersson.Modular.Deuring.Exists.InseparableRoot.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree

/-!
# A purely inseparable root of `X² - tX + q` in `End(W)`

Let `κ` have characteristic `p`, `q = pⁿ`, `p ∤ t` and `t² < 4q`. If an endomorphism `π₁` of an
elliptic curve over `κ` satisfies `π₁² - tπ₁ + q = 0`, then one of `π₁` and `π₂ = t - π₁` is purely
inseparable: both have degree `q`, `π₂ π₁ = [q]`, and they are not both inseparable since
`π₁ + π₂ = t` is nonzero on the invariant differential.

## Main results

* `exists_sepDeg_one_aux`: a root of `X² - tX + q` in `End(W)` of separable degree `1`.
-/

@[expose] public section

namespace RamanujanPetersson

open TauCeti.Isogeny

/-- Let `κ` have characteristic `p`, `q = pⁿ` with `n ≥ 1`, `p ∤ t` and `t² < 4q`. If `π₁ ∈ End(W)`
satisfies `π₁² - tπ₁ + q = 0`, there is an isogeny `φ : W → W` of separable degree `1` with
`φ² - tφ + q = 0`. -/
theorem exists_sepDeg_one_aux (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (π₁ : Hom W.toAffine W.toAffine)
    (hπ₁ : π₁ * π₁ - t • π₁ + ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0) :
    ∃ φ : TauCeti.Isogeny W.toAffine W.toAffine, φ.separableDegree = 1 ∧
      Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0 := by
  classical
  have : ExpChar κ p := ExpChar.prime (Fact.out)
  set q : ℤ := (p : ℤ) ^ n with hq
  set π₂ : Hom W.toAffine W.toAffine := t • (1 : Hom W.toAffine W.toAffine) - π₁ with hπ₂
  have hπ₂rel : π₂ * π₂ - t • π₂ + q • (1 : Hom W.toAffine W.toAffine) = 0 := by
    rw [← hπ₁, hπ₂]
    simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul]
    module
  have hqpos : 0 < q := by nlinarith [sq_nonneg t]
  have hq0 : q ≠ 0 := hqpos.ne'
  have hd₁ := degree_eq_of_quadratic t q ht π₁ hπ₁
  have hd₂ := degree_eq_of_quadratic t q ht π₂ hπ₂rel
  have hne₁ : π₁ ≠ 0 := fun h => by
    rw [h, Hom.degree_zero] at hd₁; simp at hd₁; omega
  have hne₂ : π₂ ≠ 0 := fun h => by
    rw [h, Hom.degree_zero] at hd₂; simp at hd₂; omega
  set φ₁ := Hom.toIsogeny hne₁ with hφ₁
  set φ₂ := Hom.toIsogeny hne₂ with hφ₂
  have ho₁ : Hom.ofIsogeny φ₁ = π₁ := Hom.ofIsogeny_toIsogeny hne₁
  have ho₂ : Hom.ofIsogeny φ₂ = π₂ := Hom.ofIsogeny_toIsogeny hne₂
  have hqn : q = (((p ^ n : ℕ)) : ℤ) := by rw [hq]; push_cast; rfl
  have hdeg₁ : φ₁.degree = p ^ n := by
    have := Hom.degree_ofIsogeny φ₁
    rw [ho₁] at this; omega
  have hdeg₂ : φ₂.degree = p ^ n := by
    have := Hom.degree_ofIsogeny φ₂
    rw [ho₂] at this; omega
  have hprod : π₂ * π₁ = q • (1 : Hom W.toAffine W.toAffine) := by
    rw [hπ₂]
    have : π₁ * π₁ = t • π₁ - q • (1 : Hom W.toAffine W.toAffine) := by
      rw [← sub_eq_zero, ← hπ₁]; abel
    rw [sub_mul, smul_mul_assoc, one_mul, this]; abel
  have hn0 : (p : ℤ) ^ n ≠ 0 := hq0
  have hcomp : φ₂.comp φ₁ = mulByIntIsogenyOfNeZero W.toAffine hn0 := by
    apply Hom.ofIsogeny_injective
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ho₁, ho₂, ← Hom.mul_def, ofIsogeny_mulByIntIsogeny,
      hprod, Hom.one_def]
  have hsep : φ₂.separableDegree * φ₁.separableDegree =
      (mulByIntIsogenyOfNeZero W.toAffine hn0).separableDegree := by
    rw [← hcomp, separableDegree_comp]
  have hqnpos : 0 < p ^ n := Nat.pow_pos (Fact.out : p.Prime).pos
  have hs : (mulByIntIsogenyOfNeZero W.toAffine hn0).separableDegree = 1 ∨
      (mulByIntIsogenyOfNeZero W.toAffine hn0).separableDegree = p ^ n := by
    by_cases hord : W.IsOrdinary p
    · exact Or.inr ((WeierstrassCurve.isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq
        p W (Fact.out) (by omega : n ≠ 0)).1 hord)
    · exact Or.inl
        ((WeierstrassCurve.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one
          p W (by omega : n ≠ 0)).1 (WeierstrassCurve.not_isOrdinary.1 hord))
  have hexsep : Algebra.IsSeparable φ₁.fieldPullback.fieldRange W.toAffine.FunctionField ∨
      Algebra.IsSeparable φ₂.fieldPullback.fieldRange W.toAffine.FunctionField := by
    by_contra hcon
    rw [not_or] at hcon
    have d1 : φ₁.pullbackDifferential (WeierstrassCurve.Affine.invariantDifferential
        W.toAffine) = 0 :=
      by_contra fun h => hcon.1 ((isSeparable_iff_pullbackDifferential_ne_zero φ₁).2 h)
    have d2 : φ₂.pullbackDifferential (WeierstrassCurve.Affine.invariantDifferential
        W.toAffine) = 0 :=
      by_contra fun h => hcon.2 ((isSeparable_iff_pullbackDifferential_ne_zero φ₂).2 h)
    have h0 := Hom.pullbackDifferential_add_invariantDifferential (Hom.ofIsogeny φ₁)
      (Hom.ofIsogeny φ₂)
    rw [Hom.pullbackDifferential_ofIsogeny, Hom.pullbackDifferential_ofIsogeny, d1, d2,
      add_zero] at h0
    have e : Hom.ofIsogeny φ₁ + Hom.ofIsogeny φ₂ = t • Hom.id W.toAffine := by
      rw [ho₁, ho₂, hπ₂, Hom.one_def]; abel
    rw [e, Hom.pullbackDifferential_zsmul_id_invariantDifferential,
      WeierstrassCurve.Affine.zsmul_invariantDifferential_eq_zero_iff] at h0
    exact hpt ((CharP.intCast_eq_zero_iff κ p t).1 h0)
  rcases hs with hs | hs
  · refine ⟨φ₁, ?_, by rw [ho₁]; exact hπ₁⟩
    rw [hs] at hsep
    exact Nat.eq_one_of_mul_eq_one_left hsep
  · rcases hexsep with h | h
    · have h1 : φ₁.separableDegree = p ^ n := by
        rw [(separableDegree_eq_degree_iff_isSeparable φ₁).2 h, hdeg₁]
      refine ⟨φ₂, ?_, by rw [ho₂]; exact hπ₂rel⟩
      rw [hs, h1] at hsep
      exact Nat.eq_of_mul_eq_mul_right hqnpos (by simpa using hsep)
    · have h2 : φ₂.separableDegree = p ^ n := by
        rw [(separableDegree_eq_degree_iff_isSeparable φ₂).2 h, hdeg₂]
      refine ⟨φ₁, ?_, by rw [ho₁]; exact hπ₁⟩
      rw [hs, h2] at hsep
      exact Nat.eq_of_mul_eq_mul_left hqnpos (by simpa using hsep)

end RamanujanPetersson
