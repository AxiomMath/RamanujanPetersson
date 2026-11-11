module

public import RamanujanPetersson.Gamma0.Geometric.Family

/-!
# Multiples of `(0, 0)` on a Tate normal form

On the Tate normal form `tnf a b : Y² + aXY + bY = X³ + bX²` with `P = (0, 0)`: `-P = (0, -b)`,
`2P = (-b, ab - b)`, `3P = (1 - a, a - b - 1)`, `-3P = (1 - a, (1 - a)²)`. Hence `P` has order `5`
iff `b = a - 1`, and order `7` iff `(a, b) = (1 + t - t², t² - t³)` for a (unique) `t`.

## Main results

* `five_iff`: `(0, 0)` has order `5` iff `b = a - 1`.
* `seven_iff`: `(0, 0)` has order `7` iff `(a, b) = (1 + t - t², t² - t³)` for a unique `t`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open WeierstrassCurve.Affine

section

variable {K : Type*} [Field K] [DecidableEq K] {a b : K}

/-- On `tnf a b`, `negY x y = -y - a x - b`. -/
lemma tnf_negY (x y : K) : (tnf a b).toAffine.negY x y = -y - a * x - b := by
  simp [WeierstrassCurve.Affine.negY, tnf]

/-- If `tnf a b` has nonzero discriminant, then `b ≠ 0`. -/
lemma tnf_b_ne_zero (h : (tnf a b).Δ ≠ 0) : b ≠ 0 := by
  rintro rfl
  apply h
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, tnf]

/-- On `tnf a b`, if `(x₁, y₁) ≠ -(x₂, y₂)` and `(x, y)` is given by the addition formulas `addX`,
`addY`, then `(x₁, y₁) + (x₂, y₂) = (x, y)`. -/
lemma tnf_add_some {x₁ y₁ x₂ y₂ x y : K} {h₁ : (tnf a b).toAffine.Nonsingular x₁ y₁}
    {h₂ : (tnf a b).toAffine.Nonsingular x₂ y₂}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (tnf a b).toAffine.negY x₂ y₂))
    (hx : (tnf a b).toAffine.addX x₁ x₂ ((tnf a b).toAffine.slope x₁ x₂ y₁ y₂) = x)
    (hy : (tnf a b).toAffine.addY x₁ x₂ y₁ ((tnf a b).toAffine.slope x₁ x₂ y₁ y₂) = y) :
    ∃ h, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x y h := by
  rw [Point.add_some hxy]
  subst hx hy
  exact ⟨_, rfl⟩

variable (h : (tnf a b).Δ ≠ 0)

include h

/-- On an elliptic `tnf a b`, `2 • (0, 0) = (-b, ab - b)`. -/
lemma two_smul_origin :
    ∃ h2, (2 : ℕ) • tnfOrigin a b h = Point.some (-b) (a * b - b) h2 := by
  have hb := tnf_b_ne_zero h
  rw [two_nsmul, tnfOrigin]
  have hy : (0 : K) ≠ (tnf a b).toAffine.negY 0 0 := by
    rw [tnf_negY]; simpa using hb
  have hs : (tnf a b).toAffine.slope 0 0 0 0 = 0 := by
    rw [slope_of_Y_ne rfl hy]; simp [tnf]
  refine tnf_add_some (fun hh => hy hh.2) ?_ ?_
  · rw [hs]; simp [WeierstrassCurve.Affine.addX, tnf]
  · rw [hs]; simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, tnf, tnf_negY]

/-- On an elliptic `tnf a b`, `3 • (0, 0) = (1 - a, a - b - 1)`. -/
lemma three_smul_origin :
    ∃ h3, (3 : ℕ) • tnfOrigin a b h = Point.some (1 - a) (a - b - 1) h3 := by
  have hb := tnf_b_ne_zero h
  obtain ⟨h2, e2⟩ := two_smul_origin h
  have : (3 : ℕ) • tnfOrigin a b h = tnfOrigin a b h + (2 : ℕ) • tnfOrigin a b h := by
    rw [← succ_nsmul']
  rw [this, e2, tnfOrigin]
  have hx : (0 : K) ≠ -b := fun e => hb (by linear_combination e)
  have hs : (tnf a b).toAffine.slope 0 (-b) 0 (a * b - b) = 1 - a := by
    rw [slope_of_X_ne hx]; field_simp; ring
  refine tnf_add_some (fun hh => hx hh.1) ?_ ?_
  · rw [hs]; simp [WeierstrassCurve.Affine.addX, tnf]; ring
  · rw [hs]
    have : (tnf a b).toAffine.addX 0 (-b) (1 - a) = 1 - a := by
      simp [WeierstrassCurve.Affine.addX, tnf]; ring
    simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, this, tnf, tnf_negY]
    ring

/-- The point `(0, 0)` of an elliptic `tnf a b` is not the point at infinity. -/
lemma origin_ne_zero : tnfOrigin a b h ≠ 0 := by
  simp [tnfOrigin]

/-- On an elliptic `tnf a b`, `(0, 0)` has order `5` iff `b = a - 1`. -/
theorem five_iff : addOrderOf (tnfOrigin a b h) = 5 ↔ b = a - 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [addOrderOf_eq_prime_iff]
  obtain ⟨h2, e2⟩ := two_smul_origin h
  obtain ⟨h3, e3⟩ := three_smul_origin h
  have h5 : (5 : ℕ) • tnfOrigin a b h = (2 : ℕ) • tnfOrigin a b h + (3 : ℕ) • tnfOrigin a b h := by
    rw [← add_nsmul]
  rw [h5, add_eq_zero_iff_eq_neg, e2, e3, Point.neg_some, Point.some.injEq, tnf_negY]
  simp only [origin_ne_zero h, ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨h1, -⟩
    linear_combination -h1
  · intro hb
    subst hb
    constructor <;> ring

/-- On an elliptic `tnf a b` with `a ≠ 1`, if `ℓ (a - 1) = b + 1 - a`, then `4 • (0, 0) = (x₄, y₄)`
with `x₄ = ℓ² + aℓ - b - (1 - a)` and `y₄ = -ℓ x₄ - a x₄ - b`. -/
lemma four_smul_origin (ha : a ≠ 1) (ℓ : K) (hℓ : ℓ * (a - 1) = b + 1 - a) :
    ∃ h4, (4 : ℕ) • tnfOrigin a b h = Point.some (ℓ ^ 2 + a * ℓ - b - (1 - a))
      (-(ℓ * (ℓ ^ 2 + a * ℓ - b - (1 - a))) - a * (ℓ ^ 2 + a * ℓ - b - (1 - a)) - b) h4 := by
  obtain ⟨h3, e3⟩ := three_smul_origin h
  have : (4 : ℕ) • tnfOrigin a b h = tnfOrigin a b h + (3 : ℕ) • tnfOrigin a b h := by
    rw [← succ_nsmul']
  rw [this, e3, tnfOrigin]
  have hx : (0 : K) ≠ 1 - a := fun e => ha (by linear_combination e)
  have hs : (tnf a b).toAffine.slope 0 (1 - a) 0 (a - b - 1) = ℓ := by
    rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    linear_combination -hℓ
  refine tnf_add_some (fun hh => hx hh.1) ?_ ?_
  · rw [hs]; simp [WeierstrassCurve.Affine.addX, tnf]
  · rw [hs]
    have : (tnf a b).toAffine.addX 0 (1 - a) ℓ = ℓ ^ 2 + a * ℓ - b - (1 - a) := by
      simp [WeierstrassCurve.Affine.addX, tnf]
    simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, this, tnf, tnf_negY]

omit h in
/-- If `b ≠ 0` and `(a, b) = (1 + t - t², t² - t³)` for `t = t₁` and for `t = t₂`, then
`t₁ = t₂`. -/
lemma seven_unique (hb : b ≠ 0) {t₁ t₂ : K} (h₁ : a = 1 + t₁ - t₁ ^ 2 ∧ b = t₁ ^ 2 - t₁ ^ 3)
    (h₂ : a = 1 + t₂ - t₂ ^ 2 ∧ b = t₂ ^ 2 - t₂ ^ 3) : t₁ = t₂ := by
  have hne : a - 1 ≠ 0 := by
    intro e
    apply hb
    rw [h₁.2]
    have : t₁ * (1 - t₁) = 0 := by linear_combination -(h₁.1) + e
    linear_combination t₁ * this
  have e1 : b = t₁ * (a - 1) := by rw [h₁.2, h₁.1]; ring
  have e2 : b = t₂ * (a - 1) := by rw [h₂.2, h₂.1]; ring
  exact mul_right_cancel₀ hne (e1.symm.trans e2)

omit h in
/-- If `b ≠ 0` and `(a, b) = (1 + t - t², t² - t³)`, then `a ≠ 1`. -/
lemma ne_one_of_seven (hb : b ≠ 0) {t : K} (h₁ : a = 1 + t - t ^ 2 ∧ b = t ^ 2 - t ^ 3) : a ≠ 1 := by
  intro e
  apply hb
  rw [h₁.2]
  have : t * (1 - t) = 0 := by linear_combination -(h₁.1) + e
  linear_combination t * this

/-- On an elliptic `tnf a b`, `(0, 0)` has order `7` iff `(a, b) = (1 + t - t², t² - t³)` for a
unique `t`. -/
theorem seven_iff : addOrderOf (tnfOrigin a b h) = 7 ↔ ∃! t : K, a = 1 + t - t ^ 2 ∧ b = t ^ 2 - t ^ 3 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hb := tnf_b_ne_zero h
  obtain ⟨h3, e3⟩ := three_smul_origin h
  have h7 : (7 : ℕ) • tnfOrigin a b h = (3 : ℕ) • tnfOrigin a b h + (4 : ℕ) • tnfOrigin a b h := by
    rw [← add_nsmul]
  by_cases ha : a = 1
  · subst ha
    have h4 : (4 : ℕ) • tnfOrigin 1 b h = 0 := by
      have : (4 : ℕ) • tnfOrigin 1 b h = (3 : ℕ) • tnfOrigin 1 b h + tnfOrigin 1 b h := by
        rw [← succ_nsmul]
      rw [this, e3, tnfOrigin]
      exact Point.add_of_Y_eq (by simp) (by rw [tnf_negY]; ring)
    constructor
    · intro ho
      exfalso
      have h7' : (7 : ℕ) • tnfOrigin 1 b h = 0 := by
        have := addOrderOf_nsmul_eq_zero (tnfOrigin 1 b h)
        rwa [ho] at this
      rw [h7, h4, add_zero, e3] at h7'
      exact absurd h7' (by simp)
    · rintro ⟨t, ht, -⟩
      exact absurd rfl (ne_one_of_seven hb ht)
  · have hc : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : K, ℓ * (a - 1) = b + 1 - a := ⟨(b + 1 - a) / (a - 1), by field_simp⟩
    obtain ⟨h4, e4⟩ := four_smul_origin h ha ℓ hℓ
    rw [addOrderOf_eq_prime_iff, h7, add_eq_zero_iff_eq_neg, e3, e4, Point.neg_some,
      Point.some.injEq, tnf_negY]
    simp only [origin_ne_zero h, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hX, -⟩
      obtain ⟨t, ht⟩ : ∃ t : K, b = t * (a - 1) := ⟨b / (a - 1), by field_simp⟩
      have hℓt : ℓ = t - 1 := by
        refine mul_right_cancel₀ hc ?_
        linear_combination hℓ + ht
      subst hℓt
      have hat : a = 1 + t - t ^ 2 := by linear_combination -hX + ht
      refine ⟨t, ⟨hat, ?_⟩, fun t' ht' => seven_unique hb ht' ⟨hat, ?_⟩⟩
      · rw [ht, hat]; ring
      · rw [ht, hat]; ring
    · rintro ⟨t, ht, -⟩
      have hℓt : ℓ = t - 1 := by
        refine mul_right_cancel₀ hc ?_
        rw [hℓ, ht.2, ht.1]; ring
      subst hℓt
      rw [ht.2, ht.1]
      constructor <;> ring

end

end RamanujanPeterssonGeneral
