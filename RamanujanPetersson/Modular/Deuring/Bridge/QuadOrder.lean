module

public import Mathlib

/-!
# Units of a quadratic order `ℤ[ω]`, `ω² = sω - m`, `4m - s² > 0`

If `{1, ω}` is a `ℤ`-basis of `R` with `ω² = sω - m` and `4m - s² > 0`, then `x + yω` is a unit
exactly when `x² + sxy + my² = 1`, and counting these solutions gives `#Rˣ = 6, 4, 2` according as
`4m - s² = 3`, `4`, or neither.

## Main definitions

* `quadNorm`: the norm form `x² + sxy + my²` of `x + yω`.
* `unitCount`: `w(N) = 6, 4, 2` according as `N = 3`, `N = 4`, or neither.
* `coordMap`: the coordinate map `(x, y) ↦ x + yω`.

## Main results

* `isUnit_coordMap_iff`: `x + yω` is a unit iff `quadNorm s m (x, y) = 1`.
* `card_norm_one`: the equation `x² + sxy + my² = 1` has `unitCount (4m - s²)` solutions.
* `card_units_quadOrder`: `#Rˣ = unitCount (4m - s²)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- The norm form `x² + s x y + m y²` of `x + yω`. -/
def quadNorm (s m : ℤ) (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + s * p.1 * p.2 + m * p.2 ^ 2

/-- `#Oˣ` for the imaginary quadratic order `O` of discriminant `-N`: `6` if `N = 3`, `4` if
`N = 4`, and `2` otherwise. -/
def unitCount (N : ℤ) : ℕ := if N = 3 then 6 else if N = 4 then 4 else 2

variable {R : Type*} [CommRing R]

/-- The norm form is multiplicative: `(x + yω)(x' + y'ω)` has coordinates
`(xx' - myy', xy' + x'y + syy')`, and its norm is `quadNorm (x, y) * quadNorm (x', y')`. -/
lemma quadNorm_mul (s m : ℤ) (x y x' y' : ℤ) :
    quadNorm s m (x * x' - m * y * y', x * y' + x' * y + s * y * y') =
      quadNorm s m (x, y) * quadNorm s m (x', y') := by
  simp only [quadNorm]; ring

/-- `4 (x² + sxy + my²) = (2x + sy)² + (4m - s²) y²`. -/
lemma four_quadNorm (s m : ℤ) (p : ℤ × ℤ) :
    4 * quadNorm s m p = (2 * p.1 + s * p.2) ^ 2 + (4 * m - s ^ 2) * p.2 ^ 2 := by
  simp only [quadNorm]; ring

/-- The norm form `x² + sxy + my²` is nonnegative when `4m - s² > 0`. -/
lemma quadNorm_nonneg (s m : ℤ) (hN : 0 < 4 * m - s ^ 2) (p : ℤ × ℤ) : 0 ≤ quadNorm s m p := by
  have := four_quadNorm s m p
  nlinarith [sq_nonneg (2 * p.1 + s * p.2), sq_nonneg p.2]

/-- The coordinate map `ℤ × ℤ → R`, `(x, y) ↦ x + yω`. -/
def coordMap (ω : R) (p : ℤ × ℤ) : R := (p.1 : R) + (p.2 : R) * ω

/-- If `ω² = sω - m`, then `(x + yω)(x' + y'ω) = (xx' - myy') + (xy' + x'y + syy')ω`. -/
lemma coordMap_mul (ω : R) (s m : ℤ) (hω : ω ^ 2 = s * ω - m) (x y x' y' : ℤ) :
    coordMap ω (x, y) * coordMap ω (x', y') =
      coordMap ω (x * x' - m * y * y', x * y' + x' * y + s * y * y') := by
  simp only [coordMap]
  push_cast
  linear_combination (y * y' : R) * hω

/-- If `(x, y) ↦ x + yω` is a bijection `ℤ × ℤ → R`, `ω² = sω - m` and `4m - s² > 0`, then `x + yω`
is a unit of `R` iff `x² + sxy + my² = 1`. -/
lemma isUnit_coordMap_iff (ω : R) (s m : ℤ) (hω : ω ^ 2 = s * ω - m)
    (hN : 0 < 4 * m - s ^ 2) (hb : Function.Bijective (coordMap ω)) (p : ℤ × ℤ) :
    IsUnit (coordMap ω p) ↔ quadNorm s m p = 1 := by
  obtain ⟨x, y⟩ := p
  constructor
  · rintro ⟨u, hu⟩
    have huv := u.mul_inv
    obtain ⟨⟨x', y'⟩, hq⟩ := hb.2 (↑u⁻¹ : R)
    have h1 : coordMap ω (x * x' - m * y * y', x * y' + x' * y + s * y * y') =
        coordMap ω (1, 0) := by
      rw [← coordMap_mul ω s m hω, hq, ← hu, huv]
      simp [coordMap]
    have h2 := hb.1 h1
    have h3 := congrArg (quadNorm s m) h2
    rw [quadNorm_mul] at h3
    have h4 : quadNorm s m (1, 0) = 1 := by simp [quadNorm]
    rw [h4] at h3
    have a1 := quadNorm_nonneg s m hN (x, y)
    have a2 := quadNorm_nonneg s m hN (x', y')
    have := Int.eq_one_of_mul_eq_one_right a1 h3
    exact this
  · intro h
    refine ⟨⟨coordMap ω (x, y), coordMap ω (x + s * y, -y), ?_, ?_⟩, rfl⟩
    · rw [coordMap_mul ω s m hω]
      have : (x * (x + s * y) - m * y * (-y), x * (-y) + (x + s * y) * y + s * y * (-y)) =
          (1, 0) := by
        simp only [quadNorm] at h
        ext <;> simp <;> linarith
      rw [this]; simp [coordMap]
    · rw [mul_comm, coordMap_mul ω s m hω]
      have : (x * (x + s * y) - m * y * (-y), x * (-y) + (x + s * y) * y + s * y * (-y)) =
          (1, 0) := by
        simp only [quadNorm] at h
        ext <;> simp <;> linarith
      rw [this]; simp [coordMap]

/-- An integer `z` with `z² = 1` is `1` or `-1`. -/
lemma sq_eq_one_cases {z : ℤ} (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have : (z - 1) * (z + 1) = 0 := by linarith [h, show (z - 1) * (z + 1) = z ^ 2 - 1 by ring]
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- An integer `z` with `z² = 0` is `0`. -/
lemma sq_eq_zero_cases' {z : ℤ} (h : z ^ 2 = 0) : z = 0 := by simpa using h

/-- If `4m - s² ≥ 3` and `x² + sxy + my² = 1`, then `y ∈ {0, 1, -1}`. -/
lemma norm_y_cases (s m : ℤ) (hN : 4 ≤ 4 * m - s ^ 2 + 1) (x y : ℤ) (h : quadNorm s m (x, y) = 1) :
    y = 0 ∨ y = 1 ∨ y = -1 := by
  have h4 := four_quadNorm s m (x, y)
  rw [h] at h4
  simp only at h4
  have : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x + s * y), sq_nonneg y]
  have : |y| ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
  rcases abs_le.1 this with ⟨h1, h2⟩
  omega

/-- `4m - s² > 0` forces `4m - s² ≥ 3`, since `4m - s² ≡ 0` or `3 (mod 4)`. -/
lemma three_le_of_pos (s m : ℤ) (hN : 0 < 4 * m - s ^ 2) : 3 ≤ 4 * m - s ^ 2 := by
  obtain ⟨j, hj | hj⟩ : ∃ j, s = 2 * j ∨ s = 2 * j + 1 := ⟨s / 2, by omega⟩
  · subst hj
    have : 4 * m - (2 * j) ^ 2 = 4 * (m - j ^ 2) := by ring
    omega
  · subst hj
    have : 4 * m - (2 * j + 1) ^ 2 = 4 * (m - j ^ 2 - j) - 1 := by ring
    omega

/-- For `4m - s² > 0`, the number of `(x, y) ∈ ℤ²` with `x² + sxy + my² = 1` is
`unitCount (4m - s²)`. -/
lemma card_norm_one (s m : ℤ) (hN : 0 < 4 * m - s ^ 2) :
    Nat.card {p : ℤ × ℤ // quadNorm s m p = 1} = unitCount (4 * m - s ^ 2) := by
  have key : ∀ x y : ℤ, quadNorm s m (x, y) = 1 ↔
      (2 * x + s * y) ^ 2 + (4 * m - s ^ 2) * y ^ 2 = 4 := by
    intro x y
    have := four_quadNorm s m (x, y)
    simp only at this
    constructor <;> intro h <;> linarith
  have hset : ∀ T : Finset (ℤ × ℤ), (∀ p, p ∈ T ↔ quadNorm s m p = 1) →
      Nat.card {p : ℤ × ℤ // quadNorm s m p = 1} = T.card := by
    intro T hT
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => (hT p).symm),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  by_cases h3 : 4 * m - s ^ 2 = 3
  · have hs : ∃ k, s = 2 * k + 1 := by
      refine ⟨(s - 1) / 2, ?_⟩
      have : s % 2 = 1 := by
        by_contra hc
        obtain ⟨j, hj⟩ : ∃ j, s = 2 * j := ⟨s / 2, by omega⟩
        subst hj
        have : 4 * (m - j ^ 2) = 3 := by nlinarith
        omega
      omega
    obtain ⟨k, rfl⟩ := hs
    have hm : m = k ^ 2 + k + 1 := by nlinarith
    subst hm
    rw [unitCount, ite_eq_left h3]
    rw [hset {(1, 0), (-1, 0), (-k, 1), (-k - 1, 1), (k + 1, -1), (k, -1)}]
    · repeat rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff] <;> omega)]
      simp
    · rintro ⟨x, y⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, key]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          ring_nf
      · intro h
        have hy := norm_y_cases (2 * k + 1) (k ^ 2 + k + 1) (by omega) x y ((key x y).2 h)
        rcases hy with rfl | rfl | rfl
        · have : (2 * x) ^ 2 = 4 := by nlinarith
          have : x ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with rfl | rfl <;> simp
        · have : (2 * x + (2 * k + 1)) ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with h | h
          · have : x = -k := by omega
            simp [this]
          · have : x = -k - 1 := by omega
            simp [this]
        · have : (2 * x - (2 * k + 1)) ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with h | h
          · have : x = k + 1 := by omega
            simp [this]
          · have : x = k := by omega
            simp [this]
  by_cases h4 : 4 * m - s ^ 2 = 4
  · have hs : ∃ k, s = 2 * k := by
      refine ⟨s / 2, ?_⟩
      have : s % 2 = 0 := by
        by_contra hc
        obtain ⟨j, hj⟩ : ∃ j, s = 2 * j + 1 := ⟨s / 2, by omega⟩
        subst hj
        have : 4 * (m - j ^ 2 - j) = 5 := by nlinarith
        omega
      omega
    obtain ⟨k, rfl⟩ := hs
    have hm : m = k ^ 2 + 1 := by nlinarith
    subst hm
    rw [unitCount, ite_eq_right h3, ite_eq_left h4]
    rw [hset {(1, 0), (-1, 0), (-k, 1), (k, -1)}]
    · repeat rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff])]
      simp
    · rintro ⟨x, y⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, key]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          ring_nf
      · intro h
        have hy := norm_y_cases (2 * k) (k ^ 2 + 1) (by omega) x y ((key x y).2 h)
        rcases hy with rfl | rfl | rfl
        · have : x ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with rfl | rfl <;> simp
        · have : (2 * x + 2 * k * 1) ^ 2 = 0 := by nlinarith
          have := sq_eq_zero_cases' this
          have : x = -k := by omega
          simp [this]
        · have : (2 * x + 2 * k * (-1)) ^ 2 = 0 := by nlinarith
          have := sq_eq_zero_cases' this
          have : x = k := by omega
          simp [this]
  · rw [unitCount, ite_eq_right h3, ite_eq_right h4]
    rw [hset {(1, 0), (-1, 0)}]
    · simp
    · rintro ⟨x, y⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, key]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring_nf
      · intro h
        have hy := norm_y_cases s m (by have := three_le_of_pos s m hN; omega) x y ((key x y).2 h)
        rcases hy with rfl | rfl | rfl
        · have : x ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with rfl | rfl <;> simp
        · exfalso
          have h5 : 5 ≤ 4 * m - s ^ 2 := by have := three_le_of_pos s m hN; omega
          have h' := h
          nlinarith [sq_nonneg (2 * x + s * 1)]
        · exfalso
          have h5 : 5 ≤ 4 * m - s ^ 2 := by have := three_le_of_pos s m hN; omega
          have h' := h
          nlinarith [sq_nonneg (2 * x + s * (-1))]

/-- Units of `ℤ[ω]`: if `(x, y) ↦ x + yω` is a bijection `ℤ × ℤ → R`, `ω² = sω - m` and
`4m - s² > 0`, then `#Rˣ = unitCount (4m - s²)`. -/
theorem card_units_quadOrder (ω : R) (s m : ℤ) (hω : ω ^ 2 = s * ω - m)
    (hN : 0 < 4 * m - s ^ 2) (hb : Function.Bijective (coordMap ω)) :
    Nat.card Rˣ = unitCount (4 * m - s ^ 2) := by
  rw [← card_norm_one s m hN]
  let e1 : Rˣ ≃ {r : R // IsUnit r} :=
    Equiv.ofBijective (fun u : Rˣ => (⟨u, u.isUnit⟩ : {r : R // IsUnit r}))
      ⟨fun a b h => Units.ext (congrArg Subtype.val h), fun r => ⟨r.2.unit, rfl⟩⟩
  let e2 : {p : ℤ × ℤ // IsUnit (coordMap ω p)} ≃ {r : R // IsUnit r} :=
    Equiv.subtypeEquiv (Equiv.ofBijective _ hb) fun _ => Iff.rfl
  let e3 : {p : ℤ × ℤ // IsUnit (coordMap ω p)} ≃ {p : ℤ × ℤ // quadNorm s m p = 1} :=
    Equiv.subtypeEquivRight fun p => isUnit_coordMap_iff ω s m hω hN hb p
  exact Nat.card_congr (e1.trans (e2.symm.trans e3))

end RamanujanPetersson
