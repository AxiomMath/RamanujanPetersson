module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Integer linear algebra for two quadratic orders

Let `K` be a field of characteristic zero, `ℓ` a prime, and `ω, ω' ∈ K` with `1, ω` and `1, ω'`
each linearly independent over `ℤ`, `π = a + c ω = a' + c' ω'`, `ℓ ω' ∈ ℤ + ℤ ω` and
`ℓ ω ∈ ℤ + ℤ ω'`. If `ω ∈ ℤ + ℤ ω'`, then `|c| ∣ |c'| ∣ ℓ |c|`; if `ω ∉ ℤ + ℤ ω'` and `ω`, `ω'` are
integral over `ℤ`, then `ℓ |c'| = |c|`.

## Main results

* `dvd_of_mul_eq_of_isIntegral`: if `z` is integral over `ℤ` and `ℓ z = u` with `ℓ, u ∈ ℤ`,
  `ℓ ≠ 0`, then `ℓ ∣ u`.
* `order_rel`: `v1 v2 = ℓ²`, `ℓ c = c' v1` and `c v2 = ℓ c'`.
* `order_conductors_of_mem`: `|c| ∣ |c'| ∣ ℓ |c|` when `ω ∈ ℤ + ℤ ω'`.
* `order_conductors_of_not_mem`: `ℓ |c'| = |c|` when `ω ∉ ℤ + ℤ ω'`.
-/

@[expose] public section

namespace RamanujanPetersson

variable {K : Type*} [Field K] [CharZero K]

/-- If `z ∈ K` is integral over `ℤ`, `ℓ ≠ 0` and `ℓ z = u` with `ℓ u : ℤ`, then `ℓ ∣ u`. -/
theorem dvd_of_mul_eq_of_isIntegral {z : K} (hz : IsIntegral ℤ z) {ℓ u : ℤ} (hℓ : ℓ ≠ 0)
    (h : (ℓ : K) * z = u) : ℓ ∣ u := by
  have hq : z = (((u : ℚ) / ℓ : ℚ) : K) := by
    have hℓK : (ℓ : K) ≠ 0 := by exact_mod_cast hℓ
    push_cast
    field_simp
    rw [← h]; ring
  have hint : IsIntegral ℤ ((u : ℚ) / ℓ) := by
    let : Algebra ℚ K := (Rat.castHom K).toAlgebra
    have hinj : Function.Injective ((algebraMap ℚ K).toIntAlgHom) := (algebraMap ℚ K).injective
    rw [hq] at hz
    exact (isIntegral_algHom_iff _ hinj).1 hz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hℓq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ
  refine ⟨y, ?_⟩
  have : (u : ℚ) = ℓ * y := by
    have hy' : (y : ℚ) = (u : ℚ) / ℓ := by simpa using hy
    rw [eq_div_iff hℓq] at hy'
    linarith
  exact_mod_cast this


section Rel

variable {ω ω' : K} {a c a' c' u1 v1 u2 v2 : ℤ} {ℓ : ℕ}

omit [CharZero K] in
/-- If `1, ω` and `1, ω'` each linearly independent over `ℤ`, `a + c ω = a' + c' ω'`,
`ℓ ω' = u1 + v1 ω` and `ℓ ω = u2 + v2 ω'`, then `v1 v2 = ℓ²`, `ℓ c = c' v1` and `c v2 = ℓ c'`. -/
theorem order_rel (hind : ∀ A B : ℤ, (A : K) + B * ω = 0 → A = 0 ∧ B = 0)
    (hind' : ∀ A B : ℤ, (A : K) + B * ω' = 0 → A = 0 ∧ B = 0)
    (hπ : (a : K) + c * ω = a' + c' * ω')
    (h1 : (ℓ : K) * ω' = u1 + v1 * ω) (h2 : (ℓ : K) * ω = u2 + v2 * ω') :
    v1 * v2 = (ℓ : ℤ) ^ 2 ∧ (ℓ : ℤ) * c = c' * v1 ∧ c * v2 = (ℓ : ℤ) * c' := by
  have E1 : (((-(ℓ * u1 + v1 * u2) : ℤ)) : K) + ((((ℓ : ℤ) ^ 2 - v1 * v2 : ℤ)) : K) * ω' = 0 := by
    push_cast
    linear_combination (ℓ : K) * h1 + (v1 : K) * h2
  have E2 : ((ℓ * a - ℓ * a' - c' * u1 : ℤ) : K) + (((ℓ : ℤ) * c - c' * v1 : ℤ) : K) * ω = 0 := by
    push_cast
    linear_combination (ℓ : K) * hπ + (c' : K) * h1
  have E3 : ((ℓ * a + c * u2 - ℓ * a' : ℤ) : K) + ((c * v2 - (ℓ : ℤ) * c' : ℤ) : K) * ω' = 0 := by
    push_cast
    linear_combination (ℓ : K) * hπ - (c : K) * h2
  refine ⟨?_, ?_, ?_⟩
  · have := (hind' _ _ E1).2; linarith
  · have := (hind _ _ E2).2; linarith
  · have := (hind' _ _ E3).2; linarith

/-- If `ℓ` is prime and `v1 v2 = ℓ²`, then `|v1|` is `1`, `ℓ` or `ℓ²`. -/
theorem natAbs_cases_of_mul_eq (hℓ : ℓ.Prime) {v1 v2 : ℤ} (h : v1 * v2 = (ℓ : ℤ) ^ 2) :
    v1.natAbs = 1 ∨ v1.natAbs = ℓ ∨ v1.natAbs = ℓ ^ 2 := by
  have hd : v1.natAbs ∣ ℓ ^ 2 := by
    have : v1 ∣ (ℓ : ℤ) ^ 2 := ⟨v2, h.symm⟩
    have := Int.natAbs_dvd_natAbs.2 this
    simpa [Int.natAbs_pow] using this
  obtain ⟨i, hi, hv⟩ := (Nat.dvd_prime_pow hℓ).1 hd
  interval_cases i <;> simp_all

omit [CharZero K] in
/-- Let `ℓ` be prime, `1, ω` and `1, ω'` each linearly independent over `ℤ`,
`a + c ω = a' + c' ω'`, `ℓ ω' = u1 + v1 ω` and `ℓ ω = u2 + v2 ω'`. If `ω ∈ ℤ + ℤ ω'`, then
`|c| ∣ |c'|` and `|c'| ∣ ℓ |c|`. -/
theorem order_conductors_of_mem (hℓ : ℓ.Prime)
    (hind : ∀ A B : ℤ, (A : K) + B * ω = 0 → A = 0 ∧ B = 0)
    (hind' : ∀ A B : ℤ, (A : K) + B * ω' = 0 → A = 0 ∧ B = 0)
    (hπ : (a : K) + c * ω = a' + c' * ω')
    (h1 : (ℓ : K) * ω' = u1 + v1 * ω) (h2 : (ℓ : K) * ω = u2 + v2 * ω')
    (hmem : ∃ u3 v3 : ℤ, ω = u3 + v3 * ω') :
    c.natAbs ∣ c'.natAbs ∧ c'.natAbs ∣ ℓ * c.natAbs := by
  obtain ⟨hv, e2, e3⟩ := order_rel hind hind' hπ h1 h2
  obtain ⟨u3, v3, h3⟩ := hmem
  have hv2 : v2 = ℓ * v3 := by
    have E : ((ℓ * u3 - u2 : ℤ) : K) + ((ℓ * v3 - v2 : ℤ) : K) * ω' = 0 := by
      push_cast
      linear_combination h2 - (ℓ : K) * h3
    have := (hind' _ _ E).2; linarith
  have hℓ2 := hℓ.two_le
  rcases natAbs_cases_of_mul_eq hℓ hv with h | h | h
  · have : c'.natAbs = ℓ * c.natAbs := by
      have := congrArg Int.natAbs e2
      simp only [Int.natAbs_mul, Int.natAbs_natCast, h, mul_one] at this
      exact this.symm
    exact ⟨⟨ℓ, by rw [this]; ring⟩, by rw [this]⟩
  · have : c'.natAbs = c.natAbs := by
      have := congrArg Int.natAbs e2
      simp only [Int.natAbs_mul, Int.natAbs_natCast, h] at this
      have hpos : 0 < ℓ := hℓ.pos
      exact (Nat.eq_of_mul_eq_mul_left hpos (by linarith : ℓ * c'.natAbs = ℓ * c.natAbs)).symm ▸ rfl
    rw [this]; exact ⟨dvd_rfl, Dvd.intro_left _ rfl⟩
  · exfalso
    have : v1 * (ℓ * v3) = (ℓ : ℤ) ^ 2 := by rw [← hv2]; exact hv
    have h4 : v1 * v3 = ℓ := by
      have hℓz : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      apply mul_left_cancel₀ hℓz
      linarith [this, show (ℓ : ℤ) ^ 2 = ℓ * ℓ by ring]
    have : v1.natAbs ∣ ℓ := by
      have : v1 ∣ (ℓ : ℤ) := ⟨v3, h4.symm⟩
      simpa using Int.natAbs_dvd_natAbs.2 this
    have := Nat.le_of_dvd hℓ.pos this
    rw [h] at this
    nlinarith

/-- Let `ℓ` be prime, `ω` and `ω'` integral over `ℤ`, `1, ω` and `1, ω'` each linearly independent
over `ℤ`, `a + c ω = a' + c' ω'`, `ℓ ω' = u1 + v1 ω` and `ℓ ω = u2 + v2 ω'`. If `ω ∉ ℤ + ℤ ω'`,
then `ℓ |c'| = |c|`. -/
theorem order_conductors_of_not_mem (hℓ : ℓ.Prime)
    (hω : IsIntegral ℤ ω) (hω' : IsIntegral ℤ ω')
    (hind : ∀ A B : ℤ, (A : K) + B * ω = 0 → A = 0 ∧ B = 0)
    (hind' : ∀ A B : ℤ, (A : K) + B * ω' = 0 → A = 0 ∧ B = 0)
    (hπ : (a : K) + c * ω = a' + c' * ω')
    (h1 : (ℓ : K) * ω' = u1 + v1 * ω) (h2 : (ℓ : K) * ω = u2 + v2 * ω')
    (hnot : ¬ ∃ u3 v3 : ℤ, ω = u3 + v3 * ω') :
    ℓ * c'.natAbs = c.natAbs := by
  obtain ⟨hv, e2, e3⟩ := order_rel hind hind' hπ h1 h2
  have hℓz : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hℓK : (ℓ : K) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have key : (ℓ : ℤ) ∣ v2 → False := by
    rintro ⟨w, hw⟩
    apply hnot
    have hz : IsIntegral ℤ (ω - w * ω') := by
      refine hω.sub ?_
      have : IsIntegral ℤ ((w : K)) := by
        have := (isIntegral_algebraMap (R := ℤ) (A := K) (x := w))
        simpa using this
      exact this.mul hω'
    have hu : (ℓ : K) * (ω - w * ω') = (u2 : ℤ) := by
      rw [hw] at h2; push_cast at h2
      linear_combination h2
    obtain ⟨u3, hu3⟩ := dvd_of_mul_eq_of_isIntegral hz hℓz (by exact_mod_cast hu)
    refine ⟨u3, w, ?_⟩
    have : (ℓ : K) * (ω - w * ω' - u3) = 0 := by
      push_cast [hu3] at hu
      linear_combination hu
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hℓK
    · linear_combination h0
  rcases natAbs_cases_of_mul_eq hℓ hv with h | h | h
  · exfalso
    apply key
    have : v2.natAbs = ℓ ^ 2 := by
      have := congrArg Int.natAbs hv
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, h, one_mul] at this
      exact this
    have : (ℓ : ℤ) ∣ (v2.natAbs : ℤ) := by
      rw [this]; push_cast; exact Dvd.intro_left _ (by ring)
    exact (Int.dvd_natAbs).1 this
  · exfalso
    apply key
    have : v2.natAbs = ℓ := by
      have := congrArg Int.natAbs hv
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, h] at this
      have hpos : 0 < ℓ := hℓ.pos
      nlinarith
    have : (ℓ : ℤ) ∣ (v2.natAbs : ℤ) := by rw [this]
    exact (Int.dvd_natAbs).1 this
  · have := congrArg Int.natAbs e2
    simp only [Int.natAbs_mul, Int.natAbs_natCast, h] at this
    have hpos : 0 < ℓ := hℓ.pos
    have h3 : ℓ * c.natAbs = ℓ * (ℓ * c'.natAbs) := by rw [this]; ring
    exact (Nat.eq_of_mul_eq_mul_left hpos h3).symm

end Rel

end RamanujanPetersson
