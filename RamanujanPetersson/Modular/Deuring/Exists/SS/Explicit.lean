module

public import RamanujanPetersson.EllipticCurve.QuadraticTwistTrace
public import RamanujanPetersson.Modular.Basic

/-!
# Explicit trace-zero curves (`j = 1728`, `j = 0`)

Over any finite field `F` of odd characteristic, by `traceFrob_eq_neg_sum`
(`a = -∑ χ(x³ + a x + b)`):
* if `-1` is not a square, `y² = x³ + a x` has trace `0` (`x ↦ -x` negates the summand);
* if `#F ≡ 2 mod 3`, `y² = x³ + b` has trace `0` (`x ↦ x³` is a bijection, `∑ χ(u + b) = 0`).

## Main results

* `traceFrob_shortW_a_zero_of_not_isSquare`: `y² = x³ + ax` has trace `0` if `-1` is a non-square.
* `traceFrob_shortW_zero_b_of_card_mod_three`: `y² = x³ + b` has trace `0` if `#F ≡ 2 mod 3`.
-/

@[expose] public section

namespace RamanujanPetersson

private lemma shortW_Δ {F : Type*} [Field F] (a b : F) :
    (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma isElliptic_shortW_aux {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortW a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortW_Δ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  exact mul_ne_zero (neg_ne_zero.mpr h16) h

private lemma two_ne_zero_of_ringChar {F : Type*} [Field F] (hF : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := Ring.two_ne_zero hF

/-- Over a finite field of odd characteristic in which `-1` is not a square, `y² = x³ + ax` has
trace `0` for every `a ≠ 0`. -/
theorem traceFrob_shortW_a_zero_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (h1 : ¬ IsSquare (-1 : F)) (a : F) (ha : a ≠ 0) :
    traceFrob (shortW a 0) = 0 := by
  classical
  have h2 := two_ne_zero_of_ringChar hF
  have := isElliptic_shortW_aux h2 a 0 (by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    exact mul_ne_zero (by
      have : (4 : F) = 2 ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero _ h2) (pow_ne_zero _ ha))
  rw [traceFrob_eq_neg_sum hF _ rfl rfl, neg_eq_zero]
  have hχ : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr h1
  set S := ∑ x : F, quadraticChar F (x ^ 3 + (shortW a 0).a₂ * x ^ 2 + (shortW a 0).a₄ * x +
    (shortW a 0).a₆) with hS
  have : S = -S := by
    conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.neg F)]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : (-x) ^ 3 + (shortW a 0).a₂ * (-x) ^ 2 + (shortW a 0).a₄ * (-x) + (shortW a 0).a₆ =
        (-1) * (x ^ 3 + (shortW a 0).a₂ * x ^ 2 + (shortW a 0).a₄ * x + (shortW a 0).a₆) := by
      simp [shortW]; ring
    change quadraticChar F ((-x) ^ 3 + (shortW a 0).a₂ * (-x) ^ 2 + (shortW a 0).a₄ * (-x) +
      (shortW a 0).a₆) = _
    rw [e, map_mul, hχ]; ring
  omega

/-- Over a finite field `F` of odd characteristic with `#F ≡ 2 mod 3`, `y² = x³ + b` has trace `0`
for every `b ≠ 0`. -/
theorem traceFrob_shortW_zero_b_of_card_mod_three {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 3 = 2) (b : F) (hb : b ≠ 0) :
    traceFrob (shortW 0 b) = 0 := by
  classical
  have h2 := two_ne_zero_of_ringChar hF
  have h27 : (27 : F) ≠ 0 := by
    intro h
    obtain ⟨n, hn, hc⟩ := FiniteField.card F (ringChar F)
    have hdv : ringChar F ∣ 27 := ringChar.dvd (by exact_mod_cast h)
    have hp3 : ringChar F = 3 := by
      have : ringChar F ∣ 3 ^ 3 := by simpa using hdv
      exact (Nat.prime_dvd_prime_iff_eq hn Nat.prime_three).mp (hn.dvd_of_dvd_pow this)
    have : 3 ∣ Fintype.card F := by
      rw [hc, hp3]; exact dvd_pow_self 3 (by exact_mod_cast n.pos.ne')
    omega
  have := isElliptic_shortW_aux h2 0 b (by simp [h27, hb])
  rw [traceFrob_eq_neg_sum hF _ rfl rfl, neg_eq_zero]
  have hinj : Function.Injective (fun x : F => x ^ 3) := by
    intro x y hxy
    simp only at hxy
    by_cases hy : y = 0
    · subst hy; simpa using hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hy (by simpa using hxy.symm)
    have hz : (x / y) ^ 3 = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
    have hz0 : x / y ≠ 0 := div_ne_zero hx hy
    have hq := FiniteField.pow_card_sub_one_eq_one (x / y) hz0
    have hk : Fintype.card F - 1 = 3 * (Fintype.card F / 3) + 1 := by
      have := Fintype.card_pos (α := F); omega
    rw [hk, pow_succ, pow_mul, hz, one_pow, one_mul] at hq
    exact (div_eq_one_iff_eq hy).mp hq
  have hbij := Finite.injective_iff_bijective.mp hinj
  have e : ∀ x : F, x ^ 3 + (shortW 0 b).a₂ * x ^ 2 + (shortW 0 b).a₄ * x + (shortW 0 b).a₆ =
      x ^ 3 + b := by
    intro x; simp [shortW]
  simp only [e]
  have h1 := Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun u => quadraticChar F (u + b))
  simp only [Equiv.ofBijective_apply] at h1
  rw [h1]
  have h2' := Equiv.sum_comp (Equiv.addRight b) (fun u => quadraticChar F u)
  simp only [Equiv.coe_addRight] at h2'
  rw [h2']
  exact quadraticChar_sum_zero hF

end RamanujanPetersson
