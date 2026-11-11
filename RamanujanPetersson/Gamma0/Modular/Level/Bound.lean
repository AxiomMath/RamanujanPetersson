module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.BoundNonEll

/-!
# The non-elliptic terms of the trace are small

For `N ≥ 5`, even `w` and a prime `p ∤ N`, the non-elliptic part `bdryCombo N w p n` of the trace
of `heckeSeq` on `VMod N w` is `2 pⁿ + O((n + 1)^d p^(n(w+1)/2))` for `w = 0` and
`O((n + 1)^d p^(n(w+1)/2))` for `w > 0`.

## Main results

* `bdryCombo_bound`: there are `C` and `d` with
  `‖bdryCombo N w p n - (if w = 0 then 2 pⁿ else 0)‖ ≤ C (n + 1)^d r^n` for all `n ≥ 1`, where
  `r = ramanujanRadius p (w + 2) = p^((w+1)/2)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

private theorem sqrt_pow_eq_radius (p : ℕ) (hp : 1 ≤ p) (w n : ℕ) :
    Real.sqrt ((p : ℝ) ^ n) ^ (w + 1) = ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  have hp0 : (0 : ℝ) ≤ p := by positivity
  unfold ramanujanRadius
  have h1 : Real.sqrt ((p : ℝ) ^ n) = (p : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0]; congr 1; ring
  rw [h1, ← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) / 2)), ← Real.rpow_mul hp0,
    ← Real.rpow_natCast ((p : ℝ) ^ _) n, ← Real.rpow_mul hp0]
  congr 1
  push_cast
  ring

private theorem one_le_radius (p : ℕ) (hp : 1 ≤ p) (w : ℕ) : 1 ≤ ramanujanRadius p ((w : ℤ) + 2) := by
  unfold ramanujanRadius
  apply Real.one_le_rpow (by exact_mod_cast hp)
  push_cast
  linarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

private theorem card_divisors_prime_pow' (p : ℕ) (hp : p.Prime) (n : ℕ) : ((p ^ n).divisors.card : ℝ) = n + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]; push_cast; ring

/-- For `N ≥ 5`, even `w` and a prime `p ∤ N`, there are `C` and `d` such that for all `n ≥ 1`,
`‖bdryCombo N w p n - (if w = 0 then 2 pⁿ else 0)‖ ≤ C (n + 1)^d (ramanujanRadius p (w + 2))^n`. -/
theorem bdryCombo_bound (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖bdryCombo N w p n - (if w = 0 then 2 * (p : ℂ) ^ n else 0)‖ ≤
        C * (n + 1) ^ d * ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hunit : ∀ k : ℕ, IsUnit (((p ^ k : ℕ)) : ZMod N) := fun k =>
    (ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN))
  refine ⟨2 * (N : ℝ) ^ 2 * (w + 4) + 2, 1, fun n hn => ?_⟩
  have hR := one_le_radius p hp1 w
  set r := ramanujanRadius p ((w : ℤ) + 2) with hr
  have hrn : 1 ≤ r ^ n := one_le_pow₀ hR
  have hσ := sigma_prime_pow_combo p hp n hn
  have hE1 := nonEll_sub_le N hN w hw 1 (p ^ n) (Nat.one_le_pow _ _ hp.pos)
    (by simpa using hunit n)
  rw [Nat.cast_pow, sqrt_pow_eq_radius p hp1, card_divisors_prime_pow' p hp] at hE1
  set E1 := nonEll N w 1 (p ^ n) - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 (p ^ n) : ℂ) else 0)
    with hE1def
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hw0 : (0 : ℝ) ≤ w := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  by_cases h2 : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hE2 := nonEll_sub_le N hN w hw p (p ^ k) (Nat.one_le_pow _ _ hp.pos)
      (by rw [← pow_succ']; exact hunit _)
    rw [Nat.cast_pow, card_divisors_prime_pow' p hp] at hE2
    set E2 := nonEll N w p (p ^ k) - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 (p ^ k) : ℂ) else 0)
      with hE2def
    have key : bdryCombo N w p (k + 2) - (if w = 0 then 2 * (p : ℂ) ^ (k + 2) else 0) =
        E1 - (p : ℂ) * E2 + (if w = 0 then 2 else 0) := by
      unfold bdryCombo
      simp only [ite_eq_left h2, Nat.add_sub_cancel] at hσ ⊢
      rw [hE1def, hE2def]
      by_cases hw0' : w = 0
      · simp only [hw0', ite_true] at hσ ⊢
        linear_combination 2 * hσ
      · simp only [hw0', ite_false]; ring
    have hpow : (p : ℝ) * ((p : ℝ) ^ w * Real.sqrt ((p : ℝ) ^ k) ^ (w + 1)) = r ^ (k + 2) := by
      have h0 := sqrt_pow_eq_radius p hp1 w (k + 2)
      have : Real.sqrt ((p : ℝ) ^ (k + 2)) = p * Real.sqrt ((p : ℝ) ^ k) := by
        rw [pow_add, mul_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [this, mul_pow] at h0
      rw [hr]; rw [← h0]; ring
    have hn' : ((k + 2 : ℕ) : ℝ) = k + 2 := by push_cast; ring
    rw [key]
    have h3 : ‖E1 - (p : ℂ) * E2 + (if w = 0 then 2 else 0)‖ ≤ ‖E1‖ + p * ‖E2‖ + 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by simp)) ?_)
      split_ifs <;> simp
    have hE2' : (p : ℝ) * ‖E2‖ ≤ (N : ℝ) ^ 2 * (2 * (k + 1) + w + 2) * r ^ (k + 2) := by
      calc (p : ℝ) * ‖E2‖ ≤ (p : ℝ) * ((p : ℝ) ^ w * (N : ℝ) ^ 2 * (2 * (k + 1) + w + 2) *
            Real.sqrt ((p : ℝ) ^ k) ^ (w + 1)) := by gcongr
        _ = _ := by rw [← hpow]; ring
    simp only [Nat.cast_one, one_pow] at hE1
    rw [hn'] at hE1
    rw [hn'] 
    have hA : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hRn : 0 ≤ r ^ (k + 2) := by linarith
    have f1 : 0 ≤ (N : ℝ) ^ 2 * r ^ (k + 2) * (2 * w * k + 4 * w + 4 * k + 12) := by positivity
    have f2 : 0 ≤ ((k : ℝ) + 3) * r ^ (k + 2) - 1 := by nlinarith
    refine h3.trans ?_
    rw [pow_one]
    simp only [hr] at hE2' f1 f2 ⊢
    push_cast at hE1
    nlinarith [hE1, hE2', f1, f2]
  · have hn1 : n = 1 := by omega
    subst hn1
    have key : bdryCombo N w p 1 - (if w = 0 then 2 * (p : ℂ) ^ 1 else 0) =
        E1 + (if w = 0 then 2 else 0) := by
      unfold bdryCombo
      simp only [ite_eq_right h2] at hσ ⊢
      rw [hE1def]
      by_cases hw0' : w = 0
      · simp only [hw0', ite_true] at hσ ⊢
        linear_combination 2 * hσ
      · simp only [hw0', ite_false]; ring
    rw [key]
    have h3 : ‖E1 + (if w = 0 then 2 else 0)‖ ≤ ‖E1‖ + 2 :=
      (norm_add_le _ _).trans (add_le_add le_rfl (by split_ifs <;> simp))
    simp only [Nat.cast_one, one_pow] at hE1
    have hA : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    rw [← hr, pow_one] at hE1
    rw [pow_one] at hrn ⊢
    have f1 : 0 ≤ (N : ℝ) ^ 2 * r * (w + 4) := by positivity
    refine h3.trans ?_
    push_cast
    nlinarith [hE1, f1, hrn]

end RamanujanPeterssonGeneral
