module

public import RamanujanPetersson.Modular.Deuring.HurwitzPrimeSq
public import RamanujanPetersson.Modular.Deuring.PrimForms
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex

/-!
# The values of `hurwitzP` at the supersingular traces

For `p ≥ 5`:
* `n` even, `t = 0`: `hurwitzP p (4 p^(2m)) = (1 - χ₋₄(p)) / 2`;
* `n` even, `t² = q`: `hurwitzP p (3 p^(2m)) = (1 - χ₋₃(p)) / 3`;
* `n` odd, `t = 0`: `hurwitzP p (4 p^(2k+1)) = h(-4p) + [p ≡ 3 mod 4] h(-p)`.

The relation `hurwitzP p (p² M) = hurwitzP p M - (-M/p) H(M)` (`hurwitzP_sq_mul`) telescopes down
to `m = 0` (resp. `k = 0`); there `hurwitzP p M = H(M)` (`p² ∤ M`), with `H(4) = 1/2`, `H(3) = 1/3`
and `H(4p) = h(-4p) + [p ≡ 3 (4)] h(-p)`, and the Jacobi symbols `(-4/p)`, `(-3/p)` are given by
quadratic reciprocity.

## Main results

* `hurwitzP_four_pow_even`: `hurwitzP p (4 p^(2m)) = [p ≡ 3 mod 4]`.
* `hurwitzP_three_pow_even`: `hurwitzP p (3 p^(2m)) = (2/3) [p ≡ 2 mod 3]`.
* `hurwitzP_four_pow_odd`: `hurwitzP p (4 p^(2k+1)) = h(-4p) + [p ≡ 3 mod 4] h(-p)`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- A prime `p ≥ 5` is odd. -/
lemma p_odd (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) : p % 2 = 1 := by
  rcases hp.out.eq_two_or_odd with h | h <;> omega

/-- For a prime `p ≥ 5`, `(-4/p)` is `-1` if `p ≡ 3 mod 4` and `1` otherwise. -/
lemma jacobi_neg_four (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    jacobiSym (-4) p = if p % 4 = 3 then -1 else 1 := by
  have h2 := p_odd p hp5
  rw [jacobiSym.mod_right (-4) (Nat.odd_iff.mpr h2)]
  have h16 : p % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have h4 : p % 4 = p % 16 % 4 := by omega
  have e : ((-4 : ℤ).natAbs) = 4 := rfl
  rw [e, show 4 * 4 = 16 by norm_num, h4]
  have : p % 16 % 2 = 1 := by omega
  generalize p % 16 = r at *
  interval_cases r <;> first | omega | decide +kernel

/-- For a prime `p ≥ 5`, `(-3/p)` is `-1` if `p ≡ 2 mod 3` and `1` otherwise. -/
lemma jacobi_neg_three (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    jacobiSym (-3) p = if p % 3 = 2 then -1 else 1 := by
  have h2 := p_odd p hp5
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : p.Prime)).1 (by omega)
    omega
  rw [jacobiSym.mod_right (-3) (Nat.odd_iff.mpr h2)]
  have h12 : p % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have h3' : p % 3 = p % 12 % 3 := by omega
  have e : ((-3 : ℤ).natAbs) = 3 := rfl
  rw [e, show 4 * 3 = 12 by norm_num, h3']
  have : p % 12 % 2 = 1 := by omega
  have : p % 12 % 3 ≠ 0 := by omega
  generalize p % 12 = r at *
  interval_cases r <;> first | omega | decide +kernel

/-- `hurwitzP p M = H(M)` when `p² ∤ M`. -/
lemma hurwitzP_of_not_dvd (p : ℕ) (M : ℤ) (h : ¬ (p : ℤ) ^ 2 ∣ M) : hurwitzP p M = hurwitz M := by
  unfold hurwitzP; rw [ite_eq_right h, sub_zero]

/-- For a prime `p ≥ 5` and `M > 0` with `p ∣ M`, `hurwitzP p (p² M) = hurwitzP p M`. -/
lemma hurwitzP_sq_mul_of_dvd (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (M : ℤ) (hM : 0 < M)
    (hpM : (p : ℤ) ∣ M) : hurwitzP p ((p : ℤ) ^ 2 * M) = hurwitzP p M := by
  rw [hurwitzP_sq_mul p hp.out (by omega) M hM]
  have hJ : jacobiSym (-M) p = 0 := by
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hp.out.ne_zero, fun h1 => ?_⟩
    have h2 : (p : ℤ) ∣ ((-M).gcd (p : ℤ) : ℤ) := Int.dvd_coe_gcd ((dvd_neg).2 hpM) dvd_rfl
    rw [h1] at h2
    have := Int.le_of_dvd (by norm_num) h2
    omega
  rw [hJ]; simp

/-- `p² ∤ c` for `0 < c < p²`. -/
lemma not_sq_dvd (p : ℕ) [_hp : Fact p.Prime] (_hp5 : 5 ≤ p) (c : ℤ) (hc : 0 < c)
    (hcp : c < (p : ℤ) ^ 2) :
    ¬ (p : ℤ) ^ 2 ∣ c := fun h => by
  have := Int.le_of_dvd hc h
  omega

/-- For a prime `p ≥ 5` and `m ≥ 1`, `hurwitzP p (4 p^(2m))` is `1` if `p ≡ 3 mod 4` and `0`
otherwise. -/
theorem hurwitzP_four_pow_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    hurwitzP p (4 * (p : ℤ) ^ (2 * m)) = if p % 4 = 3 then 1 else 0 := by
  have hp0 : (0 : ℤ) < p := by omega
  have hp25 : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith [show (5 : ℤ) ≤ p by exact_mod_cast hp5]
  induction m, hm using Nat.le_induction with
  | base =>
    have e : 4 * (p : ℤ) ^ (2 * 1) = (p : ℤ) ^ 2 * 4 := by ring
    rw [e, hurwitzP_sq_mul p (Fact.out) (by omega) 4 (by norm_num),
      hurwitzP_of_not_dvd p 4 (not_sq_dvd p hp5 4 (by norm_num) (by omega)),
      show (-(4 : ℤ)) = -4 by rfl]
    have h4 : hurwitz 4 = 1 / 2 := by unfold hurwitz; decide +kernel
    rw [jacobi_neg_four p hp5, h4]
    split_ifs <;> norm_num
  | succ m hm ih =>
    have e : 4 * (p : ℤ) ^ (2 * (m + 1)) = (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ (2 * m)) := by ring
    rw [e, hurwitzP_sq_mul_of_dvd p hp5 _ (by positivity)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _), ih]

/-- For a prime `p ≥ 5` and `m ≥ 1`, `hurwitzP p (3 p^(2m))` is `2/3` if `p ≡ 2 mod 3` and `0`
otherwise. -/
theorem hurwitzP_three_pow_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    hurwitzP p (3 * (p : ℤ) ^ (2 * m)) = if p % 3 = 2 then 2 / 3 else 0 := by
  have hp0 : (0 : ℤ) < p := by omega
  have hp25 : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith [show (5 : ℤ) ≤ p by exact_mod_cast hp5]
  induction m, hm using Nat.le_induction with
  | base =>
    have e : 3 * (p : ℤ) ^ (2 * 1) = (p : ℤ) ^ 2 * 3 := by ring
    rw [e, hurwitzP_sq_mul p (Fact.out) (by omega) 3 (by norm_num),
      hurwitzP_of_not_dvd p 3 (not_sq_dvd p hp5 3 (by norm_num) (by omega))]
    have h3 : hurwitz 3 = 1 / 3 := by unfold hurwitz; decide +kernel
    rw [jacobi_neg_three p hp5, h3]
    split_ifs <;> norm_num
  | succ m hm ih =>
    have e : 3 * (p : ℤ) ^ (2 * (m + 1)) = (p : ℤ) ^ 2 * (3 * (p : ℤ) ^ (2 * m)) := by ring
    rw [e, hurwitzP_sq_mul_of_dvd p hp5 _ (by positivity)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _), ih]

/-- No form `[a, b, c]` has `4ac - b² ≡ 1 mod 4`, so `H'(N) = 0` for `N ≡ 1 mod 4`. -/
lemma hurwitzPrim_eq_zero_of_mod_four (N : ℤ) (hN : N % 4 = 1) : hurwitzPrim N = 0 := by
  unfold hurwitzPrim
  refine Finset.sum_eq_zero fun x hx => ?_
  exfalso
  simp only [Finset.mem_filter] at hx
  obtain ⟨-, -, hd, -⟩ := hx
  rcases Int.even_or_odd x.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : N = 4 * (x.1 * x.2.2 - r * r) := by rw [← hd, hr]; ring
    omega
  · have : N = 4 * (x.1 * x.2.2 - r * r - r - 1) + 3 := by rw [← hd, hr]; ring
    omega

/-- `H(4p) = H'(4p) + H'(p)` for a prime `p ≥ 5`, where `H'` counts primitive forms. -/
lemma hurwitz_four_mul_prime (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    hurwitz (4 * p) = hurwitzPrim (4 * p) + hurwitzPrim p := by
  have hpos : (0 : ℤ) < 4 * p := by omega
  rw [hurwitz_eq_sum_prim _ hpos]
  have : (Finset.Icc (1 : ℤ) (4 * p)).filter (fun f => f ^ 2 ∣ 4 * (p : ℤ)) = {1, 2} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, -⟩, hd⟩
      have hpf : ¬ (p : ℤ) ∣ f := fun hpf => by
        have h := (pow_dvd_pow_of_dvd hpf 2).trans hd
        have : (p : ℤ) ^ 2 ∣ (p : ℤ) * 4 := by simpa [mul_comm] using h
        have h' : (p : ℤ) ∣ 4 := by
          have := (pow_two (p : ℤ)) ▸ this
          exact (mul_dvd_mul_iff_left (by positivity)).1 this
        have := Int.le_of_dvd (by norm_num) h'
        omega
      have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
      have hcop : IsCoprime (f ^ 2) (p : ℤ) :=
        ((hpi.irreducible.coprime_iff_not_dvd).2 hpf).symm.pow_left
      have h4 : f ^ 2 ∣ 4 := hcop.dvd_of_dvd_mul_right hd
      have := Int.le_of_dvd (by norm_num) h4
      have hf2 : f ≤ 2 := by nlinarith
      omega
    · rintro (rfl | rfl)
      · exact ⟨⟨le_refl _, by omega⟩, by simp⟩
      · exact ⟨⟨by norm_num, by omega⟩, ⟨p, by ring⟩⟩
  rw [this, Finset.sum_pair (by norm_num)]
  norm_num

/-- For a prime `p ≥ 5` and `k ≥ 0`, `hurwitzP p (4 p^(2k+1)) = h(-4p) + [p ≡ 3 mod 4] h(-p)`,
where `h(-N) = primFormCount N`. -/
theorem hurwitzP_four_pow_odd (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (k : ℕ) :
    hurwitzP p (4 * (p : ℤ) ^ (2 * k + 1)) =
      (primFormCount (4 * p) : ℚ) + if p % 4 = 3 then (primFormCount p : ℚ) else 0 := by
  have hp0 : (0 : ℤ) < p := by omega
  induction k with
  | zero =>
    have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    have e : 4 * (p : ℤ) ^ (2 * 0 + 1) = 4 * p := by simp
    rw [e, hurwitzP_of_not_dvd p _ (not_sq_dvd p hp5 _ (by omega) (by nlinarith)),
      hurwitz_four_mul_prime p hp5, hurwitzPrim_eq _ (by omega)]
    have u1 : unitCount (4 * (p : ℤ)) = 2 := by
      unfold unitCount; split_ifs with h h' <;> first | rfl | omega
    have u2 : unitCount (p : ℤ) = 2 := by
      unfold unitCount; split_ifs with h h' <;> first | rfl | omega
    have h2 := p_odd p hp5
    have hc : ((4 * p : ℕ) : ℤ) = 4 * (p : ℤ) := by push_cast; ring
    rw [u1]
    by_cases h4 : p % 4 = 3
    · rw [hurwitzPrim_eq _ (by omega), u2, ite_eq_left h4]
      push_cast; ring
    · rw [hurwitzPrim_eq_zero_of_mod_four _ (by omega), ite_eq_right h4]
      push_cast; ring
  | succ k ih =>
    have e : 4 * (p : ℤ) ^ (2 * (k + 1) + 1) = (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ (2 * k + 1)) := by ring
    rw [e, hurwitzP_sq_mul_of_dvd p hp5 _ (by positivity)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _), ih]

end RamanujanPetersson
