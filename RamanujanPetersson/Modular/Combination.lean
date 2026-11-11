module

public import RamanujanPetersson.Modular.EichlerSelberg
public import RamanujanPetersson.Modular.Hecke.Tau
public import RamanujanPetersson.Modular.SymTraceHomog
public import RamanujanPetersson.Modular.HurwitzBasic

/-!
# The Ihara combination

Eichler–Selberg for `m = q = pⁿ` minus `p¹¹ ×` Eichler–Selberg for `m = q/p²` (`n ≥ 2`): with
`h₁₀(p s, q) = p¹⁰ h₁₀(s, q/p²)` the class-number terms combine to `hurwitzP p (4q - t²)`, the
divisor terms to `2`, and the left side is `τ(q) - p¹¹ τ(q/p²) = αⁿ + βⁿ` (Kaplan–Petrow,
arXiv:1510.03980, §2). Here `h₁₀(t, q) = symTrace 10 t q`.

## Main results

* `minDivSum_prime_pow`: the divisor terms combine to `2`.
* `sum_symTrace_hurwitz_div`: the `p H(N/p²)` part of the `hurwitzP` sum.
* `sum_symTrace_hurwitzP`: `∑_{|t| ≤ 2q} h₁₀(t, q) hurwitzP p (4q - t²) = -2 (αⁿ + βⁿ + 1)`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- For `p` prime, `minDivSum 11 (pⁿ) = ∑_{j ≤ n} p^(11 min(j, n - j))`. -/
theorem minDivSum_eq_sum_range (p : ℕ) (hp : p.Prime) (n : ℕ) :
    minDivSum 11 (p ^ n) = ∑ j ∈ range (n + 1), p ^ (11 * min j (n - j)) := by
  unfold minDivSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hj' hp.pos]
  rcases le_total j (n - j) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right hp.pos h), ← pow_mul, mul_comm]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right hp.pos h), ← pow_mul, mul_comm]

/-- For `p` prime and `n ≥ 1`:
`∑_{d ∣ pⁿ} min(d, pⁿ/d)¹¹ - p¹¹ ∑_{d ∣ p^{n-2}} min(d, p^{n-2}/d)¹¹ = 2`, the second sum only for
`n ≥ 2`. -/
theorem minDivSum_prime_pow (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (minDivSum 11 (p ^ n) : ℤ) -
      (if 2 ≤ n then (p : ℤ) ^ 11 * minDivSum 11 (p ^ (n - 2)) else 0) = 2 := by
  rw [minDivSum_eq_sum_range p hp]
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2, minDivSum_eq_sum_range p hp]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have : ∀ j ∈ range (m + 1), p ^ (11 * min (j + 1) (m + 2 - (j + 1))) =
        p ^ 11 * p ^ (11 * min j (m - j)) := by
      intro j hj
      have : j < m + 1 := Finset.mem_range.1 hj
      rw [← pow_add]; congr 1; omega
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    simp
    ring
  · have : n = 1 := by omega
    subst this
    simp [Finset.sum_range_succ]

/-- For a prime `p ≥ 5`, `n ≥ 1` and `q = pⁿ`, the `p H(N/p²)` part of the `hurwitzP` sum,
`∑_{|t| ≤ 2q, p² ∣ 4q - t²} symTrace 10 t q · p H((4q - t²)/p²)`, is
`p¹¹ ∑_{|s| ≤ 2q/p²} symTrace 10 s (q/p²) · H(4q/p² - s²)` for `n ≥ 2`, and `0` for `n = 1`. -/
theorem sum_symTrace_hurwitz_div (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), (symTrace 10 t (p ^ n) : ℚ) *
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          p * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) =
      if 2 ≤ n then (p : ℚ) ^ 11 * ∑ s ∈ Icc (-(2 * p ^ (n - 2) : ℤ)) (2 * p ^ (n - 2)),
        (symTrace 10 s (p ^ (n - 2)) : ℚ) * hurwitz (4 * (p : ℤ) ^ (n - 2) - s ^ 2) else 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) < p := by omega
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2]
    simp only [Nat.add_sub_cancel]
    set Q : ℤ := (p : ℤ) ^ m with hQ
    have hQpos : 0 < Q := by positivity
    have hq : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ 2 * Q := by rw [hQ]; ring
    set g : ℤ → ℚ := fun t => (symTrace 10 t (p ^ (m + 2)) : ℚ) *
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 then
          p * hurwitz ((4 * (p : ℤ) ^ (m + 2) - t ^ 2) / (p : ℤ) ^ 2) else 0) with hg
    set f : ℤ → ℚ := fun s => (symTrace 10 s Q : ℚ) * hurwitz (4 * Q - s ^ 2) with hf
    have vanish : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → g t = 0 := by
      intro t ht
      have : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 := by
        intro h
        apply ht
        have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 :=
          dvd_trans (dvd_pow_self _ two_ne_zero) h
        have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) :=
          Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
        have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
        exact hpZ.dvd_of_dvd_pow h3
      simp [hg, this]
    have key : ∀ s : ℤ, g (p * s) = (p : ℚ) ^ 11 * f s := by
      intro s
      have hd : 4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2 = (p : ℤ) ^ 2 * (4 * Q - s ^ 2) := by
        rw [hq]; ring
      have hdiv : (4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2) / (p : ℤ) ^ 2 = 4 * Q - s ^ 2 := by
        rw [hd]; exact Int.mul_ediv_cancel_left _ (by positivity)
      have hsym : (symTrace 10 ((p : ℤ) * s) (p ^ (m + 2)) : ℚ) =
          (p : ℚ) ^ 10 * symTrace 10 s Q := by
        have := symTrace_mul_sq 10 (p : ℤ) s Q
        rw [← hq] at this
        have h' : ((p : ℤ) ^ (m + 2)) = ((p ^ (m + 2) : ℕ) : ℤ) := by push_cast; rfl
        rw [this]; push_cast; ring
      simp only [hg, hf]
      rw [ite_eq_left (by rw [hd]; exact dvd_mul_right _ _), hdiv, hsym]
      ring
    have hsub : (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s) ⊆
        Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)) := by
      intro t ht
      simp only [mem_image, mem_Icc] at ht ⊢
      obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := ht
      push_cast
      rw [hq]
      constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 hp0.le]
    have step1 : ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t =
        ∑ t ∈ (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s), g t := by
      symm
      apply Finset.sum_subset hsub
      intro t ht hnot
      apply vanish
      intro hdvd
      obtain ⟨s, rfl⟩ := hdvd
      apply hnot
      simp only [mem_image, mem_Icc] at ht ⊢
      refine ⟨s, ?_, rfl⟩
      push_cast at ht
      rw [hq] at ht
      have h3 : (p : ℤ) ^ 2 * Q = (p : ℤ) * ((p : ℤ) * Q) := by ring
      rw [h3] at ht
      have h4 := ht.1
      have h5 := ht.2
      constructor
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
    have hinj : Function.Injective (fun s : ℤ => (p : ℤ) * s) := fun a b h =>
      mul_left_cancel₀ hp0.ne' h
    have step2 : ∑ s ∈ Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q), f s =
        ∑ s ∈ Icc (-(2 * Q)) (2 * Q), f s := by
      symm
      apply Finset.sum_subset
      · intro s hs
        simp only [mem_Icc] at hs ⊢
        have h1 : (1 : ℤ) ≤ p := by omega
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 hQpos.le]
      · intro s hs hnot
        simp only [mem_Icc, not_and_or, not_le] at hnot
        have : 4 * Q - s ^ 2 < 0 := by
          have habs : 2 * Q < |s| := by
            rcases hnot with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact h
          have hsq : (2 * Q) ^ 2 < s ^ 2 :=
            sq_lt_sq.2 (by rwa [abs_of_pos (by positivity)])
          nlinarith
        simp [hf, hurwitz_of_neg this]
    change ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t = _
    rw [step1, Finset.sum_image (fun a _ b _ h => hinj h)]
    simp only [key]
    rw [← Finset.mul_sum, step2]
  · have h1 : n = 1 := by omega
    subst h1
    rw [ite_eq_right h2]
    apply Finset.sum_eq_zero
    intro t _
    have : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := by
      intro h
      have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) h
      have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
      obtain ⟨s, rfl⟩ := hpZ.dvd_of_dvd_pow h3
      have h4 : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 := by
        have : (p : ℤ) ^ 2 ∣ ((p : ℤ) * s) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
        exact (dvd_sub_left this).1 h
      have h5 : (p : ℤ) ∣ 4 := by
        have : (p : ℤ) * p ∣ p * 4 := by
          have : (p : ℤ) ^ 2 = p * p := sq _
          rw [← this]; simpa [mul_comm] using h4
        exact (mul_dvd_mul_iff_left hp0.ne').1 this
      have := Int.le_of_dvd (by norm_num) h5
      omega
    rw [ite_eq_right this, mul_zero]

/-- For a prime `p ≥ 5`, `n ≥ 1`, `q = pⁿ`, and `α + β = τ(p)`, `αβ = p¹¹`:
`∑_{|t| ≤ 2q} symTrace 10 t q · hurwitzP p (4q - t²) = -2 (αⁿ + βⁿ + 1)`. -/
theorem sum_symTrace_hurwitzP (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (α β : ℂ) (hs : α + β = tau p) (hprod : α * β = (p : ℂ) ^ 11) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTrace 10 t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) =
      -2 * (α ^ n + β ^ n + 1) := by
  have hES := tau_eq_eichlerSelberg (p ^ n) (Nat.one_le_pow _ _ hp.pos)
  have hA4 := pow_add_pow_eq_tau p hp α β hs hprod n hn
  have hD3a := minDivSum_prime_pow p hp n hn
  have hD3b := congrArg (fun x : ℚ => (x : ℂ)) (sum_symTrace_hurwitz_div p hp hp5 n hn)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hD3b
  have hsplit : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTrace 10 t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTrace 10 t (p ^ n) : ℂ) * (hurwitz (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) -
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), (symTrace 10 t (p ^ n) : ℂ) *
        ((if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0 : ℚ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    unfold hurwitzP
    push_cast
    rw [← mul_sub]
  rw [hsplit, hD3b]
  push_cast at hES
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left h2]
    push_cast
    have hES' := tau_eq_eichlerSelberg (p ^ (n - 2)) (Nat.one_le_pow _ _ hp.pos)
    push_cast at hES'
    rw [ite_eq_left h2] at hA4
    rw [ite_eq_left h2] at hD3a
    have hD3a' : (minDivSum 11 (p ^ n) : ℂ) - (p : ℂ) ^ 11 * minDivSum 11 (p ^ (n - 2)) = 2 := by
      exact_mod_cast hD3a
    rw [hA4, hES, hES']
    linear_combination (-1) * hD3a'
  · rw [ite_eq_right h2] at hA4 ⊢
    rw [Rat.cast_zero]
    rw [ite_eq_right h2] at hD3a
    have hD3a' : (minDivSum 11 (p ^ n) : ℂ) = 2 := by
      have : (minDivSum 11 (p ^ n) : ℤ) = 2 := by simpa using hD3a
      exact_mod_cast this
    rw [sub_zero] at hA4
    rw [hA4, hES]
    linear_combination (-1) * hD3a'

end RamanujanPetersson
