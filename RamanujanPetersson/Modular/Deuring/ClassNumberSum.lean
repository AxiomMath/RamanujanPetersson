module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz
public import RamanujanPetersson.Modular.HurwitzBasic

/-!
# `∑_t hurwitzP p (4q - t²) = 2q`

From the Kronecker–Hurwitz relation for `N = pⁿ` and `N = p^{n-2}`: `p² ∣ 4q - t²` iff `p ∣ t` (for
`n ≥ 2`; never for `n = 1`), `t = p s` reindexes the correction to `p ∑_s H(4q/p² - s²)`, and
`∑_{d ∣ pⁿ} max(d, pⁿ/d) - p ∑_{d ∣ p^{n-2}} max(d, p^{n-2}/d) = 2pⁿ`.

## Main results

* `maxDivSum_eq_sum_range`: `∑_{d ∣ pⁿ} max(d, pⁿ/d) = ∑_{j ≤ n} p^{max(j, n - j)}`.
* `maxDivSum_prime_pow`: `∑_{d ∣ pⁿ} max(d, pⁿ/d) - p ∑_{d ∣ p^{n-2}} max(d, p^{n-2}/d) = 2pⁿ`.
* `sum_hurwitzP_correction`: the correction terms of `hurwitzP`, reindexed by `t = ps`.
* `sum_hurwitzP`: `∑_{|t| ≤ 2q} hurwitzP p (4q - t²) = 2q` for `q = pⁿ`, `p ≥ 5`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- `∑_{d ∣ pⁿ} max(d, pⁿ/d) = ∑_{j=0}^{n} p^{max(j, n - j)}` for a prime `p`. -/
theorem maxDivSum_eq_sum_range (p : ℕ) (hp : p.Prime) (n : ℕ) :
    ∑ d ∈ (p ^ n).divisors, (max d (p ^ n / d) : ℚ) =
      ∑ j ∈ range (n + 1), (p : ℚ) ^ max j (n - j) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv : ((p : ℚ) ^ n / (p : ℚ) ^ j) = (p : ℚ) ^ (n - j) := by
    rw [eq_comm, eq_div_iff (pow_ne_zero _ hp0), ← pow_add]; congr 1; omega
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  rw [hdiv]
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
  rcases le_total j (n - j) with h | h
  · rw [max_eq_right (pow_le_pow_right₀ hp1 h), max_eq_right h]
  · rw [max_eq_left (pow_le_pow_right₀ hp1 h), max_eq_left h]

/-- For a prime `p` and `n ≥ 1`,
`∑_{d ∣ pⁿ} max(d, pⁿ/d) - p ∑_{d ∣ p^{n-2}} max(d, p^{n-2}/d) = 2pⁿ`, the second sum taken only
for `n ≥ 2`. -/
theorem maxDivSum_prime_pow (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ (p ^ n).divisors, (max d (p ^ n / d) : ℚ)) -
      (if 2 ≤ n then (p : ℚ) * ∑ d ∈ (p ^ (n - 2)).divisors, (max d (p ^ (n - 2) / d) : ℚ)
        else 0) = 2 * (p : ℚ) ^ n := by
  rw [maxDivSum_eq_sum_range p hp]
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2, maxDivSum_eq_sum_range p hp]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have : ∀ j ∈ range (m + 1), (p : ℚ) ^ max (j + 1) (m + 2 - (j + 1)) =
        (p : ℚ) * (p : ℚ) ^ max j (m - j) := by
      intro j hj
      have : j < m + 1 := Finset.mem_range.1 hj
      rw [← pow_succ']; congr 1; omega
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    simp
    ring
  · have : n = 1 := by omega
    subst this
    simp [Finset.sum_range_succ]
    ring

/-- The correction terms of `hurwitzP`, reindexed by `t = p s`: for a prime `p ≥ 5` and `q = pⁿ`,
the sum over `|t| ≤ 2q` with `p² ∣ 4q - t²` of `p H((4q - t²)/p²)` is
`p ∑_{|s| ≤ 2pⁿ⁻²} H(4pⁿ⁻² - s²)` if `n ≥ 2`, and `0` if `n = 1`. -/
theorem sum_hurwitzP_correction (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) =
      if 2 ≤ n then (p : ℚ) * ∑ s ∈ Icc (-(2 * p ^ (n - 2) : ℤ)) (2 * p ^ (n - 2)),
        hurwitz (4 * (p : ℤ) ^ (n - 2) - s ^ 2) else 0 := by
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
    set g : ℤ → ℚ := fun t => (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 then
          p * hurwitz ((4 * (p : ℤ) ^ (m + 2) - t ^ 2) / (p : ℤ) ^ 2) else 0) with hg
    set f : ℤ → ℚ := fun s => hurwitz (4 * Q - s ^ 2) with hf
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
    have key : ∀ s : ℤ, g (p * s) = (p : ℚ) * f s := by
      intro s
      have hd : 4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2 = (p : ℤ) ^ 2 * (4 * Q - s ^ 2) := by
        rw [hq]; ring
      have hdiv : (4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2) / (p : ℤ) ^ 2 = 4 * Q - s ^ 2 := by
        rw [hd]; exact Int.mul_ediv_cancel_left _ (by positivity)
      simp only [hg, hf]
      rw [ite_eq_left (by rw [hd]; exact dvd_mul_right _ _), hdiv]
    have hsub : (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s) ⊆
        Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)) := by
      intro t ht
      simp only [mem_image, mem_Icc] at ht ⊢
      obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := ht
      push_cast
      rw [hq]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le,
        mul_le_mul_of_nonneg_left h2 hp0.le]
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
    rw [ite_eq_right this]

/-- For a prime `p ≥ 5` and `q = pⁿ` with `n ≥ 1`, `∑_{|t| ≤ 2q} hurwitzP p (4q - t²) = 2q`. -/
theorem sum_hurwitzP (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) =
      2 * (p : ℚ) ^ n := by
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have KH1 := sum_hurwitz_eq (p ^ n) hpn
  have hC := sum_hurwitzP_correction p hp hp5 n hn
  have hS1 := maxDivSum_prime_pow p hp n hn
  push_cast at KH1
  have hsplit : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitz (4 * (p : ℤ) ^ n - t ^ 2) -
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) := by
    rw [← Finset.sum_sub_distrib]
    rfl
  rw [hsplit, hC, KH1]
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left h2] at hS1 ⊢
    have KH2 := sum_hurwitz_eq (p ^ (n - 2)) (Nat.one_le_pow _ _ hp.pos)
    push_cast at KH2
    rw [KH2]
    exact hS1
  · rw [ite_eq_right h2] at hS1 ⊢
    simpa using hS1

end RamanujanPetersson
