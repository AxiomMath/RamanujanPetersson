module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.HNsSum
public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.MatConj
public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.Tower
public import RamanujanPetersson.Modular.Deuring.ClassNumberSum

/-!
# Supersingular traces on the class-number side

For a prime `p ∤ N` and `q = pⁿ`, the traces `t` divisible by `p` contribute an amount bounded
independently of `n` to the class-number side. With `D = 4q - t²`,
`ellN N p n t = ∑_{m² ∣ D, p ∤ m} fixN N (ordMat t q m) towerP p (D/m²)`. These terms vanish unless
`t = 0` or `t² ∈ {q, 2q, 3q}` (and `HNs` vanishes when `D ≤ 0`); in the remaining cases
`D/m² = c pⁿ` with `1 ≤ c ≤ 4`, on which `towerP p` is bounded, and `fixN ≤ N²`. The same holds for
`hurwitzP`, with `hurwitzP p 0 = (p - 1)/12` for `t² = 4q`.

## Main results

* `exists_sum_abs_ellN_ss_le`: `∑_{|t| ≤ 2pⁿ, p ∣ t} |ellN N p n t|` is bounded independently of
  `n`.
* `exists_abs_sum_hurwitzP_ss_le`: `|∑_{|t| ≤ 2pⁿ, p ∣ t} hurwitzP p (4pⁿ - t²)|` is bounded
  independently of `n`.
* `sum_hurwitzP_all`: the Kronecker–Hurwitz relation with Ihara's correction,
  `∑_{|t| ≤ 2pⁿ} hurwitzP p (4pⁿ - t²) = 2pⁿ`, for every prime `p`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- `hurwitz N = 0` when `N ≡ 1` or `2 mod 4`. -/
theorem hurwitz_eq_zero_of_mod_ss (N : ℤ) (hN : N % 4 = 1 ∨ N % 4 = 2) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right (by omega)]
  refine Finset.sum_eq_zero fun x hx => ?_
  exfalso
  simp only [Finset.mem_filter] at hx
  obtain ⟨-, -, hd⟩ := hx
  rcases Int.even_or_odd x.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : N = 4 * (x.1 * x.2.2 - r * r) := by rw [← hd, hr]; ring
    omega
  · have : N = 4 * (x.1 * x.2.2 - r * r - r - 1) + 3 := by rw [← hd, hr]; ring
    omega

private theorem sum_hurwitzP_correction_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) =
      if 2 ≤ n then (p : ℚ) * ∑ s ∈ Icc (-(2 * p ^ (n - 2) : ℤ)) (2 * p ^ (n - 2)),
        hurwitz (4 * (p : ℤ) ^ (n - 2) - s ^ 2) else 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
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
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 hp0.le]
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
    show ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t = _
    rw [step1, Finset.sum_image (fun a _ b _ h => hinj h)]
    simp only [key]
    rw [← Finset.mul_sum, step2]
  · have h1 : n = 1 := by omega
    subst h1
    rw [ite_eq_right h2]
    apply Finset.sum_eq_zero
    intro t _
    by_cases hd : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 - t ^ 2
    · rw [ite_eq_left hd]
      have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) hd
      have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
      obtain ⟨s, rfl⟩ := hpZ.dvd_of_dvd_pow h3
      have h4 : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 := by
        have : (p : ℤ) ^ 2 ∣ ((p : ℤ) * s) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
        exact (dvd_sub_left this).1 hd
      have h5 : (p : ℤ) ∣ 4 := by
        have : (p : ℤ) * p ∣ p * 4 := by
          have : (p : ℤ) ^ 2 = p * p := sq _
          rw [← this]; simpa [mul_comm] using h4
        exact (mul_dvd_mul_iff_left hp0.ne').1 this
      have h6 : p ∣ 4 := by exact_mod_cast h5
      have h7 : p = 2 := by
        have : p ∣ 2 ^ 2 := by simpa using h6
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this)
      subst h7
      have e : (4 * ((2 : ℕ) : ℤ) ^ 1 - (((2 : ℕ) : ℤ) * s) ^ 2) / ((2 : ℕ) : ℤ) ^ 2 = 2 - s ^ 2 := by
        push_cast
        rw [show (8 - (2 * s) ^ 2 : ℤ) = 4 * (2 - s ^ 2) by ring]
        exact Int.mul_ediv_cancel_left _ (by norm_num)
      rw [e, hurwitz_eq_zero_of_mod_ss, mul_zero]
      rcases Int.emod_two_eq_zero_or_one s with h | h
      · have : s ^ 2 % 4 = 0 := by
          obtain ⟨r, rfl⟩ : 2 ∣ s := Int.dvd_of_emod_eq_zero h
          ring_nf; omega
        omega
      · have : s ^ 2 % 4 = 1 := by
          obtain ⟨r, rfl⟩ : ∃ r, s = 2 * r + 1 := ⟨s / 2, by omega⟩
          ring_nf; omega
        omega
    · rw [ite_eq_right hd]

private theorem sum_hurwitzP_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) =
      2 * (p : ℚ) ^ n := by
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have KH1 := sum_hurwitz_eq (p ^ n) hpn
  have hC := sum_hurwitzP_correction_ss p hp n hn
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

/-- For a prime `p ∤ N`, `n ≥ 2`, `p ∣ t` and `D = 4pⁿ - t² > 0`, `ellN N p n t` is the sum over
`1 ≤ m ≤ D` with `m² ∣ D` and `p ∤ m` of `fixN N (ordMat t (p ^ n) m) * towerP p (D / m²)`. -/
theorem ellN_eq_sum_ss (N : ℕ) [NeZero N] (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n)
    (t : ℤ) (hpt : (p : ℤ) ∣ t) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    ellN N p n t = ∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
        m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
      (fixN N (ordMat t (p ^ n) m) : ℚ) * towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpos' : 0 < 4 * ((p ^ n : ℕ) : ℤ) - t ^ 2 := by push_cast; exact hpos
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    (Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 (by exact_mod_cast hpN)
  unfold ellN
  rw [ite_eq_left ⟨hpt, hn⟩, HNs_one_eq_sum N t (p ^ n) hpos', HNs_p_eq_sum N p hp hpN n hn t hpt hpos]
  push_cast
  have := sum_sub_eq_sum_towerP p hp (4 * (p : ℤ) ^ n - t ^ 2) hpos
    (fun f => (fixN N (ordMat t (p ^ n) f) : ℚ)) (by
      intro f hf hdvd hmod
      have := fixN_ordMat_mul N t (p ^ n) f p hf hp0 hcop hpos' (by push_cast; exact hdvd)
        (by push_cast; exact hmod)
      exact_mod_cast this)
  rw [← this]

/-- If `t = 0` or `t² ∈ {pⁿ, 2pⁿ, 3pⁿ}`, then `4pⁿ - t² = c pⁿ` for some `1 ≤ c ≤ 4`. -/
theorem exc_arith_ss (p n : ℕ) (t : ℤ) (hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n) :
    ∃ c : ℤ, 1 ≤ c ∧ c ≤ 4 ∧ 4 * (p : ℤ) ^ n - t ^ 2 = c * (p : ℤ) ^ n := by
  rcases hE with h | h | h | h
  · exact ⟨4, by norm_num, by norm_num, by rw [h]; ring⟩
  · exact ⟨3, by norm_num, by norm_num, by rw [h]; ring⟩
  · exact ⟨2, by norm_num, by norm_num, by rw [h]; ring⟩
  · exact ⟨1, by norm_num, by norm_num, by rw [h]; ring⟩

/-- For `1 ≤ c ≤ 4` and `m > 0` prime to `p` with `m² ∣ c pⁿ`, `m ≤ 2` and `c pⁿ / m² = c' pⁿ` for
some `1 ≤ c' ≤ 4`. -/
theorem exc_member_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (c : ℤ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (m : ℤ)
    (hm : 0 < m) (hpm : ¬ (p : ℤ) ∣ m) (hmD : m ^ 2 ∣ c * (p : ℤ) ^ n) :
    m ≤ 2 ∧ ∃ c' : ℤ, 1 ≤ c' ∧ c' ≤ 4 ∧ c * (p : ℤ) ^ n / m ^ 2 = c' * (p : ℤ) ^ n := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (m ^ 2) ((p : ℤ) ^ n) :=
    (((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 hpm).symm).pow
  obtain ⟨c', hc'⟩ := hcop.dvd_of_dvd_mul_right hmD
  have hm2 : 0 < m ^ 2 := by positivity
  have hc'1 : 1 ≤ c' := by
    by_contra hc
    push Not at hc
    nlinarith
  have hc'4 : c' ≤ 4 := by nlinarith
  refine ⟨?_, c', hc'1, hc'4, ?_⟩
  · nlinarith
  · rw [hc', show m ^ 2 * c' * (p : ℤ) ^ n = m ^ 2 * (c' * (p : ℤ) ^ n) by ring]
    exact Int.mul_ediv_cancel_left _ hm2.ne'

/-- If `t = 0` or `t² ∈ {pⁿ, 2pⁿ, 3pⁿ}`, `0 ≤ φ ≤ B`, and `|towerP p (c pᵏ)| ≤ C₀` for all `k` and
`1 ≤ c ≤ 4`, then, with `D = 4pⁿ - t²`,
`|∑_{1 ≤ m ≤ D, m² ∣ D, p ∤ m} φ m * towerP p (D / m²)| ≤ 2 B C₀`. -/
theorem sum_exc_bound_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (t : ℤ)
    (hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n)
    (φ : ℤ → ℚ) (B C₀ : ℝ) (hφ : ∀ m, 0 ≤ (φ m : ℝ) ∧ (φ m : ℝ) ≤ B)
    (hC : ∀ k : ℕ, ∀ c : ℤ, 1 ≤ c → c ≤ 4 → |(towerP p (c * (p : ℤ) ^ k) : ℝ)| ≤ C₀) :
    |((∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
        m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
      φ m * towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) : ℚ) : ℝ)| ≤ 2 * B * C₀ := by
  obtain ⟨c, hc1, hc4, hcD⟩ := exc_arith_ss p n t hE
  have hB : 0 ≤ B := (hφ 1).1.trans (hφ 1).2
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  rw [hcD]
  rw [Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub : (Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m) ⊆
      ({1, 2} : Finset ℤ) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hm
    have := (exc_member_ss p hp n c hc1 hc4 m (by omega) h3 h2).1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc _ ≤ ∑ m ∈ (Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m), B * C₀ := by
        refine Finset.sum_le_sum fun m hm => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨h1, -⟩, h2, h3⟩ := hm
        obtain ⟨-, c', hc'1, hc'4, he⟩ := exc_member_ss p hp n c hc1 hc4 m (by omega) h3 h2
        rw [he, Rat.cast_mul, abs_mul]
        have h5 := hC n c' hc'1 hc'4
        have h6 : |(φ m : ℝ)| ≤ B := by rw [abs_of_nonneg (hφ m).1]; exact (hφ m).2
        exact mul_le_mul h6 h5 (abs_nonneg _) hB
    _ = (((Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m)).card : ℝ) * (B * C₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (B * C₀) := by
        have : (((Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m)).card : ℝ) ≤ 2 := by
          have h1 := Finset.card_le_card hsub
          have h2 : ({1, 2} : Finset ℤ).card ≤ 2 := Finset.card_le_two
          exact_mod_cast h1.trans h2
        exact mul_le_mul_of_nonneg_right this (mul_nonneg hB hC0)
    _ = 2 * B * C₀ := by ring

/-- If `p ∣ t`, `t ≠ 0`, `t² ∉ {pⁿ, 2pⁿ, 3pⁿ}` and `D = 4pⁿ - t² > 0`, then
`∑_{1 ≤ m ≤ D, m² ∣ D, p ∤ m} φ m * towerP p (D / m²) = 0`. -/
theorem sum_nonexc_zero_ss (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t)
    (ht0 : t ≠ 0) (h1 : t ^ 2 ≠ (p : ℤ) ^ n) (h2 : t ^ 2 ≠ 2 * (p : ℤ) ^ n)
    (h3 : t ^ 2 ≠ 3 * (p : ℤ) ^ n) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) (φ : ℤ → ℚ) :
    (∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
        m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
      φ m * towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2)) = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  obtain ⟨⟨hm1, -⟩, hm2, hm3⟩ := hm
  rw [towerP_eq_zero p hp n hn t hpt ht0 h1 h2 h3 hpos m (by omega) hm3 hm2, mul_zero]

/-- `HNs N s t n = 0` when `t² ≥ 4n`. -/
theorem HNs_eq_zero_ss (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) (h : 4 * (n : ℤ) - t ^ 2 ≤ 0) :
    HNs N s t n = 0 := by
  unfold HNs
  dsimp only
  rw [Finset.Icc_eq_empty (by omega)]
  simp

/-- For a prime `p`, `n ≥ 2` and `p ∣ t` with `t² ≥ 4pⁿ`, `ellN N p n t = 0`. -/
theorem ellN_eq_zero_ss (N : ℕ) [NeZero N] (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 2 ≤ n) (t : ℤ)
    (hpt : (p : ℤ) ∣ t) (h : 4 * (p : ℤ) ^ n - t ^ 2 ≤ 0) : ellN N p n t = 0 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  unfold ellN
  rw [ite_eq_left ⟨hpt, hn⟩, HNs_eq_zero_ss N 1 t (p ^ n) (by push_cast; exact h)]
  obtain ⟨s, rfl⟩ := hpt
  rw [Int.mul_ediv_cancel_left _ hp0.ne']
  rw [HNs_eq_zero_ss N p s (p ^ (n - 2))]
  · simp
  · push_cast
    have e : (p : ℤ) ^ n = (p : ℤ) ^ 2 * (p : ℤ) ^ (n - 2) := by rw [← pow_add]; congr 1; omega
    rw [e] at h
    have : (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ (n - 2) - s ^ 2) ≤ 0 := by nlinarith
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (pow_pos hp0 2) hc]

private theorem card_sq_ss (S : Finset ℤ) (c : ℤ) : (S.filter (fun t => t ^ 2 = c)).card ≤ 2 := by
  rcases (S.filter (fun t => t ^ 2 = c)).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · rw [h]; simp
  · have hs2 := (Finset.mem_filter.1 hs).2
    refine (Finset.card_le_card (t := {s, -s}) ?_).trans Finset.card_le_two
    intro t ht
    have := (Finset.mem_filter.1 ht).2
    have : t ^ 2 = s ^ 2 := by rw [this, hs2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · simp [h]
    · simp [h]

/-- At most nine elements `t` of a finite set of integers satisfy `t = 0` or
`t² ∈ {q, 2q, 3q, 4q}`. -/
theorem card_exc_ss (S : Finset ℤ) (q : ℤ) :
    (S.filter (fun t => t = 0 ∨ t ^ 2 = q ∨ t ^ 2 = 2 * q ∨ t ^ 2 = 3 * q ∨ t ^ 2 = 4 * q)).card ≤ 9 := by
  have hsub : S.filter (fun t => t = 0 ∨ t ^ 2 = q ∨ t ^ 2 = 2 * q ∨ t ^ 2 = 3 * q ∨ t ^ 2 = 4 * q) ⊆
      ({0} : Finset ℤ) ∪ (S.filter (fun t => t ^ 2 = q)) ∪ (S.filter (fun t => t ^ 2 = 2 * q)) ∪
        (S.filter (fun t => t ^ 2 = 3 * q)) ∪ (S.filter (fun t => t ^ 2 = 4 * q)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at ht ⊢
    tauto
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have h4 := card_sq_ss S (4 * q)
  have : (({0} : Finset ℤ) ∪ (S.filter (fun t => t ^ 2 = q)) ∪ (S.filter (fun t => t ^ 2 = 2 * q)) ∪
        (S.filter (fun t => t ^ 2 = 3 * q))).card ≤ 7 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h3 := card_sq_ss S (3 * q)
    have : (({0} : Finset ℤ) ∪ (S.filter (fun t => t ^ 2 = q)) ∪ (S.filter (fun t => t ^ 2 = 2 * q))).card ≤ 5 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h2 := card_sq_ss S (2 * q)
      have : (({0} : Finset ℤ) ∪ (S.filter (fun t => t ^ 2 = q))).card ≤ 3 := by
        refine (Finset.card_union_le _ _).trans ?_
        have h1 := card_sq_ss S q
        simp only [Finset.card_singleton]; omega
      omega
    omega
  omega

/-- For a prime `p ∤ N`, there is `C` with `∑_{|t| ≤ 2pⁿ, p ∣ t} |ellN N p n t| ≤ C` for every
`n ≥ 1`. -/
theorem exists_sum_abs_ellN_ss_le (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t, |(ellN N p n t : ℝ)| ≤ C := by
  have hp : p.Prime := Fact.out
  obtain ⟨C₀, hC⟩ := exists_abs_towerP_le p hp
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  have hB : 0 ≤ 2 * (N : ℝ) ^ 2 * C₀ := by positivity
  have key : ∀ n : ℕ, 2 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t, |(ellN N p n t : ℝ)| ≤
        9 * (2 * (N : ℝ) ^ 2 * C₀) := by
    intro n hn
    set T := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter (fun t => (p : ℤ) ∣ t) with hT
    have hpt : ∀ t ∈ T, |(ellN N p n t : ℝ)| ≤ if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) then 2 * (N : ℝ) ^ 2 * C₀ else 0 := by
      intro t ht
      have hpt : (p : ℤ) ∣ t := (Finset.mem_filter.1 ht).2
      by_cases hD : 4 * (p : ℤ) ^ n - t ^ 2 ≤ 0
      · rw [ellN_eq_zero_ss N p hp n hn t hpt hD]
        simp only [Rat.cast_zero, abs_zero]
        split_ifs <;> simp [hB]
      · push Not at hD
        by_cases hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n
        · rw [ite_eq_left (by tauto), ellN_eq_sum_ss N p hp hpN n hn t hpt hD]
          have := sum_exc_bound_ss p hp n t hE (fun m => (fixN N (ordMat t (p ^ n) m) : ℚ)) ((N : ℝ) ^ 2) C₀
            (fun m => ⟨by positivity, by exact_mod_cast fixN_le N _⟩) hC
          simpa [mul_assoc] using this
        · have hE' : ¬ (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n ∨
              t ^ 2 = 4 * (p : ℤ) ^ n) := by
            rintro (h | h | h | h | h)
            · exact hE (Or.inl h)
            · exact hE (Or.inr (Or.inl h))
            · exact hE (Or.inr (Or.inr (Or.inl h)))
            · exact hE (Or.inr (Or.inr (Or.inr h)))
            · omega
          rw [ite_eq_right hE', ellN_eq_sum_ss N p hp hpN n hn t hpt hD,
            sum_nonexc_zero_ss p hp n (by omega) t hpt (fun h => hE (Or.inl h))
              (fun h => hE (Or.inr (Or.inl h))) (fun h => hE (Or.inr (Or.inr (Or.inl h))))
              (fun h => hE (Or.inr (Or.inr (Or.inr h)))) hD]
          simp
    calc ∑ t ∈ T, |(ellN N p n t : ℝ)| ≤ ∑ t ∈ T, (if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) then 2 * (N : ℝ) ^ 2 * C₀ else 0) :=
          Finset.sum_le_sum hpt
      _ = ((T.filter (fun t => (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n))).card : ℝ) * (2 * (N : ℝ) ^ 2 * C₀) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (2 * (N : ℝ) ^ 2 * C₀) := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact_mod_cast card_exc_ss T ((p : ℤ) ^ n)
  refine ⟨(∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t, |(ellN N p 1 t : ℝ)|) +
    9 * (2 * (N : ℝ) ^ 2 * C₀), fun n hn => ?_⟩
  have h0 : 0 ≤ ∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t, |(ellN N p 1 t : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases h1 : n = 1
  · subst h1
    linarith [show (0 : ℝ) ≤ 9 * (2 * (N : ℝ) ^ 2 * C₀) by positivity]
  · linarith [key n (by omega)]

/-- For `D > 0`, `hurwitzP p D = ∑_{1 ≤ m ≤ D, m² ∣ D, p ∤ m} towerP p (D / m²)`. -/
theorem hurwitzP_eq_sum_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : 0 < D) :
    hurwitzP p D = ∑ m ∈ Icc (1 : ℤ) D with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m,
      (fun _ : ℤ => (1 : ℚ)) m * towerP p (D / m ^ 2) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rw [← sum_sub_eq_sum_towerP p hp D hD (fun _ => 1) (fun _ _ _ _ => rfl)]
  unfold hurwitzP
  rw [hurwitz_eq_sum_prim D hD]
  simp only [mul_one]
  by_cases hd : (p : ℤ) ^ 2 ∣ D
  · rw [ite_eq_left hd]
    obtain ⟨E, hE⟩ := hd
    have hEpos : 0 < E := by
      by_contra hc; push Not at hc; nlinarith [pow_pos hp0 2]
    have hDE : D / (p : ℤ) ^ 2 = E := by rw [hE]; exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [hDE, hurwitz_eq_sum_prim E hEpos]
    congr 2
    apply Finset.sum_bij (fun f _ => f)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hf
      have hp2 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := one_le_pow₀ (by omega)
      refine ⟨⟨h1, by nlinarith [mul_le_mul_of_nonneg_right hp2 hEpos.le]⟩, ?_⟩
      rw [mul_pow, hE]; exact mul_dvd_mul_left _ h3
    · intro a _ b _ h; exact h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨h1, h2⟩, h3⟩ := hf
      refine ⟨f, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rw [mul_pow, hE] at h3
      have h4 := (mul_dvd_mul_iff_left (by positivity : (p : ℤ) ^ 2 ≠ 0)).1 h3
      refine ⟨⟨h1, ?_⟩, h4⟩
      have := Int.le_of_dvd hEpos h4
      nlinarith
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨h1, h2⟩, h3⟩ := hf
      obtain ⟨Z, hZ⟩ := h3
      have e1 : E / f ^ 2 = Z := by rw [hZ]; exact Int.mul_ediv_cancel_left _ (by positivity)
      have e2 : D / ((p : ℤ) * f) ^ 2 = Z := by
        rw [hE, hZ, show (p : ℤ) ^ 2 * (f ^ 2 * Z) = ((p : ℤ) * f) ^ 2 * Z by ring]
        exact Int.mul_ediv_cancel_left _ (by positivity)
      rw [e1, e2]
  · rw [ite_eq_right hd]
    have : (Icc (1 : ℤ) D).filter (fun f => ((p : ℤ) * f) ^ 2 ∣ D) = ∅ := by
      ext f
      simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, not_and]
      intro _ h
      exact hd (dvd_trans ⟨f ^ 2, by ring⟩ h)
    rw [this]; simp

/-- `hurwitzP p D = 0` for `D < 0`. -/
theorem hurwitzP_neg_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : D < 0) : hurwitzP p D = 0 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  unfold hurwitzP
  rw [hurwitz_of_neg hD]
  split_ifs with h
  · obtain ⟨E, hE⟩ := h
    have hEneg : E < 0 := by
      by_contra hc; push Not at hc; nlinarith [pow_pos hp0 2]
    rw [hE, Int.mul_ediv_cancel_left _ (by positivity), hurwitz_of_neg hEneg]; simp
  · simp

/-- `hurwitzP p 0 = (p - 1) / 12`. -/
theorem hurwitzP_zero_ss (p : ℕ) : hurwitzP p 0 = ((p : ℚ) - 1) / 12 := by
  unfold hurwitzP
  simp [hurwitz]
  ring

/-- For a prime `p`, there is `C` with `|∑_{|t| ≤ 2pⁿ, p ∣ t} hurwitzP p (4pⁿ - t²)| ≤ C` for every
`n ≥ 1`. -/
theorem exists_abs_sum_hurwitzP_ss_le (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)| ≤ C := by
  have hp : p.Prime := Fact.out
  obtain ⟨C₀, hC⟩ := exists_abs_towerP_le p hp
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  have hB : 0 ≤ 2 * C₀ + (p : ℝ) := by positivity
  have key : ∀ n : ℕ, 2 ≤ n →
      |∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)| ≤ 9 * (2 * C₀ + (p : ℝ)) := by
    intro n hn
    set T := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter (fun t => (p : ℤ) ∣ t) with hT
    have hpt : ∀ t ∈ T, |(hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)| ≤
        if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) then 2 * C₀ + (p : ℝ) else 0 := by
      intro t ht
      have hpt : (p : ℤ) ∣ t := (Finset.mem_filter.1 ht).2
      rcases lt_trichotomy (4 * (p : ℤ) ^ n - t ^ 2) 0 with hD | hD | hD
      · rw [hurwitzP_neg_ss p hp _ hD]
        simp only [Rat.cast_zero, abs_zero]
        split_ifs <;> simp [hB]
      · have h4 : t ^ 2 = 4 * (p : ℤ) ^ n := by omega
        rw [hD, hurwitzP_zero_ss, ite_eq_left (by tauto)]
        have : |(((p : ℚ) - 1) / 12 : ℚ)| ≤ (p : ℚ) := by
          have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
          rw [abs_of_nonneg (by linarith)]
          linarith
        have h' : |((((p : ℚ) - 1) / 12 : ℚ) : ℝ)| ≤ (p : ℝ) := by
          rw [← Rat.cast_abs]; exact_mod_cast this
        linarith
      · by_cases hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n
        · rw [ite_eq_left (by tauto), hurwitzP_eq_sum_ss p hp _ hD]
          have := sum_exc_bound_ss p hp n t hE (fun _ => (1 : ℚ)) 1 C₀
            (fun m => ⟨by simp, by simp⟩) hC
          have h2 : (0 : ℝ) ≤ p := by positivity
          linarith
        · have hE' : ¬ (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n ∨
              t ^ 2 = 4 * (p : ℤ) ^ n) := by
            rintro (h | h | h | h | h)
            · exact hE (Or.inl h)
            · exact hE (Or.inr (Or.inl h))
            · exact hE (Or.inr (Or.inr (Or.inl h)))
            · exact hE (Or.inr (Or.inr (Or.inr h)))
            · omega
          rw [ite_eq_right hE', hurwitzP_eq_sum_ss p hp _ hD,
            sum_nonexc_zero_ss p hp n (by omega) t hpt (fun h => hE (Or.inl h))
              (fun h => hE (Or.inr (Or.inl h))) (fun h => hE (Or.inr (Or.inr (Or.inl h))))
              (fun h => hE (Or.inr (Or.inr (Or.inr h)))) hD]
          simp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ T, |(hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)| ≤ ∑ t ∈ T, (if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n) then 2 * C₀ + (p : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = ((T.filter (fun t => (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n))).card : ℝ) * (2 * C₀ + (p : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (2 * C₀ + (p : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact_mod_cast card_exc_ss T ((p : ℤ) ^ n)
  refine ⟨|∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ 1 - t ^ 2) : ℝ)| + 9 * (2 * C₀ + (p : ℝ)), fun n hn => ?_⟩
  by_cases h1 : n = 1
  · subst h1
    linarith [abs_nonneg (∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ 1 - t ^ 2) : ℝ)), show (0 : ℝ) ≤ 9 * (2 * C₀ + (p : ℝ)) by positivity]
  · linarith [key n (by omega), abs_nonneg (∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with (p : ℤ) ∣ t,
        (hurwitzP p (4 * (p : ℤ) ^ 1 - t ^ 2) : ℝ))]

/-- The Kronecker–Hurwitz class number relation with Ihara's correction, for every prime `p` and
`n ≥ 1`: `∑_{|t| ≤ 2pⁿ} hurwitzP p (4pⁿ - t²) = 2pⁿ`. -/
theorem sum_hurwitzP_all (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) =
      2 * (p : ℚ) ^ n := by
  exact sum_hurwitzP_ss p hp n hn

end RamanujanPeterssonGeneral
