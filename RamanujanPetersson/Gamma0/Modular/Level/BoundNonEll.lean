module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundMu
public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTr
public import RamanujanPetersson.Gamma0.Modular.Level.BoundEps

/-!
# An exact formula and a bound for `nonEll`

Let `N ≥ 5`, `w` even, `m ≥ 1`, and `s m` a unit mod `N`. Then `nonEll N w s m` equals
`s^w scalN N w s m - 2 s^w ∑_{d ∣ m, d² < m} d^(w+1) muN N (s (m/d)) (s d)`, minus
`s^w e^(w+1) muN N (s e) (s e)` if `m = e²`, plus `2 σ₁(m)` if `w = 0`.

Moreover `‖nonEll N w s m - c‖ ≤ s^w N² (2 σ₀(m) + w + 2) √m^(w+1)`, where `c = 2 σ₁(m)` if `w = 0`
and `c = 0` otherwise, and `σ₀(m)` is the number of divisors of `m`.

## Main results

* `nonEll_formula`: the formula for `nonEll N w s m` above.
* `nonEll_sub_le`: the bound on `‖nonEll N w s m - c‖` above.
* `symTrace_mul_sub_bdry`: `symTrace k (a + d) (a d) · (a - d) = a^(k+1) - d^(k+1)`.
* `symTrace_diag_bdry`: `symTrace w (2 e) (e²) = (w + 1) e^w`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- `symTrace k (a + d) (a d) · (a - d) = a^(k+1) - d^(k+1)`. -/
theorem symTrace_mul_sub_bdry (k : ℕ) (a d : ℤ) :
    symTrace k (a + d) (a * d) * (a - d) = a ^ (k + 1) - d ^ (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]; ring
  | more n ih1 ih2 =>
    simp only [symTrace]
    have : (( a + d) * symTrace (n + 1) (a + d) (a * d) - a * d * symTrace n (a + d) (a * d)) * (a - d)
      = (a + d) * (symTrace (n + 1) (a + d) (a * d) * (a - d)) - a * d * (symTrace n (a + d) (a * d) * (a - d)) := by ring
    rw [this, ih1, ih2]; ring

/-- `symTrace w (2 e) (e²) = (w + 1) e^w`. -/
theorem symTrace_diag_bdry (w : ℕ) (e : ℤ) : symTrace w (2 * e) (e * e) = (w + 1) * e ^ w := by
  induction w using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more n ih1 ih2 =>
    simp only [symTrace, ih1, ih2]; push_cast; ring

private theorem hyp_term_bdry (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w s m d : ℕ)
    (hs : IsUnit ((s : ℕ) : ZMod N)) (hd : d ∈ m.divisors.filter (fun d => d * d < m)) :
    (symTrace w ((m / d + d : ℕ) : ℤ) (m : ℤ) : ℂ) *
        ∑ b ∈ Finset.range (m / d - d),
          (fixN N ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
        (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) := by
  obtain ⟨hdm, hlt⟩ := Finset.mem_filter.1 hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdm) (Nat.pos_of_ne_zero (Nat.mem_divisors.1 hdm).2)
  have hmul : (m / d) * d = m := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdm)
  have hda : d ≤ m / d := by nlinarith
  have h1 := sum_fixN_range N (by omega) s (m / d) d hs hda
  have h1' : ∑ b ∈ Finset.range (m / d - d),
      (fixN N ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      (((m / d : ℕ) : ℂ) - d) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) := by
    have := congrArg (fun x : ℚ => (x : ℂ)) h1
    simpa using this
  rw [h1', ← mul_assoc]
  congr 1
  clear h1 h1'
  generalize hA : m / d = A at *
  have h2 := symTrace_mul_sub_bdry w (A : ℤ) (d : ℤ)
  have hm' : (m : ℤ) = (A : ℤ) * d := by exact_mod_cast hmul.symm
  have := congrArg (fun x : ℤ => (x : ℂ)) h2
  rw [hm']
  push_cast at this ⊢
  exact this

private theorem sum_gt_bdry (m : ℕ) (hm : 1 ≤ m) {α : Type*} [AddCommMonoid α] (G : ℕ → α) :
    ∑ a ∈ m.divisors.filter (fun a => m < a * a), G a =
      ∑ d ∈ m.divisors.filter (fun d => d * d < m), G (m / d) := by
  refine Finset.sum_nbij' (fun a => m / a) (fun d => m / d) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := ha
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (m / a) * a = m := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (m / d) * d = m := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    by_contra hc
    push Not at hc
    nlinarith
  · intro a ha
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha
    exact Nat.div_div_self ha.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro a ha
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha
    rw [Nat.div_div_self ha.1.1 (by omega)]

private theorem sum_eq_bdry (m : ℕ) (hm : 1 ≤ m) {α : Type*} [AddCommMonoid α] (G : ℕ → α) :
    ∑ a ∈ m.divisors.filter (fun a => a * a = m), G a =
      if IsSquare m then G (Nat.sqrt m) else 0 := by
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := hsq
    have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
    have : m.divisors.filter (fun a => a * a = m) = {r} := by
      ext a
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        have : a * a = r * r := by omega
        exact Nat.mul_self_inj.1 this
      · rintro rfl
        exact ⟨⟨⟨a, hr⟩, by omega⟩, hr.symm⟩
    rw [this, Finset.sum_singleton, hrr]
  · apply Finset.sum_eq_zero
    intro a ha
    exact absurd ⟨a, (Finset.mem_filter.1 ha).2.symm⟩ hsq

/-- For `N ≥ 5`, `w` even, `m ≥ 1` and `s m` a unit mod `N`, `nonEll N w s m` equals
`s^w scalN N w s m - 2 s^w ∑_{d ∣ m, d² < m} d^(w+1) muN N (s (m/d)) (s d)`, minus
`s^w e^(w+1) muN N (s e) (s e)` if `m = e²`, plus `2 σ₁(m)` if `w = 0`. -/
theorem nonEll_formula (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w) (s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    nonEll N w s m =
      (s : ℂ) ^ w * scalN N w s m
        - 2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
            (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)
        - (if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muN N ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0)
        + (if w = 0 then 2 * (ArithmeticFunction.sigma 1 m : ℂ) else 0) := by
  have hsu : IsUnit ((s : ℕ) : ZMod N) := by
    have : IsUnit ((s : ZMod N) * (m : ZMod N)) := by simpa using hs
    exact isUnit_of_mul_isUnit_left this
  have hN3 : 3 ≤ N := by omega
  have hm0 : m ≠ 0 := by omega
  unfold nonEll
  rw [bdryTr_eq N hN3 w hw s m hm hs, epsN_eq m hm]
  unfold hypN
  set G : ℕ → ℂ := fun a => ((m / a : ℕ) : ℂ) * (((s * (m / a) : ℕ) : ℂ)) ^ w *
    (muN N ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) with hG
  have hsplit : ∑ a ∈ m.divisors, G a =
      ∑ a ∈ m.divisors.filter (fun a => a * a < m), G a +
      ∑ a ∈ m.divisors.filter (fun a => a * a = m), G a +
      ∑ a ∈ m.divisors.filter (fun a => m < a * a), G a := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy (a * a) m with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [hsplit, sum_gt_bdry m hm, sum_eq_bdry m hm]
  have hhyp : ∑ d ∈ m.divisors.filter (fun d => d * d < m),
      (symTrace w ((m / d + d : ℕ) : ℤ) (m : ℤ) : ℂ) *
        ∑ b ∈ Finset.range (m / d - d),
          (fixN N ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
          (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) :=
    Finset.sum_congr rfl fun d hd => hyp_term_bdry N hN w s m d hsu hd
  have key : (s : ℂ) ^ w * ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
          (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)
      - ∑ d ∈ m.divisors.filter (fun d => d * d < m), G d
      - ∑ d ∈ m.divisors.filter (fun d => d * d < m), G (m / d) =
      -(2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
            (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdd := (Finset.mem_filter.1 hd).1
    have hdiv : m / (m / d) = d := Nat.div_div_self (Nat.dvd_of_mem_divisors hdd) hm0
    have hsy := muN_symm N hN3 ((s * d : ℕ) : ℤ) ((s * (m / d) : ℕ) : ℤ)
    simp only [hG, hdiv]
    rw [hsy]
    push_cast
    ring
  rw [hhyp]
  have hc : ((-(ArithmeticFunction.sigma 1 m : ℚ) : ℚ) : ℂ) = -(ArithmeticFunction.sigma 1 m : ℂ) := by
    push_cast; rfl
  rw [hc]
  have hmid : (if IsSquare m then G (Nat.sqrt m) else 0) = (if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muN N ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0) := by
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have hr0 : 0 < r := by
        rcases r.eq_zero_or_pos with h | h
        · subst h; simp at hr; omega
        · exact h
      have hdiv : m / r = r := by rw [hr]; exact Nat.mul_div_cancel _ hr0
      simp only [hG, hrr, hdiv]; push_cast; ring
    · rfl
  rw [hmid]
  by_cases h0 : w = 0
  · simp only [ite_eq_left h0]; linear_combination key
  · simp only [ite_eq_right h0]; linear_combination key

private theorem fixN_le_bdry (N : ℕ) [NeZero N] (M : Mat2) : fixN N M ≤ N ^ 2 := by
  unfold fixN
  calc _ ≤ _ := Nat.div_le_self _ _
    _ ≤ Fintype.card (PVec N) := Finset.card_le_univ _
    _ = N ^ 2 := by simp [PVec, ZMod.card]

private theorem norm_muN_le (N : ℕ) [NeZero N] (A D : ℤ) : ‖(muN N A D : ℂ)‖ ≤ (N : ℝ) ^ 2 := by
  obtain ⟨h0, h1⟩ := muN_nonneg_le N A D
  rw [Complex.norm_ratCast, abs_of_nonneg (by exact_mod_cast h0)]
  exact_mod_cast h1

/-- For `N ≥ 5`, `w` even, `m ≥ 1` and `s m` a unit mod `N`,
`‖nonEll N w s m - c‖ ≤ s^w N² (2 σ₀(m) + w + 2) √m^(w+1)`, where `c = 2 σ₁(m)` if `w = 0` and
`c = 0` otherwise, and `σ₀(m)` is the number of divisors of `m`. -/
theorem nonEll_sub_le (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w) (s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    ‖nonEll N w s m - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 m : ℂ) else 0)‖ ≤
      (s : ℝ) ^ w * (N : ℝ) ^ 2 * (2 * m.divisors.card + w + 2) * Real.sqrt m ^ (w + 1) := by
  rw [nonEll_formula N hN w hw s m hm hs]
  set e : ℝ := Real.sqrt m with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he1 : 1 ≤ e := by rw [he]; exact Real.one_le_sqrt.2 (by exact_mod_cast hm)
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hs0 : (0 : ℝ) ≤ (s : ℝ) ^ w := by positivity
  set X : ℝ := (s : ℝ) ^ w * (N : ℝ) ^ 2 * e ^ (w + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : ‖(s : ℂ) ^ w * scalN N w s m‖ ≤ (w + 1) * X := by
    unfold scalN
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have her : e = r := by
        rw [he, hr]; push_cast; exact Real.sqrt_mul_self (by positivity)
      rw [hrr, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      have hsym : symTrace w ((2 * r : ℕ) : ℤ) (m : ℤ) = ((w : ℤ) + 1) * (r : ℤ) ^ w := by
        rw [hr]; push_cast; exact symTrace_diag_bdry w r
      have hsy : ‖((symTrace w ((2 * r : ℕ) : ℤ) (m : ℤ) : ℤ) : ℂ)‖ = ((w : ℝ) + 1) * (r : ℝ) ^ w := by
        rw [hsym]; push_cast
        rw [norm_mul, norm_pow, Complex.norm_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
          ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hfx : (fixN N (((s * r : ℕ) : ℤ) • (1 : Mat2)) : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast fixN_le_bdry N _
      have hr1 : (r : ℝ) ^ w ≤ e ^ (w + 1) := by
        rw [her]; exact (pow_le_pow_right₀ (by rw [← her]; exact he1) (Nat.le_succ w))
      rw [hsy]
      have h6 : ‖(6 : ℂ)‖ = 6 := by simp
      rw [h6, hX]
      have hfx0 : (0 : ℝ) ≤ (fixN N (((s * r : ℕ) : ℤ) • (1 : Mat2)) : ℝ) := by positivity
      have hw1 : (0 : ℝ) ≤ w + 1 := by positivity
      calc (s : ℝ) ^ w * (((w : ℝ) + 1) * (r : ℝ) ^ w / 6 * (fixN N (((s * r : ℕ) : ℤ) • (1 : Mat2)) : ℝ))
          ≤ (s : ℝ) ^ w * (((w : ℝ) + 1) * e ^ (w + 1) / 6 * (N : ℝ) ^ 2) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hs0 hN2) (pow_nonneg he0 (w + 1))]
    · simp; positivity
  have h2 : ‖2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
      (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
      2 * m.divisors.card * X := by
    have hterm : ∀ d ∈ m.divisors.filter (fun d => d * d < m),
        ‖(d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
          (N : ℝ) ^ 2 * e ^ (w + 1) := by
      intro d hd
      have hdm := (Finset.mem_filter.1 hd).2
      have hde : (d : ℝ) ≤ e := by
        rw [he]; apply Real.le_sqrt_of_sq_le; exact_mod_cast (by nlinarith : d ^ 2 ≤ m)
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      calc (d : ℝ) ^ (w + 1) * ‖(muN N _ _ : ℂ)‖ ≤ e ^ (w + 1) * (N : ℝ) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hde _) (norm_muN_le N _ _) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    have hsum := norm_sum_le (m.divisors.filter (fun d => d * d < m))
      (fun d => (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ))
    have hsum2 : ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        ‖(d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
        (m.divisors.card : ℝ) * ((N : ℝ) ^ 2 * e ^ (w + 1)) := by
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      have hc : ((m.divisors.filter (fun d => d * d < m)).card : ℝ) ≤ m.divisors.card := by
        exact_mod_cast Finset.card_filter_le _ _
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [norm_mul]
    have h2s : ‖2 * (s : ℂ) ^ w‖ = 2 * (s : ℝ) ^ w := by
      rw [norm_mul, norm_pow]; simp
    rw [h2s]
    calc 2 * (s : ℝ) ^ w * ‖∑ d ∈ m.divisors with d * d < m,
          (d : ℂ) ^ (w + 1) * (muN N ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖
        ≤ 2 * (s : ℝ) ^ w * ((m.divisors.card : ℝ) * ((N : ℝ) ^ 2 * e ^ (w + 1))) := by
          gcongr; exact hsum.trans hsum2
      _ = _ := by rw [hX]; ring
  have h3 : ‖(if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muN N ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0)‖ ≤ X := by
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have her : e = r := by
        rw [he, hr]; push_cast; exact Real.sqrt_mul_self (by positivity)
      rw [hrr, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, hX, her]
      calc (s : ℝ) ^ w * (r : ℝ) ^ (w + 1) * ‖(muN N _ _ : ℂ)‖
          ≤ (s : ℝ) ^ w * (r : ℝ) ^ (w + 1) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (norm_muN_le N _ _) (by positivity)
        _ = _ := by ring
    · simp; positivity
  have hcard : (0 : ℝ) ≤ m.divisors.card := by positivity
  rw [add_sub_cancel_right]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)).trans
    (le_of_eq ?_)
  rw [hX]; ring

end RamanujanPeterssonGeneral
