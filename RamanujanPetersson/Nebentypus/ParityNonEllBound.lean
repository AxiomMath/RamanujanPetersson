module

public import RamanujanPetersson.Nebentypus.ParityNonEllDefs
public import RamanujanPetersson.Nebentypus.ParityBdryTrace

/-!
# Bounds for the non-elliptic terms of the trace on `VModParity`

Let `N ≥ 5`, `m ≥ 1`, and let `s m` be a unit mod `N`. In `nonEllParity N w s m` the boundary trace
`bdryTrParity N w s m` cancels the large half of each split hyperbolic term, which leaves
`s^w scalNParity N w s m - 2 s^w ∑_{d ∣ m, d² < m} d^(w+1) muNParity N w (s (m/d)) (s d)`, minus
`s^w e^(w+1) muNParity N w (s e) (s e)` when `m = e²`, plus `2 σ₁(m)` when `w = 0`. Each of these
terms is at most a multiple of `√m^(w+1)`. For a prime `p ∤ N` this bounds
`bdryComboParity N w p n`, after removing `2 pⁿ` when `w = 0`, by
`C (n + 1)^d ramanujanRadius p (w + 2) ^ n`.

## Main results

* `nonEllParity_formula`: the formula for `nonEllParity N w s m` above.
* `nonEllParity_sub_le`:
  `‖nonEllParity N w s m - 2 σ₁(m)‖ ≤ s^w N² (2 #divisors(m) + w + 2) √m^(w+1)`, the term `2 σ₁(m)`
  only for `w = 0`.
* `bdryComboParity_bound`: the bound for `bdryComboParity N w p n` above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

private theorem hyp_term_bdry (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w s m d : ℕ)
    (hs : IsUnit ((s : ℕ) : ZMod N)) (hd : d ∈ m.divisors.filter (fun d => d * d < m)) :
    (symTrace w ((m / d + d : ℕ) : ℤ) (m : ℤ) : ℂ) *
        ∑ b ∈ Finset.range (m / d - d),
          (fixNParity N w ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
        (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) := by
  obtain ⟨hdm, hlt⟩ := Finset.mem_filter.1 hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdm) (Nat.pos_of_ne_zero (Nat.mem_divisors.1 hdm).2)
  have hmul : (m / d) * d = m := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdm)
  have hda : d ≤ m / d := by nlinarith
  have h1 := sum_fixNParity_range N (by omega) w s (m / d) d hs hda
  have h1' : ∑ b ∈ Finset.range (m / d - d),
      (fixNParity N w ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      (((m / d : ℕ) : ℂ) - d) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) := by
    simpa using h1
  rw [h1', ← mul_assoc]
  congr 1
  clear h1 h1'
  generalize hA : m / d = A at *
  have h2 := RamanujanPeterssonGeneral.symTrace_mul_sub_bdry w (A : ℤ) (d : ℤ)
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

/-- For `N ≥ 5`, `m ≥ 1` and `s m` a unit mod `N`, `nonEllParity N w s m` equals
`s^w scalNParity N w s m - 2 s^w ∑_{d ∣ m, d² < m} d^(w+1) muNParity N w (s (m/d)) (s d)`, minus
`s^w e^(w+1) muNParity N w (s e) (s e)` if `m = e²`, plus `2 σ₁(m)` if `w = 0`. -/
theorem nonEllParity_formula (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    nonEllParity N w s m =
      (s : ℂ) ^ w * scalNParity N w s m
        - 2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
            (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)
        - (if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muNParity N w ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0)
        + (if w = 0 then 2 * (ArithmeticFunction.sigma 1 m : ℂ) else 0) := by
  have hsu : IsUnit ((s : ℕ) : ZMod N) := by
    have : IsUnit ((s : ZMod N) * (m : ZMod N)) := by simpa using hs
    exact isUnit_of_mul_isUnit_left this
  have hN3 : 3 ≤ N := by omega
  have hm0 : m ≠ 0 := by omega
  unfold nonEllParity
  rw [bdryTrParity_eq N hN3 w s m hm hs, epsN_eq m hm]
  unfold hypNParity
  set G : ℕ → ℂ := fun a => ((m / a : ℕ) : ℂ) * (((s * (m / a) : ℕ) : ℂ)) ^ w *
    (muNParity N w ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) with hG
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
      (symTrace w (((m / d : ℕ) : ℤ) + (d : ℤ)) (m : ℤ) : ℂ) *
        ∑ b ∈ Finset.range (m / d - d),
          (fixNParity N w ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ) =
      ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
          (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ) :=
    Finset.sum_congr rfl fun d hd => by
      simpa only [Nat.cast_add] using hyp_term_bdry N hN w s m d hsu hd
  have key : (s : ℂ) ^ w * ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        (((m / d : ℕ) : ℂ) ^ (w + 1) - (d : ℂ) ^ (w + 1)) *
          (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)
      - ∑ d ∈ m.divisors.filter (fun d => d * d < m), G d
      - ∑ d ∈ m.divisors.filter (fun d => d * d < m), G (m / d) =
      -(2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
            (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdd := (Finset.mem_filter.1 hd).1
    have hdiv : m / (m / d) = d := Nat.div_div_self (Nat.dvd_of_mem_divisors hdd) hm0
    have hsy := muNParity_symm N hN3 w ((s * d : ℕ) : ℤ) ((s * (m / d) : ℕ) : ℤ)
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
              (muNParity N w ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0) := by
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

/-- For `N ≥ 5`, `m ≥ 1` and `s m` a unit mod `N`,
`‖nonEllParity N w s m - 2 σ₁(m)‖ ≤ s^w N² (2 #divisors(m) + w + 2) √m^(w+1)`, where the term
`2 σ₁(m)` is present only when `w = 0`. -/
theorem nonEllParity_sub_le (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    ‖nonEllParity N w s m - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 m : ℂ) else 0)‖ ≤
      (s : ℝ) ^ w * (N : ℝ) ^ 2 * (2 * m.divisors.card + w + 2) * Real.sqrt m ^ (w + 1) := by
  rw [nonEllParity_formula N hN w s m hm hs]
  have hN3 : 3 ≤ N := by omega
  set e : ℝ := Real.sqrt m with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he1 : 1 ≤ e := by rw [he]; exact Real.one_le_sqrt.2 (by exact_mod_cast hm)
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hs0 : (0 : ℝ) ≤ (s : ℝ) ^ w := by positivity
  set X : ℝ := (s : ℝ) ^ w * (N : ℝ) ^ 2 * e ^ (w + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : ‖(s : ℂ) ^ w * scalNParity N w s m‖ ≤ (w + 1) * X := by
    unfold scalNParity
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have her : e = r := by
        rw [he, hr]; push_cast; exact Real.sqrt_mul_self (by positivity)
      rw [hrr, norm_mul, norm_mul, norm_mul, norm_div, norm_pow,
        Complex.norm_natCast]
      have hsym : symTrace w ((2 : ℤ) * (r : ℤ)) (m : ℤ) =
          ((w : ℤ) + 1) * (r : ℤ) ^ w := by
        rw [hr]
        exact RamanujanPeterssonGeneral.symTrace_diag_bdry w r
      have hsy : ‖((symTrace w ((2 : ℤ) * (r : ℤ)) (m : ℤ) : ℤ) : ℂ)‖ =
          ((w : ℝ) + 1) * (r : ℝ) ^ w := by
        rw [hsym]; push_cast
        rw [norm_mul, norm_pow, Complex.norm_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
          ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hfx : ‖fixNParity N w (((s * r : ℕ) : ℤ) • (1 : Mat2))‖ ≤ (N : ℝ) ^ 2 :=
        norm_fixNParity_le N hN3 w _
      have hr1 : (r : ℝ) ^ w ≤ e ^ (w + 1) := by
        rw [her]; exact (pow_le_pow_right₀ (by rw [← her]; exact he1) (Nat.le_succ w))
      rw [hsy]
      have h6 : ‖(6 : ℂ)‖ = 6 := by simp
      rw [h6, norm_one, hX]
      have hw1 : (0 : ℝ) ≤ w + 1 := by positivity
      have hprod : 0 ≤
          (s : ℝ) ^ w * ((w : ℝ) + 1) * e ^ (w + 1) * (N : ℝ) ^ 2 := by
        positivity
      have hcoef :
          (1 / 6 : ℝ) * (((w : ℝ) + 1) * (r : ℝ) ^ w) ≤
            ((w : ℝ) + 1) * e ^ (w + 1) / 6 := by
        calc
          (1 / 6 : ℝ) * (((w : ℝ) + 1) * (r : ℝ) ^ w) =
              (((w : ℝ) + 1) / 6) * (r : ℝ) ^ w := by ring
          _ ≤ (((w : ℝ) + 1) / 6) * e ^ (w + 1) := by gcongr
          _ = ((w : ℝ) + 1) * e ^ (w + 1) / 6 := by ring
      calc (s : ℝ) ^ w * ((1 / 6) *
              (((w : ℝ) + 1) * (r : ℝ) ^ w) *
              ‖fixNParity N w (((s * r : ℕ) : ℤ) • (1 : Mat2))‖)
          ≤ (s : ℝ) ^ w * (((w : ℝ) + 1) * e ^ (w + 1) / 6 * (N : ℝ) ^ 2) := by
            gcongr
        _ = ((s : ℝ) ^ w * ((w : ℝ) + 1) *
              e ^ (w + 1) * (N : ℝ) ^ 2) / 6 := by ring
        _ ≤ (s : ℝ) ^ w * ((w : ℝ) + 1) *
              e ^ (w + 1) * (N : ℝ) ^ 2 := by nlinarith
        _ = ((w : ℝ) + 1) *
              ((s : ℝ) ^ w * (N : ℝ) ^ 2 * e ^ (w + 1)) := by ring
    · simp; positivity
  have h2 : ‖2 * (s : ℂ) ^ w * ∑ d ∈ m.divisors with d * d < m,
      (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
      2 * m.divisors.card * X := by
    have hterm : ∀ d ∈ m.divisors.filter (fun d => d * d < m),
        ‖(d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
          (N : ℝ) ^ 2 * e ^ (w + 1) := by
      intro d hd
      have hdm := (Finset.mem_filter.1 hd).2
      have hde : (d : ℝ) ≤ e := by
        rw [he]; apply Real.le_sqrt_of_sq_le; exact_mod_cast (by nlinarith : d ^ 2 ≤ m)
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      calc (d : ℝ) ^ (w + 1) * ‖(muNParity N w _ _ : ℂ)‖ ≤ e ^ (w + 1) * (N : ℝ) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hde _) (norm_muNParity_le N hN3 w _ _) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    have hsum := norm_sum_le (m.divisors.filter (fun d => d * d < m))
      (fun d => (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ))
    have hsum2 : ∑ d ∈ m.divisors.filter (fun d => d * d < m),
        ‖(d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖ ≤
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
          (d : ℂ) ^ (w + 1) * (muNParity N w ((s * (m / d) : ℕ) : ℤ) ((s * d : ℕ) : ℤ) : ℂ)‖
        ≤ 2 * (s : ℝ) ^ w * ((m.divisors.card : ℝ) * ((N : ℝ) ^ 2 * e ^ (w + 1))) := by
          gcongr; exact hsum.trans hsum2
      _ = _ := by rw [hX]; ring
  have h3 : ‖(if IsSquare m then
            (s : ℂ) ^ w * (Nat.sqrt m : ℂ) ^ (w + 1) *
              (muNParity N w ((s * Nat.sqrt m : ℕ) : ℤ) ((s * Nat.sqrt m : ℕ) : ℤ) : ℂ) else 0)‖ ≤ X := by
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hrr : Nat.sqrt m = r := by rw [hr]; exact Nat.sqrt_eq r
      have her : e = r := by
        rw [he, hr]; push_cast; exact Real.sqrt_mul_self (by positivity)
      rw [hrr, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, hX, her]
      calc (s : ℝ) ^ w * (r : ℝ) ^ (w + 1) * ‖(muNParity N w _ _ : ℂ)‖
          ≤ (s : ℝ) ^ w * (r : ℝ) ^ (w + 1) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (norm_muNParity_le N hN3 w _ _) (by positivity)
        _ = _ := by ring
    · simp; positivity
  have hcard : (0 : ℝ) ≤ m.divisors.card := by positivity
  rw [add_sub_cancel_right]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)).trans
    (le_of_eq ?_)
  rw [hX]; ring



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

/-- For `N ≥ 5` and a prime `p ∤ N`, there are `C` and `d` with
`‖bdryComboParity N w p n - 2 pⁿ‖ ≤ C (n + 1)^d ramanujanRadius p (w + 2) ^ n` for every `n ≥ 1`,
where the term `2 pⁿ` is present only when `w = 0`. -/
theorem bdryComboParity_bound (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖bdryComboParity N w p n - (if w = 0 then 2 * (p : ℂ) ^ n else 0)‖ ≤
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
  have hE1 := nonEllParity_sub_le N hN w 1 (p ^ n) (Nat.one_le_pow _ _ hp.pos)
    (by simpa using hunit n)
  rw [Nat.cast_pow, sqrt_pow_eq_radius p hp1, card_divisors_prime_pow' p hp] at hE1
  set E1 := nonEllParity N w 1 (p ^ n) - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 (p ^ n) : ℂ) else 0)
    with hE1def
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hw0 : (0 : ℝ) ≤ w := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  by_cases h2 : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hE2 := nonEllParity_sub_le N hN w p (p ^ k) (Nat.one_le_pow _ _ hp.pos)
      (by rw [← pow_succ']; exact hunit _)
    rw [Nat.cast_pow, card_divisors_prime_pow' p hp] at hE2
    set E2 := nonEllParity N w p (p ^ k) - (if w = 0 then 2 * (ArithmeticFunction.sigma 1 (p ^ k) : ℂ) else 0)
      with hE2def
    have key : bdryComboParity N w p (k + 2) - (if w = 0 then 2 * (p : ℂ) ^ (k + 2) else 0) =
        E1 - (p : ℂ) * E2 + (if w = 0 then 2 else 0) := by
      unfold bdryComboParity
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
    have key : bdryComboParity N w p 1 - (if w = 0 then 2 * (p : ℂ) ^ 1 else 0) =
        E1 + (if w = 0 then 2 else 0) := by
      unfold bdryComboParity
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

end RamanujanPeterssonNebentypus
