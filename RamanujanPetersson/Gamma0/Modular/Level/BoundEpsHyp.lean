module

public import RamanujanPetersson.Modular.ES.Basic
public import RamanujanPetersson.Modular.Basic

/-!
# The split hyperbolic part of `∑_t H_ext(4n - t²)`

Write `H = hurwitz` and `H_ext = hurwitzExt`. For `n ≥ 1`, `H_ext(4n - t²) - H(4n - t²)` vanishes
unless `t² - 4n = u²` with `u > 0`. In that case `t = ±(a + d)` with `a d = n`, `a > d` and
`u = a - d`, and the difference is `-(a - d)/2`. Summing over `|t| ≤ 2n` gives
`∑_t (H_ext - H)(4n - t²) = -∑_{ad = n, a > d} (a - d) = -(σ₁(n) - ∑_{d ∣ n} min(d, n/d))`.

## Main results

* `sum_hurwitzExt_sub_w0_bdry`: this identity, with each term weighted by `symTrace 0 t n = 1`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

open Finset

private theorem hurwitz_of_neg' (N : ℤ) (hN : N < 0) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right hN.ne]
  have : Finset.Icc (1 : ℤ) N = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [this]

private theorem symTrace_neg_pow (a q : ℤ) (n : ℕ) :
    symTrace n (-a) q = (-1) ^ n * symTrace n a q := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more n ih1 ih2 =>
    simp only [symTrace, ih1, ih2]; ring

private theorem symTrace_even_neg (a q : ℤ) : symTrace 0 (-a) q = symTrace 0 a q := by
  rw [symTrace_neg_pow]; norm_num

private theorem symTrace_mul_sub (k : ℕ) (a d : ℤ) :
    symTrace k (a + d) (a * d) * (a - d) = a ^ (k + 1) - d ^ (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]; ring
  | more n ih1 ih2 =>
    simp only [symTrace]
    have : (( a + d) * symTrace (n + 1) (a + d) (a * d) - a * d * symTrace n (a + d) (a * d)) * (a - d)
      = (a + d) * (symTrace (n + 1) (a + d) (a * d) * (a - d)) - a * d * (symTrace n (a + d) (a * d) * (a - d)) := by ring
    rw [this, ih1, ih2]; ring

/-- For `0 < d < a` with `a d = n`, the summand at `t = a + d` is `-(a - d)/2`. -/
private theorem term_val (n : ℕ) (a d : ℤ) (hd : 0 < d) (hda : d < a) (h : a * d = n) :
    (symTrace 0 (a + d) n : ℚ) *
      (hurwitzExt (4 * n - (a + d) ^ 2) - hurwitz (4 * n - (a + d) ^ 2)) =
      -(1 / 2 : ℚ) * ((a : ℚ) ^ 1 - (d : ℚ) ^ 1) := by
  have hD : 4 * (n : ℤ) - (a + d) ^ 2 = -((a - d) * (a - d)) := by rw [← h]; ring
  have hneg : 4 * (n : ℤ) - (a + d) ^ 2 < 0 := by rw [hD]; nlinarith
  rw [hurwitz_of_neg' _ hneg]
  have hext : hurwitzExt (4 * (n : ℤ) - (a + d) ^ 2) = -((a : ℚ) - d) / 2 := by
    unfold hurwitzExt
    rw [ite_eq_right (by omega), hD, neg_neg, ite_eq_left ⟨a - d, rfl⟩, Int.sqrt_eq]
    push_cast
    rw [abs_of_nonneg (by have : (d : ℚ) < a := by exact_mod_cast hda
                          linarith)]
  rw [hext, ← h]
  have := symTrace_mul_sub 0 a d
  have hq : (symTrace 0 (a + d) (a * d) : ℚ) * ((a : ℚ) - d) = (a : ℚ) ^ 1 - (d : ℚ) ^ 1 := by
    exact_mod_cast this
  push_cast
  linear_combination (-(1 / 2 : ℚ)) * hq

private theorem exists_pair (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (h : (symTrace 0 t n : ℚ) *
      (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) ≠ 0) :
    ∃ a d : ℕ, 0 < d ∧ d < a ∧ a * d = n ∧ (t = a + d ∨ t = -((a : ℤ) + d)) := by
  by_cases h0 : 0 ≤ 4 * (n : ℤ) - t ^ 2
  · exfalso; apply h
    unfold hurwitzExt; rw [ite_eq_left h0]; simp
  rw [hurwitz_of_neg' _ (by omega)] at h
  unfold hurwitzExt at h
  rw [ite_eq_right h0] at h
  by_cases hsq : IsSquare (-(4 * (n : ℤ) - t ^ 2))
  swap
  · exfalso; apply h; rw [ite_eq_right hsq]; simp
  obtain ⟨u, hu⟩ := hsq
  have hs : |t| * |t| - |u| * |u| = 4 * n := by
    rw [abs_mul_abs_self, abs_mul_abs_self]; nlinarith
  have hw : 0 < |u| := by
    rcases (abs_nonneg u).lt_or_eq with h1 | h1
    · exact h1
    · exfalso; rw [← h1] at hs; nlinarith [abs_mul_abs_self t]
  have hst : 0 ≤ |t| := abs_nonneg t
  have hpar : Even (|t| + |u|) := by
    have h2 : Even (|t| * |t| - |u| * |u|) := ⟨2 * n, by rw [hs]; ring⟩
    simp only [Int.even_sub, Int.even_mul] at h2
    rw [Int.even_add]; tauto
  obtain ⟨a', ha'⟩ := hpar
  set d' : ℤ := |t| - a' with hd'
  have hsu : |u| = a' - d' := by omega
  have hprod : a' * d' = n := by nlinarith
  have ha0 : 0 < a' := by omega
  have hd0 : 0 < d' := by
    by_contra hc
    nlinarith
  have hda : d' < a' := by omega
  lift d' to ℕ using hd0.le with d
  lift a' to ℕ using ha0.le with a
  refine ⟨a, d, by exact_mod_cast hd0, by exact_mod_cast hda, by exact_mod_cast hprod, ?_⟩
  have : |t| = (a : ℤ) + d := by omega
  rcases abs_choice t with h1 | h1 <;> [left; right] <;> omega

private theorem F_neg (n : ℕ) (t : ℤ) :
    (symTrace 0 (-t) n : ℚ) *
      (hurwitzExt (4 * n - (-t) ^ 2) - hurwitz (4 * n - (-t) ^ 2)) =
    (symTrace 0 t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) := by
  rw [symTrace_even_neg, neg_sq]

private theorem mem_P (n d : ℕ) (hn : 1 ≤ n) (hd : d ∈ n.divisors.filter (fun d => d * d < n)) :
    0 < d ∧ d < n / d ∧ (n / d) * d = n := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
  refine ⟨hd0, ?_, hmul⟩
  by_contra hc
  push Not at hc
  nlinarith

private theorem rhs_eq (n : ℕ) (hn : 1 ≤ n) :
    ((ArithmeticFunction.sigma 1 n : ℚ) - minDivSum 1 n) =
      ∑ d ∈ n.divisors.filter (fun d => d * d < n), (((n / d : ℕ) : ℚ) ^ 1 - (d : ℚ) ^ 1) := by
  have h1 : (ArithmeticFunction.sigma 1 n : ℚ) - minDivSum 1 n =
      ∑ d ∈ n.divisors, ((d : ℚ) ^ 1 - (min d (n / d) : ℕ) ^ 1) := by
    rw [ArithmeticFunction.sigma_apply, minDivSum]; push_cast
    rw [Finset.sum_sub_distrib]
  rw [h1]
  have h2 : ∑ d ∈ n.divisors, ((d : ℚ) ^ 1 - (min d (n / d) : ℕ) ^ 1) =
      ∑ d ∈ n.divisors.filter (fun d => n < d * d), ((d : ℚ) ^ 1 - (min d (n / d) : ℕ) ^ 1) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnd
    simp only [Finset.mem_filter, not_and, not_lt] at hnd
    have hdle := hnd hd
    have hdn := (Nat.mem_divisors.1 hd).1
    have : d ≤ n / d := by
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hdn (by omega))]; exact hdle
    rw [min_eq_left this]; simp
  rw [h2]
  refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    by_contra hc
    push Not at hc
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    have hmin : min d (n / d) = n / d := by
      apply min_eq_right
      by_contra hc
      push Not at hc
      nlinarith
    rw [hmin, Nat.div_div_self hdn (by omega)]

/-- For `n ≥ 1`, the sum over `t ∈ [-2n, 2n]` of
`symTrace 0 t n · (hurwitzExt (4n - t²) - hurwitz (4n - t²))` is `-(σ₁(n) - minDivSum 1 n)`; the
factor `symTrace 0 t n` equals `1`. -/
theorem sum_hurwitzExt_sub_w0_bdry (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace 0 t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) =
      -((ArithmeticFunction.sigma 1 n : ℚ) - minDivSum 1 n) := by
  set F : ℤ → ℚ := fun t => (symTrace 0 t n : ℚ) *
    (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) with hF
  set P := n.divisors.filter (fun d => d * d < n) with hP
  set g : ℕ → ℤ := fun d => ((n / d : ℕ) : ℤ) + d with hg
  have hFg : ∀ d ∈ P, F (g d) = -(1 / 2 : ℚ) * (((n / d : ℕ) : ℚ) ^ 1 - (d : ℚ) ^ 1) := by
    intro d hd
    obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
    have := term_val n ((n / d : ℕ) : ℤ) d (by exact_mod_cast h0) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    refine this.trans ?_
    simp only [Int.cast_natCast]
  have hgpos : ∀ d ∈ P, 0 < g d := by
    intro d hd
    obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
    simp only [hg]; positivity
  have hginj : Set.InjOn g P := by
    intro d₁ h₁ d₂ h₂ he
    obtain ⟨a0, a1, a2⟩ := mem_P n d₁ hn h₁
    obtain ⟨b0, b1, b2⟩ := mem_P n d₂ hn h₂
    simp only [hg] at he
    have e1 : (((n / d₁ : ℕ) : ℤ)) * d₁ = ((n / d₂ : ℕ) : ℤ) * d₂ := by exact_mod_cast a2.trans b2.symm
    have l1 : d₁ < n / d₁ := a1
    have l2 : d₂ < n / d₂ := b1
    have : ((d₁ : ℤ) - d₂) * ((d₁ : ℤ) - ((n / d₂ : ℕ) : ℤ)) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exfalso
      have : (d₁ : ℤ) = ((n / d₂ : ℕ) : ℤ) := sub_eq_zero.1 h
      have : (n / d₁ : ℕ) = d₂ := by
        have : ((n / d₁ : ℕ) : ℤ) = d₂ := by omega
        exact_mod_cast this
      omega
  have hsub : ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), F t =
      ∑ t ∈ P.image g ∪ P.image (fun d => -g d), F t := by
    symm
    apply Finset.sum_subset
    · intro t ht
      simp only [Finset.mem_union, Finset.mem_image] at ht
      rcases ht with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
        have : (n / d) * d = n := h2
        simp only [Finset.mem_Icc, hg]
        have : (n / d : ℕ) ≤ n := Nat.div_le_self _ _
        have : (n / d : ℕ) * d = n := h2
        constructor <;> push_cast <;> nlinarith
      · obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
        simp only [Finset.mem_Icc, hg]
        have : (n / d : ℕ) ≤ n := Nat.div_le_self _ _
        have : (n / d : ℕ) * d = n := h2
        constructor <;> push_cast <;> nlinarith
    · intro t _ ht
      by_contra hne
      obtain ⟨a, d, h0, h1, h2, h3⟩ := exists_pair n hn t hne
      apply ht
      have hdP : d ∈ P := by
        simp only [hP, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨a, by rw [← h2]; ring⟩, by omega⟩, by nlinarith⟩
      have hnd : n / d = a := by
        apply Nat.div_eq_of_eq_mul_left h0; exact h2.symm
      have hnd' : ((n / d : ℕ) : ℤ) = a := by exact_mod_cast hnd
      simp only [Finset.mem_union, Finset.mem_image]
      rcases h3 with h3 | h3
      · left; exact ⟨d, hdP, by simp only [hg]; rw [hnd']; omega⟩
      · right; exact ⟨d, hdP, by simp only [hg]; rw [hnd']; omega⟩
  have hdisj : Disjoint (P.image g) (P.image (fun d => -g d)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨d, hd, rfl⟩ := h1
    obtain ⟨e, he, hee⟩ := h2
    have := hgpos d hd
    have := hgpos e he
    omega
  have hsum : ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), F t = -∑ d ∈ P, (((n / d : ℕ) : ℚ) ^ 1 - (d : ℚ) ^ 1) := by
    rw [hsub, Finset.sum_union hdisj, Finset.sum_image hginj,
      Finset.sum_image (fun x hx y hy h => hginj hx hy (neg_injective h))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have e : F (-g d) = F (g d) := F_neg n (g d)
    show F (g d) + F (-g d) = _
    rw [e, hFg d hd]; ring
  rw [hsum, rhs_eq n hn]

end RamanujanPeterssonGeneral
