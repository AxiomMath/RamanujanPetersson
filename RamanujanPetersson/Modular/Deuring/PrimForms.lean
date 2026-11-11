module

public import RamanujanPetersson.Modular.Basic

/-!
# Hurwitz class numbers from primitive forms

Every reduced form of discriminant `-N` is `f · [a, b, c]` with `[a, b, c]` primitive reduced of
discriminant `-N/f²` and the same weight, so `H(N) = ∑_{f² ∣ N} H'(N/f²)`, `H'` the weighted count
of primitive reduced forms (`H'(D) = h(O)/(#O^×/2)` for the order of discriminant `-D`; hence
`H(4q - t²)/2 = ∑_{ℤ[π] ⊆ O} h(O)/#O^×`).

## Main definitions

* `hurwitzPrim`: `H'(N)`, the weighted number of primitive reduced forms `[a, b, c]` with
  `4ac - b² = N`.
* `formGcd`: the content `gcd(a, b, c)` of a form.

## Main results

* `hurwitz_eq_sum_prim`: `H(N) = ∑_{f ≥ 1, f² ∣ N} H'(N/f²)` for `N > 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Finset

/-- `H'(N)`: the number of primitive reduced forms `[a, b, c]` with `4ac - b² = N`, each weighted
by `hurwitzWeight a b c`. -/
def hurwitzPrim (N : ℤ) : ℚ :=
  ∑ x ∈ Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N with
    IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = N ∧
      Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1,
    hurwitzWeight x.1 x.2.1 x.2.2

/-- The content `gcd(a, b, c)` of a form, as an integer. -/
def formGcd (a b c : ℤ) : ℤ := (Int.gcd (Int.gcd a b) c : ℤ)

/-- For `f > 0`, `formGcd (f a) (f b) (f c) = f · formGcd a b c`. -/
lemma formGcd_mul (f a b c : ℤ) (hf : 0 < f) :
    formGcd (f * a) (f * b) (f * c) = f * formGcd a b c := by
  unfold formGcd
  have e1 : (Int.gcd (f * a) (f * b) : ℤ) = f * (Int.gcd a b : ℤ) := by
    rw [Int.gcd_mul_left]; push_cast; rw [abs_of_pos hf]
  rw [e1, Int.gcd_mul_left]
  push_cast; rw [abs_of_pos hf]

/-- `formGcd a b c` divides each of `a`, `b` and `c`. -/
lemma formGcd_dvd (a b c : ℤ) :
    formGcd a b c ∣ a ∧ formGcd a b c ∣ b ∧ formGcd a b c ∣ c := by
  unfold formGcd
  refine ⟨(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _),
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _), Int.gcd_dvd_right _ _⟩

/-- `formGcd a b c > 0` when `a > 0`. -/
lemma formGcd_pos (a b c : ℤ) (ha : 0 < a) : 0 < formGcd a b c := by
  unfold formGcd
  have : Int.gcd (Int.gcd a b) c ≠ 0 := by
    intro h
    have h1 := (Int.gcd_eq_zero_iff.1 h).1
    have h2 := (Int.gcd_eq_zero_iff.1 (Nat.cast_eq_zero.1 h1)).1
    omega
  exact Int.natCast_pos.2 (Nat.pos_of_ne_zero this)

/-- `Int.gcd (Int.gcd a b) c = 1 ↔ formGcd a b c = 1`. -/
lemma formGcd_eq_one_iff (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c = 1 ↔ formGcd a b c = 1 := by
  unfold formGcd; exact_mod_cast Iff.rfl

/-- For `f > 0`, `hurwitzWeight (f a) (f b) (f c) = hurwitzWeight a b c`. -/
lemma weight_mul (f a b c : ℤ) (hf : 0 < f) :
    hurwitzWeight (f * a) (f * b) (f * c) = hurwitzWeight a b c := by
  have hf' : f ≠ 0 := hf.ne'
  simp [hurwitzWeight, hf']

/-- For `f > 0`, `[f a, f b, f c]` is reduced iff `[a, b, c]` is reduced. -/
lemma reduced_mul (f a b c : ℤ) (hf : 0 < f) :
    IsReducedForm (f * a) (f * b) (f * c) ↔ IsReducedForm a b c := by
  unfold IsReducedForm
  rw [abs_mul, abs_of_pos hf]
  have h1 : 0 < f * a ↔ 0 < a := mul_pos_iff_of_pos_left hf
  have h2 : f * |b| ≤ f * a ↔ |b| ≤ a := mul_le_mul_iff_of_pos_left hf
  have h3 : f * a ≤ f * c ↔ a ≤ c := mul_le_mul_iff_of_pos_left hf
  have h4 : f * |b| = f * a ↔ |b| = a := mul_right_inj' hf.ne'
  have h5 : f * a = f * c ↔ a = c := mul_right_inj' hf.ne'
  have h6 : 0 ≤ f * b ↔ 0 ≤ b := mul_nonneg_iff_of_pos_left hf
  rw [h1, h2, h3, h4, h5, h6]

/-- A reduced form `[a, b, c]` with `4ac - b² = D` has `a ∈ [1, D]`, `b ∈ [-D, D]` and
`c ∈ [1, D]`. -/
lemma reduced_box (a b c D : ℤ) (h : IsReducedForm a b c) (hD : 4 * a * c - b ^ 2 = D) :
    a ∈ Finset.Icc (1 : ℤ) D ∧ b ∈ Finset.Icc (-D) D ∧ c ∈ Finset.Icc (1 : ℤ) D := by
  obtain ⟨ha, hb, hac, -⟩ := h
  have hc : 0 < c := by omega
  have hb2 : b ^ 2 ≤ a ^ 2 := by
    have := abs_le.1 hb
    nlinarith [sq_abs b]
  have haD : a ≤ D := by nlinarith
  have hb' := abs_le.1 hb
  simp only [Finset.mem_Icc]
  refine ⟨⟨by omega, haD⟩, ⟨by linarith, by linarith⟩, ⟨by omega, by nlinarith⟩⟩

/-- For `N > 0`, `H(N) = ∑_{f ≥ 1, f² ∣ N} H'(N/f²)`, where `H'` is `hurwitzPrim`. -/
theorem hurwitz_eq_sum_prim (N : ℤ) (hN : 0 < N) :
    hurwitz N = ∑ f ∈ Finset.Icc (1 : ℤ) N with f ^ 2 ∣ N, hurwitzPrim (N / f ^ 2) := by
  unfold hurwitz hurwitzPrim
  rw [ite_eq_right hN.ne', Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun p _ => (p.1 * p.2.1, p.1 * p.2.2.1, p.1 * p.2.2.2))
    (fun x _ => ⟨formGcd x.1 x.2.1 x.2.2, (x.1 / formGcd x.1 x.2.1 x.2.2,
      x.2.1 / formGcd x.1 x.2.1 x.2.2, x.2.2 / formGcd x.1 x.2.1 x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨f, a, b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hp
    obtain ⟨⟨⟨hf1, hfN⟩, hfd⟩, -, hred, hdisc, -⟩ := hp
    have hf : 0 < f := hf1
    obtain ⟨k, hk⟩ := hfd
    have hkd : N / f ^ 2 = k := by
      rw [hk]; exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [hkd] at hdisc
    have hred' := (reduced_mul f a b c hf).2 hred
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨?_, hred', ?_⟩
    · exact reduced_box _ _ _ N hred' (by rw [hk, ← hdisc]; ring) |>.elim fun h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2 ⊢
        exact ⟨h1, h2.1, h2.2⟩
    · rw [hk, ← hdisc]; ring
  · rintro ⟨a, b, c⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨-, hred, hdisc⟩ := hx
    have hpos := formGcd_pos a b c hred.1
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    generalize hg : formGcd a b c = g at *
    subst ha' hb' hc'
    rw [formGcd_mul g a' b' c' hpos] at hg
    have hprim : formGcd a' b' c' = 1 := by
      have : g * formGcd a' b' c' = g * 1 := by rw [hg, mul_one]
      exact mul_left_cancel₀ hpos.ne' this
    have hred' := (reduced_mul g a' b' c' hpos).1 hred
    have hD : 4 * a' * c' - b' ^ 2 = N / g ^ 2 := by
      have h2 : g ^ 2 * (4 * a' * c' - b' ^ 2) = N := by rw [← hdisc]; ring
      rw [← h2, Int.mul_ediv_cancel_left _ (by positivity)]
    have hdvd : g ^ 2 ∣ N := ⟨4 * a' * c' - b' ^ 2, by rw [← hdisc]; ring⟩
    have hNpos : 0 < N / g ^ 2 := by
      have := Int.ediv_pos_of_pos_of_dvd hN (by positivity) hdvd
      exact this
    have hgN : g ≤ N := by
      have : g ^ 2 ≤ N := Int.le_of_dvd hN hdvd
      nlinarith
    have hbox := reduced_box a' b' c' _ hred' hD
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product]
    simp only [Finset.mem_Icc] at hbox
    rw [Int.mul_ediv_cancel_left _ hpos.ne', Int.mul_ediv_cancel_left _ hpos.ne',
      Int.mul_ediv_cancel_left _ hpos.ne']
    refine ⟨⟨⟨hpos, hgN⟩, hdvd⟩, hbox, hred', hD, (formGcd_eq_one_iff _ _ _).2 hprim⟩
  · rintro ⟨f, a, b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hp
    obtain ⟨⟨⟨hf1, hfN⟩, hfd⟩, -, hred, hdisc, hprim⟩ := hp
    have hf : 0 < f := hf1
    have hp1 := (formGcd_eq_one_iff _ _ _).1 hprim
    have hG : formGcd (f * a) (f * b) (f * c) = f := by rw [formGcd_mul _ _ _ _ hf, hp1, mul_one]
    simp only [hG, Int.mul_ediv_cancel_left _ hf.ne']
  · rintro ⟨a, b, c⟩ hx
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    have hpos : 0 < formGcd a b c := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      exact formGcd_pos a b c hx.2.1.1
    generalize formGcd a b c = g at *
    subst ha' hb' hc'
    simp only [Int.mul_ediv_cancel_left _ hpos.ne']
  · rintro ⟨f, a, b, c⟩ hp
    exact (weight_mul f a b c (by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp; exact hp.1.1.1)).symm

end RamanujanPetersson
