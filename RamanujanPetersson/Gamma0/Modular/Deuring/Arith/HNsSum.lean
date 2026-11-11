module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.MatConj
public import RamanujanPetersson.Modular.Deuring.PrimForms

/-!
# `HNs` as a sum over orders

The reduced forms of discriminant `-D` are grouped by their content `f`: a form of content `f` is
`f · [a', b', c']` with `[a', b', c']` primitive and reduced of discriminant `-D/f²` and of the
same `hurwitzWeight`, and `fixN N (formMat t a b c) = fixN N (ordMat t q f)`. For the Ihara term,
`p • formMat (t/p) a b c = formMat t (p a) (p b) (p c)` has content `p f`, and
`fixN N (ordMat t q (p f)) = fixN N (ordMat t q f)` when `p ∤ N`. Below, `H' = hurwitzPrim` is the
primitive Hurwitz class number.

## Main results

* `sum_reduced_eq_sum_prim_hns`: a sum over the reduced forms of discriminant `-D` of
  `hurwitzWeight` times a function `G` of the content is `∑_{f² ∣ D} H'(D/f²) G(f)`.
* `HNs_one_eq_sum`: `HNs N 1 t q = ∑_{f² ∣ 4q - t²} H'((4q - t²)/f²) fixN N (ordMat t q f)`.
* `HNs_p_eq_sum`: the analogous formula for the Ihara term `HNs N p (t/p) p^(n-2)`, `p ∤ N`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- If `S a b c = hurwitzWeight a b c * G (formGcd a b c)` for every reduced form `[a, b, c]` with
`4ac - b² = D`, then the sum of `S` over these forms is
`∑_{1 ≤ f ≤ D, f² ∣ D} hurwitzPrim (D / f²) * G f`. -/
theorem sum_reduced_eq_sum_prim_hns (D : ℤ) (hD : 0 < D) (S : ℤ → ℤ → ℤ → ℚ) (G : ℤ → ℚ)
    (hS : ∀ a b c, IsReducedForm a b c → 4 * a * c - b ^ 2 = D →
      S a b c = hurwitzWeight a b c * G (formGcd a b c)) :
    ∑ x ∈ Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D, S x.1 x.2.1 x.2.2 =
    ∑ f ∈ Finset.Icc (1 : ℤ) D with f ^ 2 ∣ D, hurwitzPrim (D / f ^ 2) * G f := by
  have hL : ∑ x ∈ Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D, S x.1 x.2.1 x.2.2 =
      ∑ x ∈ Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D,
        hurwitzWeight x.1 x.2.1 x.2.2 * G (formGcd x.1 x.2.1 x.2.2) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    exact hS _ _ _ hx.2.1 hx.2.2
  rw [hL]
  have hR : ∑ f ∈ Finset.Icc (1 : ℤ) D with f ^ 2 ∣ D, hurwitzPrim (D / f ^ 2) * G f =
      ∑ f ∈ Finset.Icc (1 : ℤ) D with f ^ 2 ∣ D,
        ∑ x ∈ Finset.Icc (1 : ℤ) (D / f ^ 2) ×ˢ Finset.Icc (-(D / f ^ 2)) (D / f ^ 2) ×ˢ
          Finset.Icc (1 : ℤ) (D / f ^ 2) with
          IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D / f ^ 2 ∧
            Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1,
          hurwitzWeight x.1 x.2.1 x.2.2 * G f := by
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold hurwitzPrim
    rw [Finset.sum_mul]
  rw [hR, Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun p _ => (p.1 * p.2.1, p.1 * p.2.2.1, p.1 * p.2.2.2))
    (fun x _ => ⟨formGcd x.1 x.2.1 x.2.2, (x.1 / formGcd x.1 x.2.1 x.2.2,
      x.2.1 / formGcd x.1 x.2.1 x.2.2, x.2.2 / formGcd x.1 x.2.1 x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨f, a, b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hp
    obtain ⟨⟨⟨hf1, hfN⟩, hfd⟩, -, hred, hdisc, -⟩ := hp
    have hf : 0 < f := hf1
    obtain ⟨k, hk⟩ := hfd
    have hkd : D / f ^ 2 = k := by
      rw [hk]; exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [hkd] at hdisc
    have hred' := (reduced_mul f a b c hf).2 hred
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨?_, hred', ?_⟩
    · exact reduced_box _ _ _ D hred' (by rw [hk, ← hdisc]; ring) |>.elim fun h1 h2 => by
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
    have hD' : 4 * a' * c' - b' ^ 2 = D / g ^ 2 := by
      have h2 : g ^ 2 * (4 * a' * c' - b' ^ 2) = D := by rw [← hdisc]; ring
      rw [← h2, Int.mul_ediv_cancel_left _ (by positivity)]
    have hdvd : g ^ 2 ∣ D := ⟨4 * a' * c' - b' ^ 2, by rw [← hdisc]; ring⟩
    have hgN : g ≤ D := by
      have : g ^ 2 ≤ D := Int.le_of_dvd hD hdvd
      nlinarith
    have hbox := reduced_box a' b' c' _ hred' hD'
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product]
    simp only [Finset.mem_Icc] at hbox
    rw [Int.mul_ediv_cancel_left _ hpos.ne', Int.mul_ediv_cancel_left _ hpos.ne',
      Int.mul_ediv_cancel_left _ hpos.ne']
    refine ⟨⟨⟨hpos, hgN⟩, hdvd⟩, hbox, hred', hD', (formGcd_eq_one_iff _ _ _).2 hprim⟩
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
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hp
    have hf : 0 < f := hp.1.1.1
    have hp1 := (formGcd_eq_one_iff _ _ _).1 hp.2.2.2.2
    have hG : formGcd (f * a) (f * b) (f * c) = f := by rw [formGcd_mul _ _ _ _ hf, hp1, mul_one]
    simp only [hG, weight_mul f a b c hf]

/-- For `t² < 4q`, `HNs N 1 t q` is the sum over `1 ≤ f ≤ 4q - t²` with `f² ∣ 4q - t²` of
`hurwitzPrim ((4q - t²) / f²) * fixN N (ordMat t q f)`. -/
theorem HNs_one_eq_sum (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    HNs N 1 t q = ∑ f ∈ Icc (1 : ℤ) (4 * (q : ℤ) - t ^ 2) with f ^ 2 ∣ 4 * (q : ℤ) - t ^ 2,
      hurwitzPrim ((4 * (q : ℤ) - t ^ 2) / f ^ 2) * (fixN N (ordMat t q f) : ℚ) := by
  unfold HNs
  refine sum_reduced_eq_sum_prim_hns _ hpos
    (fun a b c => hurwitzWeight a b c * (fixN N (((1 : ℕ) : ℤ) • formMat t a b c) : ℚ))
    (fun f => (fixN N (ordMat t q f) : ℚ)) ?_
  intro a b c _ hD
  simp only [Nat.cast_one, one_smul]
  rw [fixN_formMat N t a b c q hD hpos]

/-- The Ihara term: for a prime `p ∤ N`, `n ≥ 2`, `p ∣ t` and `t² < 4pⁿ`,
`HNs N p (t / p) (p ^ (n - 2))` is the sum over `1 ≤ f ≤ 4pⁿ - t²` with `(p f)² ∣ 4pⁿ - t²` of
`hurwitzPrim ((4pⁿ - t²) / (p f)²) * fixN N (ordMat t (p ^ n) f)`. -/
theorem HNs_p_eq_sum (N : ℕ) [NeZero N] (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ)
    (hn : 2 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    HNs N p (t / p) (p ^ (n - 2)) =
      ∑ f ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with ((p : ℤ) * f) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
        hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((p : ℤ) * f) ^ 2) * (fixN N (ordMat t (p ^ n) f) : ℚ) := by
  obtain ⟨s, rfl⟩ := hpt
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hts : (p : ℤ) * s / p = s := Int.mul_ediv_cancel_left _ hp0
  rw [hts]
  have hpow : (p : ℤ) ^ n = p ^ 2 * p ^ (n - 2) := by
    rw [← pow_add]; congr 1; omega
  set D' : ℤ := 4 * ((p ^ (n - 2) : ℕ) : ℤ) - s ^ 2 with hD'
  have hDD : 4 * (p : ℤ) ^ n - ((p : ℤ) * s) ^ 2 = p ^ 2 * D' := by
    rw [hD']; push_cast; rw [hpow]; ring
  have hD'pos : 0 < D' := by
    have : 0 < (p : ℤ) ^ 2 * D' := by rw [← hDD]; exact hpos
    exact pos_of_mul_pos_right this (by positivity) |> fun h => by simpa using h
  unfold HNs
  have key := sum_reduced_eq_sum_prim_hns D' hD'pos
    (fun a b c => hurwitzWeight a b c *
      (fixN N (((p : ℕ) : ℤ) • formMat s a b c) : ℚ))
    (fun f => (fixN N (ordMat ((p : ℤ) * s) (p ^ n) f) : ℚ)) ?_
  · simp only [] 
    rw [show (4 * ((p ^ (n - 2) : ℕ) : ℤ) - s ^ 2) = D' from rfl, key]
    refine Finset.sum_congr ?_ ?_
    · ext f
      simp only [Finset.mem_filter, Finset.mem_Icc, hDD]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · have hp2 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
          nlinarith [mul_le_mul_of_nonneg_right hp2 hD'pos.le]
        · rw [mul_pow]; exact mul_dvd_mul_left _ h3
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · have : f ^ 2 ≤ D' := by
            rw [mul_pow] at h3
            exact Int.le_of_dvd hD'pos (Int.dvd_of_mul_dvd_mul_left (by positivity) h3)
          nlinarith
        · rw [mul_pow] at h3; exact Int.dvd_of_mul_dvd_mul_left (by positivity) h3
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      have hf' : f ^ 2 ∣ D' := by
        have := hf.2
        rw [hDD, mul_pow] at this
        exact Int.dvd_of_mul_dvd_mul_left (by positivity) this
      obtain ⟨k, hk⟩ := hf'
      rw [hDD, hk, mul_pow, show (p : ℤ) ^ 2 * (f ^ 2 * k) = ((p : ℤ) ^ 2 * f ^ 2) * k by ring,
        Int.mul_ediv_cancel_left _ (mul_pos (pow_pos hp1 2) (pow_pos (by have := hf.1.1; omega : (0 : ℤ) < f) 2)).ne',
        Int.mul_ediv_cancel_left _ (pow_pos (by have := hf.1.1; omega : (0 : ℤ) < f) 2).ne']
  · intro a b c hred hD
    have hbs : (s - b) % 2 = 0 := by
      have h4 : s ^ 2 - b ^ 2 = 4 * ((p ^ (n - 2) : ℕ) : ℤ) - 4 * a * c := by rw [hD'] at hD; linarith
      have : (s - b) * (s + b) % 2 = 0 := by
        have : (s - b) * (s + b) = 2 * (2 * ((p ^ (n - 2) : ℕ) : ℤ) - 2 * a * c) := by nlinarith
        omega
      rcases Int.emod_two_eq_zero_or_one (s - b) with h | h
      · exact h
      · exfalso
        have h2 : (s + b) % 2 = 1 := by omega
        have := Int.mul_emod (s - b) (s + b) 2
        rw [h, h2] at this; omega
    have hmat : ((p : ℕ) : ℤ) • formMat s a b c = formMat ((p : ℤ) * s) (p * a) (p * b) (p * c) := by
      obtain ⟨m, hm⟩ : ∃ m, s - b = 2 * m := ⟨(s - b) / 2, by omega⟩
      have e1 : (p : ℤ) * s - p * b = 2 * (p * m) := by rw [← mul_sub, hm]; ring
      have e2 : s + b = 2 * (s - m) := by omega
      have e3 : (p : ℤ) * s + p * b = 2 * (p * (s - m)) := by rw [← mul_add, e2]; ring
      unfold formMat
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e1, e3, hm, e2, Int.mul_ediv_cancel_left _ (two_ne_zero)]
    have hD2 : 4 * (p * a) * (p * c) - (p * b) ^ 2 = 4 * (p : ℤ) ^ n - ((p : ℤ) * s) ^ 2 := by
      rw [hDD, ← hD]; ring
    have hD2' : 4 * (p * a) * (p * c) - (p * b) ^ 2 = 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := by
      rw [hD2]; push_cast; ring
    have hposn : 0 < 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := by push_cast; exact hpos
    rw [hmat, fixN_formMat N _ _ _ _ _ hD2' hposn, formGcd_mul _ _ _ _ hp1]
    have hg := formGcd_pos a b c hred.1
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    generalize formGcd a b c = g at *
    subst ha' hb' hc'
    have hq : (4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) = ((p : ℤ) * g) ^ 2 * (4 * a' * c' - b' ^ 2) := by
      rw [← hD2']; ring
    have hdvd : ((p : ℤ) * g) ^ 2 ∣ 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := ⟨_, hq⟩
    have hdiv : (4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2 =
        4 * a' * c' - b' ^ 2 := by
      rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
    have hmod4 : ((4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2) % 4 = 0 ∨
        ((4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2) % 4 = 3 := by
      rw [hdiv, show 4 * a' * c' = 4 * (a' * c') by ring]
      have h1 : b' ^ 2 % 4 = 0 ∨ b' ^ 2 % 4 = 1 := by
        have : b' ^ 2 % 4 = (b' % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
        have h4 : b' % 4 = 0 ∨ b' % 4 = 1 ∨ b' % 4 = 2 ∨ b' % 4 = 3 := by omega
        rcases h4 with h | h | h | h <;> simp [h] at this <;> omega
      omega
    have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
    rw [fixN_ordMat_mul N ((p : ℤ) * s) (p ^ n) g p hg hp1 hcop hposn hdvd hmod4]

end RamanujanPeterssonGeneral
