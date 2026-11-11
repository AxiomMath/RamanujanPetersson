module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.TowerPrim

/-!
# The `p`-tower of primitive class numbers

Let `H' = hurwitzPrim` and `towerP p X = H'(X) + (1 - p) ∑_{j ≥ 1, p^(2j) ∣ X} H'(X/p^(2j))`. Since
`H'(p² Z) = (p - (-Z/p)) H'(Z)` for every prime `p` (`hurwitzPrim_prime_sq_mul`),
`towerP p (p² Z) = towerP p Z - (-Z/p) H'(Z)`: the tower is constant above a level divisible by
`p`, and equals `(1 - (-Y/p)) H'(Y)` at its bottom `Y`.

## Main results

* `sum_sub_eq_sum_towerP`: for `φ` with `φ(pf) = φ(f)` whenever `H'(D/(pf)²)` can be nonzero,
  `∑_f φ(f) (H'(D/f²) - p H'(D/(pf)²)) = ∑_{p ∤ m} φ(m) towerP p (D/m²)`.
* `towerP_eq_zero`: for `p ∣ t`, `t ≠ 0` and `t² ∉ {q, 2q, 3q}` with `q = pⁿ`, every
  `towerP p ((4q - t²)/m²)` with `p ∤ m` vanishes. Writing `t = pᵃ t'`, the bottom of the tower is
  `Y = (4p^(n-2a) - t'²)/m²`, and `-Y ≡ (t'/m)²` is a nonzero square modulo `p` (and `≡ 1 mod 8`
  for `p = 2`), so `(-Y/p) = 1`.
* `exists_abs_towerP_le`: `towerP p (c pᵏ)`, `1 ≤ c ≤ 4`, is bounded independently of `k`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

private lemma hurwitzPrim_eq_zero_ss (N : ℤ) (hN : N % 4 = 1 ∨ N % 4 = 2) : hurwitzPrim N = 0 := by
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

private lemma mod4_mul_sq_ss (p : ℕ) (hp : p.Prime) (Y : ℤ) (h : Y % 4 = 0 ∨ Y % 4 = 3) :
    ((p : ℤ) ^ 2 * Y) % 4 = 0 ∨ ((p : ℤ) ^ 2 * Y) % 4 = 3 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · subst h2; push_cast; omega
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) = 2 * k + 1 := ⟨(p : ℤ) / 2, by omega⟩
    have : (p : ℤ) ^ 2 * Y = 4 * ((k ^ 2 + k) * Y) + Y := by rw [hk]; ring
    omega

private lemma div_pow_ss (D m P : ℤ) (j : ℕ) (hm : 0 < m) (hP : 0 < P) (h1 : m ^ 2 ∣ D)
    (h2 : P ^ (2 * j) ∣ D / m ^ 2) : (P ^ j * m) ^ 2 ∣ D ∧ D / (P ^ j * m) ^ 2 = D / m ^ 2 / P ^ (2 * j) := by
  obtain ⟨X, hX⟩ := h1
  have hX' : D / m ^ 2 = X := by rw [hX]; exact Int.mul_ediv_cancel_left _ (by positivity)
  rw [hX'] at h2 ⊢
  obtain ⟨Z, hZ⟩ := h2
  have hD : D = (P ^ j * m) ^ 2 * Z := by rw [hX, hZ]; ring
  have hZ' : X / P ^ (2 * j) = Z := by rw [hZ]; exact Int.mul_ediv_cancel_left _ (by positivity)
  refine ⟨⟨Z, hD⟩, ?_⟩
  rw [hZ', hD]; exact Int.mul_ediv_cancel_left _ (by positivity)

private lemma div_pow_rev_ss (D m P : ℤ) (j : ℕ) (hm : 0 < m) (h : (P ^ j * m) ^ 2 ∣ D) :
    m ^ 2 ∣ D ∧ P ^ (2 * j) ∣ D / m ^ 2 := by
  obtain ⟨Z, hZ⟩ := h
  have hD : D = m ^ 2 * (P ^ (2 * j) * Z) := by rw [hZ]; ring
  refine ⟨⟨_, hD⟩, ?_⟩
  rw [hD, Int.mul_ediv_cancel_left _ (by positivity)]
  exact dvd_mul_right _ _

private lemma pow_mul_inj_ss (P : ℤ) (hP : 1 < P) : ∀ (j j' : ℕ) (m m' : ℤ), ¬ P ∣ m → ¬ P ∣ m' →
    P ^ j * m = P ^ j' * m' → j = j' ∧ m = m' := by
  have hP0 : P ≠ 0 := by omega
  intro j
  induction j with
  | zero =>
    intro j' m m' hm hm' h
    cases j' with
    | zero => simpa using h
    | succ j' =>
      exfalso; apply hm
      simp only [pow_zero, one_mul] at h
      rw [h, pow_succ]; exact ⟨P ^ j' * m', by ring⟩
  | succ j ih =>
    intro j' m m' hm hm' h
    cases j' with
    | zero =>
      exfalso; apply hm'
      simp only [pow_zero, one_mul] at h
      rw [← h, pow_succ]; exact ⟨P ^ j * m, by ring⟩
    | succ j' =>
      have : P ^ j * m = P ^ j' * m' := by
        apply mul_left_cancel₀ hP0
        calc P * (P ^ j * m) = P ^ (j + 1) * m := by ring
          _ = P ^ (j' + 1) * m' := h
          _ = P * (P ^ j' * m') := by ring
      obtain ⟨h1, h2⟩ := ih j' m m' hm hm' this
      exact ⟨by omega, h2⟩


private lemma phi_pow_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (φ : ℤ → ℚ)
    (hφ : ∀ f : ℤ, 0 < f → ((p : ℤ) * f) ^ 2 ∣ D → (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3 →
      φ ((p : ℤ) * f) = φ f) :
    ∀ (j : ℕ) (m : ℤ), 0 < m → ((p : ℤ) ^ j * m) ^ 2 ∣ D →
      (D / ((p : ℤ) ^ j * m) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) ^ j * m) ^ 2) % 4 = 3 →
      φ ((p : ℤ) ^ j * m) = φ m := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  intro j
  induction j with
  | zero => intro m _ _ _; simp
  | succ j ih =>
    intro m hm hdvd hmod
    have hpow : (p : ℤ) ^ (j + 1) * m = p * ((p : ℤ) ^ j * m) := by ring
    rw [hpow] at hdvd hmod ⊢
    have hf : 0 < (p : ℤ) ^ j * m := by positivity
    rw [hφ _ hf hdvd hmod]
    apply ih m hm
    · exact dvd_trans ⟨(p : ℤ) ^ 2, by ring⟩ hdvd
    · obtain ⟨Y, hY⟩ := hdvd
      have e1 : D / ((p : ℤ) * ((p : ℤ) ^ j * m)) ^ 2 = Y := by
        rw [hY]; exact Int.mul_ediv_cancel_left _ (by positivity)
      have e2 : D / ((p : ℤ) ^ j * m) ^ 2 = (p : ℤ) ^ 2 * Y := by
        rw [hY, show ((p : ℤ) * ((p : ℤ) ^ j * m)) ^ 2 * Y = ((p : ℤ) ^ j * m) ^ 2 * ((p : ℤ) ^ 2 * Y) by ring]
        exact Int.mul_ediv_cancel_left _ (by positivity)
      rw [e1] at hmod
      rw [e2]
      exact mod4_mul_sq_ss p hp Y hmod

private lemma le_pow_ss (p : ℕ) (hp : p.Prime) (j : ℕ) : (j : ℤ) ≤ (p : ℤ) ^ (2 * j) := by
  have h1 : j < p ^ j := Nat.lt_pow_self hp.one_lt
  have h2 : p ^ j ≤ p ^ (2 * j) := Nat.pow_le_pow_right hp.pos (by omega)
  exact_mod_cast (h1.trans_le h2).le


private lemma le_of_sq_dvd_ss (D f : ℤ) (hD : 0 < D) (hf : 0 < f) (h : f ^ 2 ∣ D) : f ≤ D := by
  have := Int.le_of_dvd hD h
  nlinarith

private lemma claim1_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : 0 < D) (φ : ℤ → ℚ)
    (hφ : ∀ f : ℤ, 0 < f → ((p : ℤ) * f) ^ 2 ∣ D → (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3 →
      φ ((p : ℤ) * f) = φ f) :
    ∑ f ∈ Icc (1 : ℤ) D with ((p : ℤ) * f) ^ 2 ∣ D, hurwitzPrim (D / ((p : ℤ) * f) ^ 2) * φ f =
      ∑ g ∈ ((Icc (1 : ℤ) D).filter (fun g => g ^ 2 ∣ D)) with (p : ℤ) ∣ g, hurwitzPrim (D / g ^ 2) * φ g := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  refine Finset.sum_bij (fun f _ => (p : ℤ) * f) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_Icc] at hf ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf
    have h4 := le_of_sq_dvd_ss D _ hD (by positivity) h3
    refine ⟨⟨⟨by nlinarith, h4⟩, h3⟩, dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact mul_left_cancel₀ hp0.ne' h
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨f, rfl⟩⟩ := hg
    have hf : 0 < f := by
      by_contra hc; push Not at hc; nlinarith
    refine ⟨f, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by nlinarith⟩, h3⟩
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_Icc] at hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf
    by_cases hc : (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3
    · rw [hφ f (by omega) h3 hc]
    · rw [hurwitzPrim_eq_zero_ss _ (by omega)]; simp


private lemma claim2_ss (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : 0 < D) (φ : ℤ → ℚ)
    (hφ : ∀ f : ℤ, 0 < f → ((p : ℤ) * f) ^ 2 ∣ D → (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3 →
      φ ((p : ℤ) * f) = φ f) :
    ∑ g ∈ ((Icc (1 : ℤ) D).filter (fun g => g ^ 2 ∣ D)) with (p : ℤ) ∣ g, hurwitzPrim (D / g ^ 2) * φ g =
      ∑ m ∈ (Icc (1 : ℤ) D) with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m,
        φ m * ∑ j ∈ Finset.Icc 1 (D / m ^ 2).toNat with (p : ℤ) ^ (2 * j) ∣ D / m ^ 2,
          hurwitzPrim (D / m ^ 2 / (p : ℤ) ^ (2 * j)) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hphi := phi_pow_ss p hp D φ hφ
  have e : ∑ m ∈ (Icc (1 : ℤ) D) with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m,
        φ m * ∑ j ∈ Finset.Icc 1 (D / m ^ 2).toNat with (p : ℤ) ^ (2 * j) ∣ D / m ^ 2,
          hurwitzPrim (D / m ^ 2 / (p : ℤ) ^ (2 * j)) =
      ∑ x ∈ ((Icc (1 : ℤ) D).filter (fun m => m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m)).sigma
          (fun m => (Finset.Icc 1 (D / m ^ 2).toNat).filter (fun j => (p : ℤ) ^ (2 * j) ∣ D / m ^ 2)),
        φ x.1 * hurwitzPrim (D / x.1 ^ 2 / (p : ℤ) ^ (2 * x.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  rw [e]
  symm
  refine Finset.sum_bij (fun x _ => (p : ℤ) ^ x.2 * x.1) ?_ ?_ ?_ ?_
  · rintro ⟨m, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨⟨hm1, hmD⟩, hm2, hpm⟩, ⟨hj1, hj2⟩, hj3⟩ := hx
    obtain ⟨h1, -⟩ := div_pow_ss D m p j hm1 hp0 hm2 hj3
    have hj0 : 1 ≤ j := hj1
    have hpos : 0 < (p : ℤ) ^ j * m := by positivity
    have hle := le_of_sq_dvd_ss D _ hD hpos h1
    refine ⟨⟨⟨by omega, hle⟩, h1⟩, ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ]
    exact ⟨(p : ℤ) ^ j' * m, by ring⟩
  · rintro ⟨m, j⟩ hx ⟨m', j'⟩ hx' h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx hx'
    obtain ⟨h1, h2⟩ := pow_mul_inj_ss p hp1 j j' m m' hx.1.2.2 hx'.1.2.2 h
    subst h1; subst h2; rfl
  · intro g hg
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    obtain ⟨⟨⟨hg1, hgD⟩, hg2⟩, hpg⟩ := hg
    obtain ⟨n, hn⟩ : ∃ n : ℕ, g = n := ⟨g.toNat, by omega⟩
    subst hn
    obtain ⟨e, n', hn', hen⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) p hp.ne_one
    have hgz : ((n : ℕ) : ℤ) = (p : ℤ) ^ e * (n' : ℤ) := by rw [hen]; push_cast; ring
    have hn'pos : 0 < (n' : ℤ) := by
      have : n' ≠ 0 := by rintro rfl; omega
      exact_mod_cast Nat.pos_of_ne_zero this
    have hn'p : ¬ (p : ℤ) ∣ (n' : ℤ) := by exact_mod_cast hn'
    have he1 : 1 ≤ e := by
      by_contra hc
      have : e = 0 := by omega
      subst this
      apply hn'p; simpa [hgz] using hpg
    have hdiv : ((p : ℤ) ^ e * (n' : ℤ)) ^ 2 ∣ D := by rw [← hgz]; exact hg2
    obtain ⟨h1, h2⟩ := div_pow_rev_ss D (n' : ℤ) p e hn'pos hdiv
    have hX : 0 < D / (n' : ℤ) ^ 2 := Int.ediv_pos_of_pos_of_dvd hD (by positivity) h1
    have hle1 := le_of_sq_dvd_ss D _ hD hn'pos h1
    have hle2 : (e : ℤ) ≤ D / (n' : ℤ) ^ 2 :=
      (le_pow_ss p hp e).trans (Int.le_of_dvd hX h2)
    refine ⟨⟨(n' : ℤ), e⟩, ⟨⟨⟨by show 1 ≤ (n' : ℤ); omega, hle1⟩, h1, hn'p⟩, ⟨he1, ?_⟩, h2⟩, hgz.symm⟩
    show e ≤ (D / (n' : ℤ) ^ 2).toNat
    omega
  · rintro ⟨m, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨hm1, hmD⟩, hm2, hpm⟩, ⟨hj1, hj2⟩, hj3⟩ := hx
    obtain ⟨h1, h4⟩ := div_pow_ss D m p j (by omega) hp0 hm2 hj3
    show φ m * hurwitzPrim (D / m ^ 2 / (p : ℤ) ^ (2 * j)) = hurwitzPrim (D / ((p : ℤ) ^ j * m) ^ 2) * φ ((p : ℤ) ^ j * m)
    rw [h4]
    by_cases hc : (D / m ^ 2 / (p : ℤ) ^ (2 * j)) % 4 = 0 ∨ (D / m ^ 2 / (p : ℤ) ^ (2 * j)) % 4 = 3
    · rw [hphi j m (by omega) h1 (by rw [h4]; exact hc), mul_comm]
    · rw [hurwitzPrim_eq_zero_ss _ (by omega)]; simp

/-- For a prime `p`, `D > 0` and `φ` with `φ (p f) = φ f` whenever `(p f)² ∣ D` and
`D / (p f)² ≡ 0` or `3 mod 4`, with `H' = hurwitzPrim` and all indices in `[1, D]`:
`∑_{f² ∣ D} H'(D / f²) φ f - p ∑_{(p f)² ∣ D} H'(D / (p f)²) φ f` equals
`∑_{m² ∣ D, p ∤ m} φ m * towerP p (D / m²)`. -/
theorem sum_sub_eq_sum_towerP (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : 0 < D) (φ : ℤ → ℚ)
    (hφ : ∀ f : ℤ, 0 < f → ((p : ℤ) * f) ^ 2 ∣ D → (D / ((p : ℤ) * f) ^ 2) % 4 = 0 ∨ (D / ((p : ℤ) * f) ^ 2) % 4 = 3 →
      φ ((p : ℤ) * f) = φ f) :
    ∑ f ∈ Icc (1 : ℤ) D with f ^ 2 ∣ D, hurwitzPrim (D / f ^ 2) * φ f -
        (p : ℚ) * ∑ f ∈ Icc (1 : ℤ) D with ((p : ℤ) * f) ^ 2 ∣ D, hurwitzPrim (D / ((p : ℤ) * f) ^ 2) * φ f =
      ∑ m ∈ Icc (1 : ℤ) D with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m, φ m * towerP p (D / m ^ 2) := by
  rw [claim1_ss p hp D hD φ hφ]
  have hsplit := Finset.sum_filter_add_sum_filter_not ((Icc (1 : ℤ) D).filter (fun g => g ^ 2 ∣ D))
    (fun g => (p : ℤ) ∣ g) (fun g => hurwitzPrim (D / g ^ 2) * φ g)
  have hS1 : ((Icc (1 : ℤ) D).filter (fun g => g ^ 2 ∣ D)).filter (fun g => ¬ (p : ℤ) ∣ g) =
      (Icc (1 : ℤ) D).filter (fun m => m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m) := by
    rw [Finset.filter_filter]
  rw [hS1] at hsplit
  have hc2 := claim2_ss p hp D hD φ hφ
  have hR : ∑ m ∈ (Icc (1 : ℤ) D).filter (fun m => m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m), φ m * towerP p (D / m ^ 2) =
      ∑ m ∈ (Icc (1 : ℤ) D).filter (fun m => m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m), hurwitzPrim (D / m ^ 2) * φ m +
      (1 - (p : ℚ)) * ∑ m ∈ (Icc (1 : ℤ) D) with m ^ 2 ∣ D ∧ ¬ (p : ℤ) ∣ m,
        φ m * ∑ j ∈ Finset.Icc 1 (D / m ^ 2).toNat with (p : ℤ) ^ (2 * j) ∣ D / m ^ 2,
          hurwitzPrim (D / m ^ 2 / (p : ℤ) ^ (2 * j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold towerP
    ring
  rw [hR, ← hc2, ← hsplit]
  ring

private lemma kronSym_eq_zero_ss (p : ℕ) (hp : p.Prime) (d : ℤ) (h : (p : ℤ) ∣ d) : kronSym d p = 0 := by
  unfold kronSym
  by_cases h2 : p = 2
  · subst h2; rw [ite_eq_left rfl, ite_eq_left (by exact_mod_cast h)]
  · rw [ite_eq_right h2]
    haveI : NeZero p := ⟨hp.ne_zero⟩
    rw [jacobiSym.eq_zero_iff_not_coprime]
    simp only [ne_eq, not_not]
    intro h1
    have := Int.dvd_gcd h (dvd_refl (p : ℤ))
    rw [h1] at this
    have h4 : p ∣ 1 := by exact_mod_cast this
    exact hp.one_lt.ne' (Nat.dvd_one.1 h4)

private lemma tower_sum_ss (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z) :
    ∑ j ∈ Finset.Icc 1 ((p : ℤ) ^ 2 * Z).toNat with (p : ℤ) ^ (2 * j) ∣ (p : ℤ) ^ 2 * Z,
        hurwitzPrim ((p : ℤ) ^ 2 * Z / (p : ℤ) ^ (2 * j)) =
      hurwitzPrim Z + ∑ j ∈ Finset.Icc 1 Z.toNat with (p : ℤ) ^ (2 * j) ∣ Z, hurwitzPrim (Z / (p : ℤ) ^ (2 * j)) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hset : (Finset.Icc 1 ((p : ℤ) ^ 2 * Z).toNat).filter (fun j => (p : ℤ) ^ (2 * j) ∣ (p : ℤ) ^ 2 * Z) =
      insert 1 (((Finset.Icc 1 Z.toNat).filter (fun j => (p : ℤ) ^ (2 * j) ∣ Z)).image (· + 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hj3⟩
      by_cases hj : j = 1
      · exact Or.inl hj
      · right
        refine ⟨j - 1, ⟨⟨by omega, ?_⟩, ?_⟩, by omega⟩
        · have hdv : (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * (j - 1)) ∣ (p : ℤ) ^ 2 * Z := by
            rw [← pow_add]; convert hj3 using 2; omega
          have := Int.le_of_dvd hZ ((mul_dvd_mul_iff_left (by positivity)).1 hdv)
          have h5 := le_pow_ss p hp (j - 1)
          omega
        · have hdv : (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * (j - 1)) ∣ (p : ℤ) ^ 2 * Z := by
            rw [← pow_add]; convert hj3 using 2; omega
          exact (mul_dvd_mul_iff_left (by positivity)).1 hdv
    · rintro (rfl | ⟨j', ⟨⟨hj1, hj2⟩, hj3⟩, rfl⟩)
      · refine ⟨⟨le_refl _, ?_⟩, by norm_num⟩
        have : 1 ≤ (p : ℤ) ^ 2 * Z := by nlinarith
        omega
      · refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have h4 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
          have h6 : Z + 1 ≤ (p : ℤ) ^ 2 * Z := by nlinarith [mul_le_mul_of_nonneg_right h4 hZ.le]
          omega
        · have : (p : ℤ) ^ (2 * (j' + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * j') := by rw [← pow_add]; congr 1; ring
          rw [this]; exact mul_dvd_mul_left _ hj3
  rw [hset, Finset.sum_insert, Finset.sum_image]
  · congr 1
    · rw [show (p : ℤ) ^ (2 * 1) = (p : ℤ) ^ 2 by norm_num]
      rw [Int.mul_ediv_cancel_left _ (by positivity)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : (p : ℤ) ^ (2 * (j + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * j) := by rw [← pow_add]; congr 1; ring
      obtain ⟨W, hW⟩ := (Finset.mem_filter.1 hj).2
      rw [this, hW, show (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * j) * W) = ((p : ℤ) ^ 2 * (p : ℤ) ^ (2 * j)) * W by ring,
        Int.mul_ediv_cancel_left _ (by positivity), Int.mul_ediv_cancel_left _ (by positivity)]
  · intro a _ b _ h; simpa using h
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, not_exists, not_and]
    intro x hx; omega

private lemma towerP_sq_ss (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z) :
    towerP p ((p : ℤ) ^ 2 * Z) = towerP p Z + hurwitzPrim ((p : ℤ) ^ 2 * Z) - p * hurwitzPrim Z := by
  unfold towerP
  rw [tower_sum_ss p hp Z hZ]
  ring

private lemma towerP_sq_of_dvd_ss (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z) (hpZ : (p : ℤ) ∣ Z)
    (h2 : p = 2 → Z % 4 = 0) : towerP p ((p : ℤ) ^ 2 * Z) = towerP p Z := by
  rw [towerP_sq_ss p hp Z hZ]
  by_cases hm : Z % 4 = 0 ∨ Z % 4 = 3
  · rw [hurwitzPrim_prime_sq_mul p hp Z hZ hm, kronSym_eq_zero_ss p hp (-Z) (by simpa using hpZ)]
    push_cast; ring
  · have hp2 : p ≠ 2 := fun h => hm (Or.inl (h2 h))
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have hz : hurwitzPrim Z = 0 := hurwitzPrim_eq_zero_ss Z (by omega)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) = 2 * k + 1 := ⟨(p : ℤ) / 2, by omega⟩
    have : (p : ℤ) ^ 2 * Z = 4 * ((k ^ 2 + k) * Z) + Z := by rw [hk]; ring
    have hz2 : hurwitzPrim ((p : ℤ) ^ 2 * Z) = 0 := hurwitzPrim_eq_zero_ss _ (by omega)
    rw [hz, hz2]; ring

private lemma towerP_bound_ss (p : ℕ) (hp : p.Prime) (c : ℤ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    ∀ k : ℕ, 4 ≤ k → towerP p (c * (p : ℤ) ^ k) = towerP p (c * (p : ℤ) ^ (k - 2)) := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have e : c * (p : ℤ) ^ (k' + 2) = (p : ℤ) ^ 2 * (c * (p : ℤ) ^ k') := by ring
  simp only [Nat.add_sub_cancel]
  rw [e]
  apply towerP_sq_of_dvd_ss p hp _ (by positivity)
  · exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
  · intro h2; subst h2
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 2 := ⟨k' - 2, by omega⟩
    have : c * ((2 : ℕ) : ℤ) ^ (k'' + 2) = 4 * (c * 2 ^ k'') := by push_cast; ring
    omega

private lemma decomp_ss (p : ℕ) (hp : p.Prime) (t : ℤ) (ht : t ≠ 0) :
    ∃ (a : ℕ) (t' : ℤ), t = (p : ℤ) ^ a * t' ∧ ¬ (p : ℤ) ∣ t' := by
  obtain ⟨a, u, hu, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := t.natAbs) (by omega) p hp.ne_one
  have hu' : ¬ (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast hu
  have h' : (t.natAbs : ℤ) = (p : ℤ) ^ a * u := by rw [h]; push_cast; ring
  rcases Int.natAbs_eq t with h1 | h1
  · exact ⟨a, u, by rw [h1, h'] <;> ring, hu'⟩
  · refine ⟨a, -(u : ℤ), ?_, by rwa [dvd_neg]⟩
    rw [h1, h']; ring_nf

private lemma odd_sq_mod8_ss (x : ℤ) (h : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u + 1 := ⟨x / 2, by omega⟩
  obtain ⟨v, hv⟩ := Int.even_mul_succ_self u
  have : (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 := by ring
  omega

private lemma tower_bottom_ss (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) (hpY : ¬ (p : ℤ) ∣ Y)
    (hk : kronSym (-Y) p = 1) (hd : p = 2 → Y % 4 = 3) : towerP p ((p : ℤ) ^ 2 * Y) = 0 := by
  have hT : towerP p Y = hurwitzPrim Y := by
    unfold towerP
    have : (Finset.Icc 1 Y.toNat).filter (fun j => (p : ℤ) ^ (2 * j) ∣ Y) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hj hdv
      apply hpY
      refine dvd_trans ?_ hdv
      exact dvd_pow_self _ (by omega)
    rw [this]; simp
  rw [towerP_sq_ss p hp Y hY, hT]
  by_cases hm : Y % 4 = 0 ∨ Y % 4 = 3
  · rw [hurwitzPrim_prime_sq_mul p hp Y hY hm, hk]
    push_cast; ring
  · have hp2 : p ≠ 2 := fun h => hm (Or.inr (hd h))
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have hz : hurwitzPrim Y = 0 := hurwitzPrim_eq_zero_ss Y (by omega)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) = 2 * k + 1 := ⟨(p : ℤ) / 2, by omega⟩
    have : (p : ℤ) ^ 2 * Y = 4 * ((k ^ 2 + k) * Y) + Y := by rw [hk]; ring
    have hz2 : hurwitzPrim ((p : ℤ) ^ 2 * Y) = 0 := hurwitzPrim_eq_zero_ss _ (by omega)
    rw [hz, hz2]; ring

private lemma tower_pow_ss (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) :
    ∀ a : ℕ, 1 ≤ a → towerP p ((p : ℤ) ^ (2 * a) * Y) = towerP p ((p : ℤ) ^ 2 * Y) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => rfl
  | succ a ha ih =>
    rw [← ih]
    have e : (p : ℤ) ^ (2 * (a + 1)) * Y = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * a) * Y) := by ring
    rw [e]
    apply towerP_sq_of_dvd_ss p hp _ (by positivity)
    · exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
    · intro h2; subst h2
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have : ((2 : ℕ) : ℤ) ^ (2 * (b + 1)) * Y = 4 * (((2 : ℕ) : ℤ) ^ (2 * b) * Y) := by push_cast; ring
      omega

/-- For a prime `p`, `n ≥ 1` and `p ∣ t` with `t ≠ 0`, `t² ∉ {pⁿ, 2pⁿ, 3pⁿ}` and `t² < 4pⁿ`, and
for `m > 0` with `p ∤ m` and `m² ∣ 4pⁿ - t²`: `towerP p ((4pⁿ - t²) / m²) = 0`. -/
theorem towerP_eq_zero (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t)
    (ht0 : t ≠ 0) (h1 : t ^ 2 ≠ (p : ℤ) ^ n) (h2 : t ^ 2 ≠ 2 * (p : ℤ) ^ n)
    (h3 : t ^ 2 ≠ 3 * (p : ℤ) ^ n) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) (m : ℤ) (hm : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) (hmD : m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) :
    towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨a, t', ht, ht'⟩ := decomp_ss p hp t ht0
  have ha1 : 1 ≤ a := by
    by_contra hc
    have : a = 0 := by omega
    subst this
    apply ht'; simpa [ht] using hpt
  have ht'0 : t' ≠ 0 := by rintro rfl; apply ht0; rw [ht]; ring
  have hpn : 0 < (p : ℤ) ^ n := by positivity
  have h2a : 2 * a < n := by
    by_contra hc
    push Not at hc
    obtain ⟨r, hr⟩ : ∃ r, 2 * a = n + r := ⟨2 * a - n, by omega⟩
    have hts : t ^ 2 = (p : ℤ) ^ n * ((p : ℤ) ^ r * t' ^ 2) := by
      rw [ht, show (p : ℤ) ^ a * t' = (p : ℤ) ^ a * t' from rfl, mul_pow, ← pow_mul, mul_comm a 2, hr, pow_add]; ring
    have hspos : 0 < (p : ℤ) ^ r * t' ^ 2 := by positivity
    have hs4 : (p : ℤ) ^ r * t' ^ 2 < 4 := by
      by_contra hge
      push Not at hge
      nlinarith [mul_le_mul_of_nonneg_left hge hpn.le]
    have : (p : ℤ) ^ r * t' ^ 2 = 1 ∨ (p : ℤ) ^ r * t' ^ 2 = 2 ∨ (p : ℤ) ^ r * t' ^ 2 = 3 := by omega
    rcases this with h | h | h
    · exact h1 (by rw [hts, h]; ring)
    · exact h2 (by rw [hts, h]; ring)
    · exact h3 (by rw [hts, h]; ring)
  obtain ⟨r, hr⟩ : ∃ r, n = 2 * a + r := ⟨n - 2 * a, by omega⟩
  have hr1 : 1 ≤ r := by omega
  have hD : 4 * (p : ℤ) ^ n - t ^ 2 = (p : ℤ) ^ (2 * a) * (4 * (p : ℤ) ^ r - t' ^ 2) := by
    rw [ht, hr]; ring
  have hcop : IsCoprime (m ^ 2) ((p : ℤ) ^ (2 * a)) :=
    (((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 hpm).symm).pow
  rw [hD] at hmD hpos
  obtain ⟨Y, hY⟩ := hcop.dvd_of_dvd_mul_left hmD
  have hD2 : (p : ℤ) ^ (2 * a) * (4 * (p : ℤ) ^ r - t' ^ 2) = m ^ 2 * ((p : ℤ) ^ (2 * a) * Y) := by
    rw [hY]; ring
  rw [hD, hD2, Int.mul_ediv_cancel_left _ (by positivity)]
  rw [hD2] at hpos
  have hYpos : 0 < Y := by
    by_contra hc
    push Not at hc
    have : 0 ≤ m ^ 2 * (p : ℤ) ^ (2 * a) := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos this hc]
  have hkey : m ^ 2 * Y + t' ^ 2 = 4 * (p : ℤ) ^ r := by linarith
  have hpY : ¬ (p : ℤ) ∣ Y := by
    rintro ⟨w, hw⟩
    apply ht'
    have h4 : (p : ℤ) ∣ t' ^ 2 := by
      have : t' ^ 2 = 4 * (p : ℤ) ^ r - m ^ 2 * Y := by linarith
      rw [this, hw]
      refine dvd_sub (Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _) ⟨m ^ 2 * w, by ring⟩
    exact hpZ.dvd_of_dvd_pow h4
  rw [tower_pow_ss p hp Y hYpos a ha1]
  rcases hp.eq_two_or_odd with h2p | hodd
  · have hm2 : m % 2 = 1 := by
      have : ¬ (2 : ℤ) ∣ m := by simpa [h2p] using hpm
      omega
    have ht2 : t' % 2 = 1 := by
      have : ¬ (2 : ℤ) ∣ t' := by simpa [h2p] using ht'
      omega
    have hm8 := odd_sq_mod8_ss m hm2
    have ht8 := odd_sq_mod8_ss t' ht2
    have h4r : 4 * (p : ℤ) ^ r % 8 = 0 := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [h2p, pow_succ]; push_cast; omega
    obtain ⟨k, hk⟩ : ∃ k, m ^ 2 = 8 * k + 1 := ⟨m ^ 2 / 8, by omega⟩
    have e : m ^ 2 * Y = 8 * (k * Y) + Y := by rw [hk]; ring
    have hY8 : Y % 8 = 7 := by omega
    apply tower_bottom_ss p hp Y hYpos hpY
    · unfold kronSym
      rw [ite_eq_left h2p, ite_eq_right (by omega), ite_eq_left (Or.inl (by omega))]
    · intro _; omega
  · have hp2 : p ≠ 2 := by omega
    apply tower_bottom_ss p hp Y hYpos hpY
    · unfold kronSym
      rw [ite_eq_right hp2]
      have hcm : IsCoprime m (p : ℤ) := ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 hpm).symm
      have hg : Int.gcd m (p : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.1 hcm
      have hcm2 : IsCoprime t' (p : ℤ) := ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 ht').symm
      have hg2 : Int.gcd t' (p : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.1 hcm2
      have e1 : jacobiSym (-Y * m ^ 2) p = jacobiSym (t' ^ 2) p := by
        apply jacobiSym.mod_left'
        have : (-Y * m ^ 2) ≡ t' ^ 2 [ZMOD (p : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨4 * (p : ℤ) ^ (r - 1), by
            obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            have e : (4 : ℤ) * (p : ℤ) ^ (r' + 1) = p * (4 * (p : ℤ) ^ r') := by ring
            linarith [hkey, e]⟩
        exact this
      rw [jacobiSym.mul_left, jacobiSym.sq_one' hg, jacobiSym.sq_one' hg2, mul_one] at e1
      exact e1
    · intro h; exact absurd h hp2

/-- For a prime `p` there is `C` with `|towerP p (c pᵏ)| ≤ C` for all `k` and all `1 ≤ c ≤ 4`. -/
theorem exists_abs_towerP_le (p : ℕ) (hp : p.Prime) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ c : ℤ, 1 ≤ c → c ≤ 4 → |(towerP p (c * (p : ℤ) ^ k) : ℝ)| ≤ C := by
  set Cq : ℚ := ∑ c ∈ Icc (1 : ℤ) 4, ∑ k ∈ Finset.range 4, |towerP p (c * (p : ℤ) ^ k)| with hCq
  refine ⟨(Cq : ℝ), fun k c hc1 hc4 => ?_⟩
  have key : ∀ k : ℕ, |towerP p (c * (p : ℤ) ^ k)| ≤ Cq := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · have h1 : |towerP p (c * (p : ℤ) ^ k)| ≤ ∑ k ∈ Finset.range 4, |towerP p (c * (p : ℤ) ^ k)| :=
          Finset.single_le_sum (f := fun k => |towerP p (c * (p : ℤ) ^ k)|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 hk)
        refine h1.trans ?_
        exact Finset.single_le_sum (f := fun c => ∑ k ∈ Finset.range 4, |towerP p (c * (p : ℤ) ^ k)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_Icc.2 ⟨hc1, hc4⟩)
      · rw [towerP_bound_ss p hp c hc1 hc4 k (by omega)]
        exact ih (k - 2) (by omega)
  have := key k
  rw [← Rat.cast_abs]
  exact_mod_cast this

end RamanujanPeterssonGeneral
