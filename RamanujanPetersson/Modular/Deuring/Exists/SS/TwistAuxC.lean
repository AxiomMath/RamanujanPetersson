module

public import RamanujanPetersson.Modular.Deuring.Exists.SS.TwistAuxB

/-!
# Sextic twists of `y² = x³ + 1`: a generator of `Fˣ` and periodic sums

Let `F` be finite of characteristic `≠ 2, 3` with `q = #F ≡ 1 mod 3`, and `S(b) = ∑_x χ(x³ + b)`.
Indexing `Fˣ` by powers of a generator `g` (a nonsquare), `k ↦ S(gᵏ)` is `6`-periodic with
`S(g^{k+3}) = -S(gᵏ)`; the first and second moments of `S` then force, when `S(1)² = 4q`, each `t`
with `t² = q` to be the trace of `y² = x³ + b` for at least `(q - 1)/3` values `b`.

## Main results

* `sum_range_six_mul_periodic`: `∑_{k < 6n} h(k) = n ∑_{c < 6} h(c)` for `6`-periodic `h`.
* `sum_erase_eq_sum_range`: `∑_{b ≠ 0} f(b) = ∑_{k < q - 1} f(gᵏ)` for a generator `g`.
* `card_core`: at least `(q - 1)/3` values `b ≠ 0` give trace `t`, for each `t² = q`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- For `h` with `h (k + 6) = h k`, `∑_{k < 6n} h(k) = n ∑_{c < 6} h(c)`. -/
lemma sum_range_six_mul_periodic (h : ℕ → ℤ) (hp : ∀ k, h (k + 6) = h k) (n : ℕ) :
    ∑ k ∈ Finset.range (6 * n), h k = n * ∑ c ∈ Finset.range 6, h c := by
  have hj : ∀ j c : ℕ, h (6 * j + c) = h c := by
    intro j; induction j with
    | zero => intro c; simp
    | succ j ih => intro c; rw [show 6 * (j + 1) + c = (6 * j + c) + 6 by ring, hp, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 6 * (n + 1) = 6 * n + 6 by ring, Finset.sum_range_add, ih]
    simp only [hj]
    push_cast; ring

/-- Re-indexing `Fˣ` by powers of a generator `g`: `∑_{b ≠ 0} f(b) = ∑_{k < q - 1} f(gᵏ)`. -/
lemma sum_erase_eq_sum_range {g : Fˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g) (f : F → ℤ) :
    ∑ b ∈ Finset.univ.erase (0 : F), f b =
      ∑ k ∈ Finset.range (Fintype.card F - 1), f ((g ^ k : Fˣ) : F) := by
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hpos : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F); omega
  symm
  refine Finset.sum_bij (fun k _ => ((g ^ k : Fˣ) : F)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _
    simp
  · intro k1 h1 k2 h2 h
    have := Units.ext h
    have h1' := Finset.mem_range.1 h1
    have h2' := Finset.mem_range.1 h2
    exact pow_injOn_Iio_orderOf (by simpa [hord] using h1') (by simpa [hord] using h2') this
  · intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.1 hb).1
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 b hb0))
    refine ⟨(n % (orderOf g : ℤ)).toNat, ?_, ?_⟩
    · rw [Finset.mem_range, ← hord]
      have h1 : 0 ≤ n % (orderOf g : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (hord ▸ hpos).ne')
      have h2 : n % (orderOf g : ℤ) < orderOf g :=
        Int.emod_lt_of_pos _ (by exact_mod_cast (hord ▸ hpos))
      omega
    · have h1 : 0 ≤ n % (orderOf g : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (hord ▸ hpos).ne')
      have : g ^ (n % (orderOf g : ℤ)).toNat = Units.mk0 b hb0 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h1, zpow_mod_orderOf, hn]
      simp [this]

/-- Let `F` be finite of characteristic `≠ 2, 3` with `q = #F ≡ 1 mod 3` and `S(1)² = 4q`, where
`S(b) = ∑_x χ(x³ + b)`. Then for every `t` with `t² = q`, at least `(q - 1)/3` values `b ≠ 0` have
`traceFrob (shortW 0 b) = t`. -/
theorem card_core (hF : ringChar F ≠ 2) (hF3 : ringChar F ≠ 3) (h3 : Fintype.card F % 3 = 1)
    (hS1 : charSumB (1 : F) ^ 2 = 4 * (Fintype.card F : ℤ))
    (t : ℤ) (ht : t ^ 2 = Fintype.card F) :
    ((Fintype.card F : ℚ) - 1) / 3 ≤ #{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  set q : ℤ := (Fintype.card F : ℤ) with hq
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hq1 := Fintype.one_lt_card (α := F)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card F - 1 = 6 * n := ⟨(Fintype.card F - 1) / 6, by
    omega⟩
  have hnpos : 0 < n := by omega
  let Fk : ℕ → ℤ := fun k => charSumB ((g ^ k : Fˣ) : F)
  have hg0 : ((g : Fˣ) : F) ≠ 0 := g.ne_zero
  have hχg : quadraticChar F ((g : Fˣ) : F) = -1 := by
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
    have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
    have hχa := quadraticChar_neg_one_iff_not_isSquare.2 ha
    obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.range (Fintype.card F - 1), ((g ^ k : Fˣ) : F) = a := by
      by_contra hcon
      push Not at hcon
      have := sum_erase_eq_sum_range hg (fun b => if b = a then (1 : ℤ) else 0)
      have h1 : ∑ b ∈ Finset.univ.erase (0 : F), (if b = a then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_ite_eq']; simp [ha0]
      rw [h1] at this
      have h2 : ∑ k ∈ Finset.range (Fintype.card F - 1),
          (if ((g ^ k : Fˣ) : F) = a then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [ite_eq_right (hcon k hk)]
      omega
    rw [← hk, Units.val_pow_eq_pow_val, map_pow] at hχa
    rcases quadraticChar_dichotomy hg0 with h | h
    · rw [h] at hχa; simp at hχa
    · exact h
  have hχk : ∀ k : ℕ, quadraticChar F ((g ^ k : Fˣ) : F) = (-1) ^ k := by
    intro k; rw [Units.val_pow_eq_pow_val, map_pow, hχg]
  have hFk3 : ∀ k, Fk (k + 3) = - Fk k := by
    intro k
    change charSumB ((g ^ (k + 3) : Fˣ) : F) = - charSumB ((g ^ k : Fˣ) : F)
    have : ((g ^ (k + 3) : Fˣ) : F) = ((g : Fˣ) : F) ^ 3 * ((g ^ k : Fˣ) : F) := by
      rw [pow_add, Units.val_mul, mul_comm, Units.val_pow_eq_pow_val]
    rw [this, charSumB_cube_mul hg0, hχg]; ring
  have hFk6 : ∀ k, Fk (k + 6) = Fk k := by
    intro k; rw [show k + 6 = (k + 3) + 3 by ring, hFk3, hFk3, neg_neg]
  have hmom := sum_charSumB_sq hF h3 (F := F)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), charSumB_zero hF,
    sum_erase_eq_sum_range hg (fun b => charSumB b ^ 2), ← hq] at hmom
  have hmom' : ∑ k ∈ Finset.range (6 * n), Fk k ^ 2 = 2 * q * (q - 1) := by
    rw [← hn]; simpa [Fk] using hmom
  rw [sum_range_six_mul_periodic (fun k => Fk k ^ 2) (fun k => by simp only [hFk6])] at hmom'
  have hlin := sum_chi_mul_charSumB hF (F := F)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, zero_mul, zero_add,
    sum_erase_eq_sum_range hg (fun b => quadraticChar F b * charSumB b)] at hlin
  have hlin' : ∑ k ∈ Finset.range (6 * n), (-1 : ℤ) ^ k * Fk k = 0 := by
    rw [← hn]
    exact (Finset.sum_congr rfl fun k _ => (by rw [hχk] :
      (-1 : ℤ) ^ k * Fk k =
        quadraticChar F ((g ^ k : Fˣ) : F) * charSumB ((g ^ k : Fˣ) : F))).trans hlin
  rw [sum_range_six_mul_periodic (fun k => (-1 : ℤ) ^ k * Fk k) (fun k => by
    simp only [hFk6, pow_add]; ring)] at hlin'
  have v3 : Fk 3 = - Fk 0 := hFk3 0
  have v4 : Fk 4 = - Fk 1 := hFk3 1
  have v5 : Fk 5 = - Fk 2 := hFk3 2
  have hs : Fk 0 ^ 2 = 4 * q := by simpa [Fk] using hS1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, v3, v4, v5] at hmom' hlin'
  have hqn : q - 1 = 6 * n := by omega
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hm2 : Fk 0 ^ 2 + Fk 1 ^ 2 + Fk 2 ^ 2 = 6 * q := by
    have : (n : ℤ) * (2 * (Fk 0 ^ 2 + Fk 1 ^ 2 + Fk 2 ^ 2 - 6 * q)) = 0 := by
      rw [hqn] at hmom'; linear_combination hmom'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hn0
    · linarith
  have hl2 : Fk 0 - Fk 1 + Fk 2 = 0 := by
    have : (n : ℤ) * (2 * (Fk 0 - Fk 1 + Fk 2)) = 0 := by
      push_cast at hlin'; linear_combination hlin'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hn0
    · linarith
  have hx : 2 * Fk 1 = Fk 0 := by
    have : (2 * Fk 1 - Fk 0) ^ 2 = 0 := by
      have hy : Fk 2 = Fk 1 - Fk 0 := by linarith
      rw [hy] at hm2
      nlinarith
    have := (pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)).1 this
    linarith
  have hF1 : Fk 1 = t ∨ Fk 1 = -t := by
    have h0 : (2 * Fk 1) ^ 2 = 4 * q := by rw [hx]; exact hs
    have h4 : 4 * ((Fk 1 - t) * (Fk 1 + t)) = 0 := by linear_combination h0 - 4 * ht
    have : (Fk 1 - t) * (Fk 1 + t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hF2 : Fk 2 = - Fk 1 := by linarith
  have hset : (Finset.univ.filter fun b : F => b ≠ 0 ∧ traceFrob (shortW 0 b) = t) =
      (Finset.univ.erase (0 : F)).filter (fun b => charSumB b = -t) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨hb, h⟩
      rw [traceFrob_shortW_zero_b_eq hF hF3 hb] at h
      exact ⟨hb, by linarith⟩
    · rintro ⟨hb, h⟩
      rw [traceFrob_shortW_zero_b_eq hF hF3 hb]
      exact ⟨hb, by linarith⟩
  set ind : ℕ → ℤ := fun k => if Fk k = -t then 1 else 0 with hind
  have hcount : (#{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} : ℤ) =
      n * ∑ c ∈ Finset.range 6, ind c := by
    rw [hset, Finset.natCast_card_filter,
      sum_erase_eq_sum_range hg (fun b => if charSumB b = -t then (1 : ℤ) else 0),
      show Fintype.card F - 1 = 6 * n from hn]
    exact sum_range_six_mul_periodic ind (fun k => by simp only [hind, hFk6]) n
  have hnn : ∀ c, 0 ≤ ind c := fun c => by simp only [hind]; split_ifs <;> norm_num
  have hsum : 2 ≤ ∑ c ∈ Finset.range 6, ind c := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have a0 := hnn 0; have a1 := hnn 1; have a2 := hnn 2; have a3 := hnn 3; have a4 := hnn 4
    have a5 := hnn 5
    rcases hF1 with h | h
    · have e2 : ind 2 = 1 := by simp only [hind]; rw [ite_eq_left (by rw [hF2, h])]
      have e4 : ind 4 = 1 := by simp only [hind]; rw [ite_eq_left (by rw [v4, h])]
      linarith
    · have e1 : ind 1 = 1 := by simp only [hind]; rw [ite_eq_left h]
      have e5 : ind 5 = 1 := by simp only [hind]; rw [ite_eq_left (by rw [v5, hF2, h]; ring)]
      linarith
  have key : (2 : ℤ) * n ≤ #{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} := by
    rw [hcount]
    calc (2 : ℤ) * n = n * 2 := by ring
      _ ≤ n * ∑ c ∈ Finset.range 6, ind c :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
  have key' : (2 : ℚ) * n ≤ #{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} := by exact_mod_cast key
  have hcardq : (Fintype.card F : ℚ) - 1 = 6 * n := by
    have : ((Fintype.card F - 1 : ℕ) : ℚ) = 6 * n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega)] at this; simpa using this
  linarith

end RamanujanPetersson
