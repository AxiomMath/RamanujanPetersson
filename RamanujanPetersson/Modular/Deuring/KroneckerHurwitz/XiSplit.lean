module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Xi

/-!
# Kronecker–Hurwitz relation: folding the negative middle coefficients

The map `(t, (a, b, c)) ↦ (t, (a, -b, c))` is a bijection from the elements of `Xi N` with `b < 0`
onto the elements of `XiP N` with `0 < b < a < c`. The sum of `hurwitzWeight a b c` over `Xi N`
equals the sum of `2 * wt b a c` over `XiP N`.

## Main definitions

* `KH.XiP`: the elements of `Xi N` with `b ≥ 0`.

## Main results

* `KH.sum_Xi_split`: `∑_{Xi N} hurwitzWeight a b c = ∑_{XiP N} 2 * wt b a c`.
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset

/-- The elements `(t, (a, b, c))` of `Xi N` with `b ≥ 0`. -/
def XiP (N : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) := (Xi N).filter (fun z => 0 ≤ z.2.2.1)

/-- `(t, (a, b, c)) ∈ Xi N` iff `t ∈ [-2N, 2N]`, `(a, b, c) ∈ BIG N` and `Pred N t (a, b, c)`. -/
theorem mem_Xi {N : ℕ} {z : ℤ × ℤ × ℤ × ℤ} :
    z ∈ Xi N ↔ z.1 ∈ Icc (-(2 * N : ℤ)) (2 * N) ∧ z.2 ∈ BIG N ∧ Pred N z.1 z.2 := by
  simp [Xi, mem_filter, mem_product, and_assoc]

/-- If `(t, (a, b, c)) ∈ Xi N` and `b < 0`, then `(t, (a, -b, c)) ∈ XiP N` and `0 < -b < a < c`. -/
theorem neg_mem {N : ℕ} {t a b c : ℤ} (hz : (t, (a, b, c)) ∈ Xi N) (hb : b < 0) :
    (t, (a, -b, c)) ∈ XiP N ∧ (0 < -b ∧ -b < a ∧ a < c) := by
  obtain ⟨h1, h2, hr, he⟩ := mem_Xi.1 hz
  simp only [BIG, mem_product, mem_Icc] at h1 h2
  simp only at h1 h2 hr he
  obtain ⟨ha, hab, hac, himp⟩ := hr
  have habs : |b| = -b := abs_of_neg hb
  rw [habs] at hab himp
  have hne1 : -b ≠ a := fun h => by have := himp (Or.inl h); omega
  have hne2 : a ≠ c := fun h => by have := himp (Or.inr h); omega
  have hlt1 : -b < a := lt_of_le_of_ne hab hne1
  have hlt2 : a < c := lt_of_le_of_ne hac hne2
  refine ⟨?_, by omega, hlt1, hlt2⟩
  simp only [XiP, mem_filter, mem_Xi, BIG, mem_product, mem_Icc, Pred, IsReducedForm]
  refine ⟨⟨h1, ⟨⟨h2.1.1, h2.1.2⟩, ⟨by omega, by omega⟩, h2.2.2⟩, ⟨ha, ?_, hac, ?_⟩, ?_⟩, by omega⟩
  · rw [abs_of_pos (by omega)]; omega
  · intro h; omega
  · simpa [sq] using he

/-- If `(t, (a, b, c)) ∈ XiP N` and `0 < b < a < c`, then `(t, (a, -b, c)) ∈ Xi N` and `-b < 0`. -/
theorem neg_mem' {N : ℕ} {t a b c : ℤ} (hz : (t, (a, b, c)) ∈ XiP N)
    (hb : 0 < b ∧ b < a ∧ a < c) : (t, (a, -b, c)) ∈ Xi N ∧ -b < 0 := by
  obtain ⟨hz, _⟩ := mem_filter.1 hz
  obtain ⟨h1, h2, hr, he⟩ := mem_Xi.1 hz
  simp only [BIG, mem_product, mem_Icc] at h1 h2
  simp only at h1 h2 hr he
  obtain ⟨ha, hab, hac, himp⟩ := hr
  refine ⟨?_, by omega⟩
  simp only [mem_Xi, BIG, mem_product, mem_Icc, Pred, IsReducedForm]
  refine ⟨h1, ⟨⟨h2.1.1, h2.1.2⟩, ⟨by omega, by omega⟩, h2.2.2⟩, ⟨ha, ?_, hac, ?_⟩, ?_⟩
  · rw [abs_of_neg (by omega)]; omega
  · intro h
    rcases h with h | h
    · rw [abs_of_neg (by omega)] at h; omega
    · omega
  · simpa [sq] using he

/-- `∑_{(t, (a, b, c)) ∈ Xi N} hurwitzWeight a b c = ∑_{(t, (a, b, c)) ∈ XiP N} 2 * wt b a c`. -/
theorem sum_Xi_split (N : ℕ) :
    ∑ z ∈ Xi N, hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 =
      ∑ z ∈ XiP N, 2 * wt z.2.2.1 z.2.1 z.2.2.2 := by
  have hsplit := sum_filter_add_sum_filter_not (Xi N) (fun z => 0 ≤ z.2.2.1)
    (fun z => hurwitzWeight z.2.1 z.2.2.1 z.2.2.2)
  rw [← hsplit]
  have hneg : ∑ z ∈ (Xi N).filter (fun z => ¬ 0 ≤ z.2.2.1),
      hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 =
      ∑ z ∈ XiP N, (if 0 < z.2.2.1 ∧ z.2.2.1 < z.2.1 ∧ z.2.1 < z.2.2.2 then (1 : ℚ) else 0) := by
    have h1 : ∑ z ∈ (Xi N).filter (fun z => ¬ 0 ≤ z.2.2.1),
        hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 =
          (((Xi N).filter (fun z => ¬ 0 ≤ z.2.2.1)).card : ℚ) := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl (fun z hz => ?_)
      obtain ⟨hzX, hb⟩ := mem_filter.1 hz
      obtain ⟨_, _, hr, _⟩ := mem_Xi.1 hzX
      have := red_bounds hr
      simp only [hurwitzWeight]
      rw [ite_eq_right (by have := hr.2.2.2; omega), ite_eq_right (by omega)]
      simp
    rw [h1, sum_boole]
    congr 1
    refine card_nbij' (fun z => (z.1, (z.2.1, -z.2.2.1, z.2.2.2)))
      (fun z => (z.1, (z.2.1, -z.2.2.1, z.2.2.2))) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨t, a, b, c⟩ := z
      obtain ⟨hzX, hb⟩ := mem_filter.1 (mem_coe.1 hz)
      have := neg_mem hzX (by simpa using hb)
      simp only [mem_coe, mem_filter]
      exact ⟨this.1, this.2⟩
    · intro z hz
      obtain ⟨t, a, b, c⟩ := z
      obtain ⟨hzX, hb⟩ := mem_filter.1 (mem_coe.1 hz)
      have := neg_mem' hzX hb
      simp only [mem_coe, mem_filter]
      exact ⟨this.1, by simpa using this.2⟩
    · intro z _; obtain ⟨t, a, b, c⟩ := z; simp
    · intro z _; obtain ⟨t, a, b, c⟩ := z; simp
  have e : (Xi N).filter (fun z => 0 ≤ z.2.2.1) = XiP N := rfl
  rw [hneg, e, ← sum_add_distrib]
  refine sum_congr rfl (fun z hz => ?_)
  obtain ⟨hzX, hb⟩ := mem_filter.1 hz
  obtain ⟨_, _, hr, _⟩ := mem_Xi.1 hzX
  exact pw_weight hr hb

end RamanujanPetersson.KH
