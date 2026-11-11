module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Sums

/-!
# Kronecker–Hurwitz relation: the divisor sum

For `N ≠ 0`, the map `g ↦ N / g` is an involution of the set `Dv N` of positive divisors of `N`,
and `∑_{g ∣ N} 2 Fg g (N / g) = ∑_{g ∣ N} max(g, N / g) + (1/6) · #{g ∣ N : g² = N}`.

## Main results

* `KH.two_Fg_sum`: `∑_{g ∈ Dv N} 2 Fg g (N / g)` equals
  `∑_{g ∈ Dv N} max(g, N / g) + (1/6) · #{g ∈ Dv N : g² = N}`.
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset

/-- For `N ≠ 0`, `g ∈ Dv N` implies `N / g ∈ Dv N`. -/
theorem Dv_inv {N : ℕ} (hN : N ≠ 0) {g : ℤ} (hg : g ∈ Dv N) : (N : ℤ) / g ∈ Dv N := by
  obtain ⟨h1, h2⟩ := (mem_Dv hN).1 hg
  have hmul : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' h2
  refine (mem_Dv hN).2 ⟨?_, ⟨g, by rw [mul_comm]; exact hmul.symm⟩⟩
  have : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  by_contra hc
  nlinarith

/-- For `N ≠ 0` and `g ∈ Dv N`, `N / (N / g) = g`. -/
theorem Dv_inv_inv {N : ℕ} (hN : N ≠ 0) {g : ℤ} (hg : g ∈ Dv N) : (N : ℤ) / ((N : ℤ) / g) = g := by
  obtain ⟨h1, h2⟩ := (mem_Dv hN).1 hg
  have hmul : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' h2
  have hpos : 0 < (N : ℤ) / g := ((mem_Dv hN).1 (Dv_inv hN hg)).1
  exact Int.ediv_eq_of_eq_mul_left (by omega) hmul.symm

/-- For `N ≠ 0`, `∑_{g ∈ Dv N} 2 Fg g (N / g)` equals
`∑_{g ∈ Dv N} max(g, N / g) + (1/6) · #{g ∈ Dv N : g² = N}`. -/
theorem two_Fg_sum {N : ℕ} (hN : N ≠ 0) :
    ∑ g ∈ Dv N, 2 * Fg g ((N : ℤ) / g) =
      ∑ g ∈ Dv N, (max g ((N : ℤ) / g) : ℤ) +
        (1 / 6 : ℚ) * (((Dv N).filter (fun g : ℤ => g * g = (N : ℤ))).card : ℚ) := by
  have hpt : ∀ g ∈ Dv N, 2 * Fg g ((N : ℤ) / g) =
      ((max g ((N : ℤ) / g) : ℤ) : ℚ) + ((if g < (N : ℤ) / g then (((N : ℤ) / g : ℤ) : ℚ) else 0) -
        (if (N : ℤ) / g < g then ((g : ℤ) : ℚ) else 0)) + (if g * g = N then 1 / 6 else 0) := by
    intro g hg
    obtain ⟨h1, h2⟩ := (mem_Dv hN).1 hg
    have hmul : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' h2
    have hm : 0 < (N : ℤ) / g := ((mem_Dv hN).1 (Dv_inv hN hg)).1
    generalize (N : ℤ) / g = m at hmul hm ⊢
    unfold Fg
    rcases lt_trichotomy g m with h | h | h
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega),
        ite_eq_right (by intro hh; nlinarith), max_eq_right h.le]
      ring
    · subst h
      simp only [lt_irrefl, ite_false, ite_true, hmul, max_self]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
        ite_eq_right (by intro hh; nlinarith), max_eq_left h.le]
      ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_sub_distrib]
  have hinv : ∑ g ∈ Dv N, (if (N : ℤ) / g < g then ((g : ℤ) : ℚ) else 0) =
      ∑ g ∈ Dv N, (if g < (N : ℤ) / g then (((N : ℤ) / g : ℤ) : ℚ) else 0) := by
    refine sum_nbij' (fun g => (N : ℤ) / g) (fun g => (N : ℤ) / g)
      (fun g hg => Dv_inv hN hg) (fun g hg => Dv_inv hN hg)
      (fun g hg => Dv_inv_inv hN hg) (fun g hg => Dv_inv_inv hN hg) (fun g hg => ?_)
    rw [Dv_inv_inv hN hg]
  rw [hinv, sub_self, add_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  push_cast
  ring

end RamanujanPetersson.KH
