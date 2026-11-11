module

public import RamanujanPetersson.Modular.Basic
public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.XiA
public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Divisors

/-!
# The Kronecker–Hurwitz class number relation

`∑_{t ∈ ℤ} H(4N - t²) = ∑_{d ∣ N} max(d, N/d)` for `N ≥ 1` (with `H(0) = -1/12`).

Elementary proofs: Popa–Zagier, *A combinatorial refinement of the Kronecker–Hurwitz class number
relation* (arXiv:1604.02822), or the classical one counting `SL₂(ℤ)`-classes of integer matrices of
determinant `N` (Hurwitz; Zagier, appendix to Lang's *Introduction to modular forms*). It is the
weight-2 case of the Eichler–Selberg trace formula (`S₂(SL₂ℤ) = 0`).

## Main results

* `sum_hurwitz_eq`: `∑_{|t| ≤ 2N} H(4N - t²) = ∑_{d ∣ N} max(d, N/d)` for `N ≥ 1`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- The Kronecker–Hurwitz class number relation: for `N ≥ 1`,
`∑_{|t| ≤ 2N} H(4N - t²) = ∑_{d ∣ N} max(d, N/d)`, with `H(0) = -1/12`. -/
theorem sum_hurwitz_eq (N : ℕ) (hN : 1 ≤ N) :
    ∑ t ∈ Icc (-(2 * N : ℤ)) (2 * N), hurwitz (4 * N - t ^ 2) =
      ∑ d ∈ N.divisors, (max d (N / d) : ℚ) := by
  have hN0 : N ≠ 0 := by omega
  have hL : ∑ t ∈ Icc (-(2 * N : ℤ)) (2 * N), hurwitz (4 * N - t ^ 2) =
      ∑ z ∈ KH.Xi N, hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 +
        (-1 / 12) *
          ((((Icc (-(2 * N : ℤ)) (2 * N)).filter (fun t : ℤ => t * t = 4 * N)).card : ℕ) : ℚ) := by
    rw [← KH.sum_Xi N]
    simp only [KH.hurwitz_eq, sum_add_distrib]
    congr 1
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  rw [hL, KH.sum_Xi_split, ← mul_sum, KH.XiP_sum hN, KH.A_sum hN, KH.sq_count hN0]
  have h2 := KH.two_Fg_sum hN0
  rw [← mul_sum] at h2
  have h3 : ∑ d ∈ N.divisors, (max d (N / d) : ℚ) =
      ∑ g ∈ KH.Dv N, ((max g ((N : ℤ) / g) : ℤ) : ℚ) := by
    unfold KH.Dv
    rw [sum_image (fun a _ b _ h => by exact_mod_cast h)]
    refine sum_congr rfl (fun d hd => ?_)
    have hd' := Nat.dvd_of_mem_divisors hd
    have hdpos : (0 : ℤ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    rw [Int.cast_max, Int.cast_natCast,
      Int.cast_div (Int.natCast_dvd_natCast.2 hd') (by exact_mod_cast hdpos.ne'),
      Int.cast_natCast, Int.cast_natCast]
  rw [h3]
  push_cast at h2 ⊢
  linarith

end RamanujanPetersson
