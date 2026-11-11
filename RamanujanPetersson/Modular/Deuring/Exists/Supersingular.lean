module

public import RamanujanPetersson.Modular.Deuring.Exists.SS.Even
public import RamanujanPetersson.Modular.Deuring.Exists.SS.Odd

/-!
# Lower bounds for the supersingular traces `t = 0` and `t² = q`

For `q = pⁿ`, `p ≥ 5`, the bound `(q - 1)/2 · hurwitzP p (4q - t²) ≤ traceCount F_q t` holds for
`t = 0` and for `t² = q` (which forces `n` even). For `n` odd and `t = 0` it comes from the curves
whose endomorphism rings are the orders of `ℚ(√-p)` containing `√-p`; for `n` even, from the curves
with `j = 1728` and `j = 0` and their quartic and sextic twists.

## Main results

* `even_of_sq_eq_pow`: `t² = pⁿ` forces `n` even.
* `traceCount_zero_ge`: the lower bound for `t = 0`.
* `traceCount_ge_of_sq_eq`: the lower bound for `t² = q`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- For a prime `p`, `t² = pⁿ` forces `n` even. -/
theorem even_of_sq_eq_pow (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (t : ℤ) (ht : t ^ 2 = (p : ℤ) ^ n) :
    Even n := by
  have hN : t.natAbs ^ 2 = p ^ n := by
    have := congrArg Int.natAbs ht
    rwa [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at this
  have ht0 : t.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hN
    exact pow_ne_zero n hp.out.ne_zero hN.symm
  have h := congrArg (padicValNat p) hN
  rw [padicValNat.pow, padicValNat.prime_pow] at h
  exact ⟨padicValNat p t.natAbs, by omega⟩

/-- For a prime `p ≥ 5` and `n ≥ 1`,
`(pⁿ - 1)/2 · hurwitzP p (4pⁿ) ≤ traceCount (GaloisField p n) 0`. -/
theorem traceCount_zero_ge (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n) ≤ (traceCount (GaloisField p n) 0 : ℚ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · rw [← two_mul]
    exact traceCount_zero_ge_even p hp5 m (by omega)
  · exact traceCount_zero_ge_odd p hp5 n hodd

/-- For a prime `p ≥ 5`, `n ≥ 1` and `t² = pⁿ`,
`(pⁿ - 1)/2 · hurwitzP p (4pⁿ - t²) ≤ traceCount (GaloisField p n) t`. -/
theorem traceCount_ge_of_sq_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (ht : t ^ 2 = (p : ℤ) ^ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) ≤
      (traceCount (GaloisField p n) t : ℚ) := by
  obtain ⟨m, rfl⟩ := even_of_sq_eq_pow p n t ht
  rw [← two_mul] at ht ⊢
  exact traceCount_ge_of_sq_eq_even p hp5 m (by omega) t ht

end RamanujanPetersson
