module

public import RamanujanPetersson.Nebentypus.ParityGeometricSide
public import RamanujanPetersson.Nebentypus.ParityDeuring
public import RamanujanPetersson.Gamma0.Geometric.Count

/-!
# The weighted curve count as a difference of power sums, in every degree

Let `N` be divisible by `5` or `7` and `p ∤ N` a prime. For every `w`, there are multisets `L` and
`M` of complex numbers, with `L ≥ bigMain p (w + 2)` (that is, `p ∈ L` when `w = 0`) and every
element of `M` of norm at most `ramanujanRadius p (w + 2) = p^((w+1)/2)`, such that for every
`n ≥ 1` the count `ellSumLevel (GaloisField p n) N (symTr (w + 2) pⁿ)`, divided by the order
`(pⁿ - 1) p³ⁿ` of the group of variable changes, is `∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ`.

## Main results

* `geometric_side_parity`: the identity above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson
open RamanujanPeterssonGeneral

/-- For `N` divisible by `5` or `7` and a prime `p ∤ N`, there are multisets `L` and `M` with
`‖γ‖ ≤ ramanujanRadius p (w + 2)` for `γ ∈ M`, `bigMain p (w + 2) ≤ L`, and
`ellSumLevel (GaloisField p n) N (symTr (w + 2) pⁿ) / variableChangeCard pⁿ` equal to
`∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ` for every `n ≥ 1`. -/
theorem geometric_side_parity
    (N : ℕ) [NeZero N]
    (hN0 : 5 ∣ N ∨ 7 ∣ N)
    (w : ℕ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ L M : Multiset ℂ,
      (∀ γ ∈ M,
        ‖γ‖ ≤ ramanujanRadius p ((w : ℤ) + 2)) ∧
      bigMain p ((w : ℤ) + 2) ≤ L ∧
      ∀ n : ℕ, 1 ≤ n →
        (ellSumLevel (GaloisField p n) N
            (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ) =
          (L.map (· ^ n)).sum -
            (M.map (· ^ n)).sum := by
  obtain ⟨F, hF, hNF⟩ :
      ∃ F : TateFamily p,
        (F = five ∨ F = seven) ∧ F.N₀ ∣ N := by
    rcases hN0 with h | h
    · exact ⟨five, Or.inl rfl, h⟩
    · exact ⟨seven, Or.inr rfl, h⟩
  haveI : Fact (F.disc ≠ 0) :=
    ⟨TateFamily.disc_ne_zero hF⟩
  obtain ⟨L, M, hM, hL, hpow⟩ :=
    exists_multisets_parityFamily
      F hF N hNF hpN w
  refine ⟨L, M, hM, hL, fun n hn => ?_⟩
  have hq :
      (variableChangeCard (p ^ n) : ℂ) ≠ 0 := by
    have h1 : 1 < p ^ n :=
      Nat.one_lt_pow (by omega)
        (Fact.out : p.Prime).one_lt
    have hc : 0 < variableChangeCard (p ^ n) := by
      unfold variableChangeCard
      exact Nat.mul_pos
        (Nat.sub_pos_of_lt h1) (by positivity)
    exact_mod_cast hc.ne'
  rw [ellSumLevel_eq_sum_levelCount
      F hF N hNF _ n hn]
  push_cast
  simp_rw [symTr_add_two_eq_symTrace, Nat.cast_pow]
  rw [← hpow n hn, mul_div_cancel_left₀ _ hq]

end RamanujanPeterssonNebentypus
