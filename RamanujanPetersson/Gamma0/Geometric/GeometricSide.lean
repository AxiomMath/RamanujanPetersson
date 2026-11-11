module

public import RamanujanPetersson.Gamma0.Defs
public import RamanujanPetersson.Gamma0.Geometric.Core
public import RamanujanPetersson.Gamma0.Geometric.Count

/-!
# The geometric side at level `N`

For `N ≥ 5` with `5 ∣ N` or `7 ∣ N`, a prime `p ∤ N` (including `p = 2, 3`), an even weight `k ≥ 2`
and `q = pⁿ`, the sum over the pairs `(E, P)` of a Weierstrass equation over `F_q` and a point of
exact order `N`, normalised by the number `(q - 1) q³` of variable changes, satisfies

  `∑_{(E,P)/F_q} h_{k-2}(a_E, q) = ∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ + O((n + 1)^d q^((k-1)/2))`,

where `|γ| ≤ p^((k-1)/2)` for `γ ∈ M` (the weights of `H¹_c`, by Weil II) and `L` contains
`bigMain p k` (in weight `2`, `p` is a Frobenius eigenvalue on `H²_c`). The multisets come from the
étale cohomology with compact supports of `(Sym^{k-2} ρ₂ ⊗ det^{-(k-2)/2}) ⊗ π` on the base `U` of
the Tate family `five` or `seven`, where `ρ₂` is the rank-two representation attached to the family
and `π` the permutation representation of `π₁(U)` on the fibre of the level cover
(`exists_multisets_family`).

## Main results

* `geometric_side`: the estimate above, for `ellSumLevel` and the symmetric-power trace `symTr`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- For `N ≥ 5` with `5 ∣ N` or `7 ∣ N`, an even `k ≥ 2` and a prime `p ∤ N`, there are multisets
`L, M` of complex numbers with `‖γ‖ ≤ ramanujanRadius p k` for `γ ∈ M` and `bigMain p k ≤ L`, and
constants `C`, `d`, such that for every `n ≥ 1` the quotient of
`ellSumLevel (GaloisField p n) N (symTr k (p ^ n))` by `variableChangeCard (p ^ n)` differs from
`∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ` by at most `C (n + 1) ^ d (ramanujanRadius p k) ^ n`. -/
theorem geometric_side (N : ℕ) (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N) (k : ℤ) (hk : 2 ≤ k) (hke : Even k)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ L M : Multiset ℂ, (∀ γ ∈ M, ‖γ‖ ≤ ramanujanRadius p k) ∧ bigMain p k ≤ L ∧
      ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
        ‖(ellSumLevel (GaloisField p n) N (symTr k (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)
          - ((L.map (· ^ n)).sum - (M.map (· ^ n)).sum)‖ ≤
          C * (n + 1) ^ d * ramanujanRadius p k ^ n := by
  obtain ⟨F, hF, hNF⟩ : ∃ F : TateFamily p, (F = five ∨ F = seven) ∧ F.N₀ ∣ N := by
    rcases hN0 with h | h
    · exact ⟨five, Or.inl rfl, by exact h⟩
    · exact ⟨seven, Or.inr rfl, by exact h⟩
  haveI : Fact (F.disc ≠ 0) := ⟨TateFamily.disc_ne_zero hF⟩
  obtain ⟨L, M, hM, hL, h⟩ := exists_multisets_family F hF N hNF hpN k hk hke
  refine ⟨L, M, hM, hL, 0, 0, fun n hn => ?_⟩
  have hq : (variableChangeCard (p ^ n) : ℂ) ≠ 0 := by
    have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    have : 0 < variableChangeCard (p ^ n) := by
      unfold variableChangeCard
      exact Nat.mul_pos (Nat.sub_pos_of_lt h1) (by positivity)
    exact_mod_cast this.ne'
  rw [ellSumLevel_eq_sum_levelCount F hF N hNF _ n hn, ← h n hn, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_left₀ _ hq, sub_self, norm_zero]
  simp

end RamanujanPeterssonGeneral
