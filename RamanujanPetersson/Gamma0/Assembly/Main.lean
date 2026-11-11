module

public import RamanujanPetersson.Gamma0.Analysis.PowerSumPoly
public import RamanujanPetersson.Gamma0.LinearAlgebra.HeckeSeqTrace
public import RamanujanPetersson.Gamma0.Reductions.EvenWeight
public import RamanujanPetersson.Gamma0.Reductions.LevelRaise
public import RamanujanPetersson.Gamma0.Modular.ModularSide
public import RamanujanPetersson.Gamma0.Geometric.GeometricSide

/-!
# The Ramanujan–Petersson bound on `Γ₀(N)`

Let `f ∈ S_k(Γ₀(N))`, `k ≥ 2`, have `a₁(f) = 1` and be an eigenform of `T_p` for every prime
`p ∤ N`. Then `‖a_p(f)‖ ≤ 2 p^((k-1)/2)` for every prime `p ∤ N`.

Let `r = ramanujanRadius p k`. At a level `N ≥ 5` with `5 ∣ N` or `7 ∣ N`, `modular_side` and
`geometric_side` combine to `tr (heckeSeq Tp D p k n) + 2 ∑_{γ ∈ L'} γⁿ = 2 ∑_{γ ∈ M} γⁿ + R n`
with `‖R n‖ ≤ C (n + 1)^d rⁿ` and every element of `M` of norm `≤ r`;
`exists_multiset_trace_heckeSeq` writes the trace as the power sum of a multiset containing `α`,
`β` with `α + β = a_p(f)` and `α β = p^(k-1)`, and `norm_le_of_powerSum_poly` gives `‖α‖, ‖β‖ ≤ r`.
A general level `N` is raised to `N ℓ` with `ℓ ∈ {5, 7}`, `ℓ ≠ p` (`exists_restrict`), and `k` is
even because `f ≠ 0` (`even_of_ne_zero`).

## Main results

* `norm_coeff_le_of_five_le`: the bound at a level `N ≥ 5` with `5 ∣ N` or `7 ∣ N`.
* `norm_coeff_le`: the bound at every level.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open CongruenceSubgroup RamanujanPetersson

/-- Let `N ≥ 5` with `5 ∣ N` or `7 ∣ N`, `k ≥ 2` even, and `p ∤ N` prime. If `f ∈ S_k(Γ₀(N))` has
`a₁(f) = 1` and `IsHeckeEigenformAt f p c`, then `‖a_p(f)‖ ≤ 2 p^((k-1)/2)`. -/
theorem norm_coeff_le_of_five_le (N : ℕ) (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N) (k : ℤ) (hk : 2 ≤ k) (hke : Even k)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) k) (h₁ : coeff f 1 = 1)
    (c : ℂ) (hc : IsHeckeEigenformAt f p c) :
    ‖coeff f p‖ ≤ 2 * ramanujanRadius p k := by
  have hcp : coeff f p = c := by
    have := hc 1
    simpa [h₁, Nat.Prime.one_lt (Fact.out : p.Prime) |>.ne', Nat.not_dvd_of_pos_of_lt] using this
  have hf0 : f ≠ 0 := ne_zero_of_coeff_one f h₁
  obtain ⟨V, _, _, _, Tp, D, hcomm, hV, C₁, d₁, hM⟩ := modular_side N hN hN0 k hk hke p hpN
  obtain ⟨v, hv, hTv, hDv⟩ := hV f c hf0 hc
  obtain ⟨L, M', hM', hL, C₂, d₂, hG⟩ := geometric_side N hN hN0 k hk hke p hpN
  obtain ⟨A, htr, α, β, hsum, -, hsub⟩ :=
    exists_multiset_trace_heckeSeq Tp D hcomm p k c v hv hTv hDv
  obtain ⟨L', rfl⟩ := Multiset.le_iff_exists_add.mp hL
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hr1 : 1 ≤ ramanujanRadius p k := by
    unfold ramanujanRadius
    apply Real.one_le_rpow (by linarith)
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hr0 : 0 ≤ ramanujanRadius p k := by linarith
  set r := ramanujanRadius p k with hr
  have key := norm_le_of_powerSum_poly (A + L' + L') (M' + M') (fun n =>
      LinearMap.trace ℂ V (heckeSeq Tp D p k n) + 2 * ((L'.map (· ^ n)).sum - (M'.map (· ^ n)).sum))
    ((|C₁| + 2 * |C₂|)) r (max d₁ d₂) hr0 (fun γ hγ => by
      rcases Multiset.mem_add.mp hγ with h | h <;> exact hM' γ h) ?_ ?_
  · have hα : ‖α‖ ≤ r := key α (by
      apply Multiset.mem_add.mpr; left; apply Multiset.mem_add.mpr; left
      exact Multiset.mem_of_le hsub (by simp))
    have hβ : ‖β‖ ≤ r := key β (by
      apply Multiset.mem_add.mpr; left; apply Multiset.mem_add.mpr; left
      exact Multiset.mem_of_le hsub (by simp))
    rw [hcp, ← hsum]
    calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
      _ ≤ 2 * r := by linarith
  · intro n hn
    have h1 := hM n hn
    have h2 := hG n hn
    have e : LinearMap.trace ℂ V (heckeSeq Tp D p k n) + 2 * ((L'.map (· ^ n)).sum - (M'.map (· ^ n)).sum)
        = (LinearMap.trace ℂ V (heckeSeq Tp D p k n)
          + 2 * ((ellSumLevel (GaloisField p n) N (symTr k (p ^ n)) : ℂ) /
              (variableChangeCard (p ^ n) : ℂ)) - 2 * ((bigMain p k).map (· ^ n)).sum)
        - 2 * ((ellSumLevel (GaloisField p n) N (symTr k (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)
          - (((bigMain p k + L').map (· ^ n)).sum - (M'.map (· ^ n)).sum)) := by
      simp only [Multiset.map_add, Multiset.sum_add]; ring
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
    have hn1 : (1 : ℝ) ≤ n + 1 := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hpw1 : ((n:ℝ) + 1) ^ d₁ ≤ ((n:ℝ) + 1) ^ (max d₁ d₂) := pow_le_pow_right₀ hn1 (le_max_left _ _)
    have hpw2 : ((n:ℝ) + 1) ^ d₂ ≤ ((n:ℝ) + 1) ^ (max d₁ d₂) := pow_le_pow_right₀ hn1 (le_max_right _ _)
    have q : 0 ≤ ((n:ℝ) + 1) ^ d₁ * r ^ n := by positivity
    have q2 : 0 ≤ ((n:ℝ) + 1) ^ d₂ * r ^ n := by positivity
    show ‖_‖ ≤ _
    rw [e]
    calc _ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ C₁ * (n + 1) ^ d₁ * r ^ n + 2 * (C₂ * (n + 1) ^ d₂ * r ^ n) := by
        refine add_le_add h1 ?_
        rw [norm_mul]; norm_num; simpa using h2
      _ ≤ (|C₁| + 2 * |C₂|) * (n + 1) ^ (max d₁ d₂) * r ^ n := by
        have a1 : C₁ * (n + 1) ^ d₁ * r ^ n ≤ |C₁| * (n + 1) ^ (max d₁ d₂) * r ^ n := by
          calc C₁ * (n + 1) ^ d₁ * r ^ n = C₁ * (((n:ℝ) + 1) ^ d₁ * r ^ n) := by ring
            _ ≤ |C₁| * (((n:ℝ) + 1) ^ d₁ * r ^ n) := mul_le_mul_of_nonneg_right (le_abs_self _) q
            _ ≤ |C₁| * (((n:ℝ) + 1) ^ (max d₁ d₂) * r ^ n) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpw1 hrn) (abs_nonneg _)
            _ = _ := by ring
        have a2 : C₂ * (n + 1) ^ d₂ * r ^ n ≤ |C₂| * (n + 1) ^ (max d₁ d₂) * r ^ n := by
          calc C₂ * (n + 1) ^ d₂ * r ^ n = C₂ * (((n:ℝ) + 1) ^ d₂ * r ^ n) := by ring
            _ ≤ |C₂| * (((n:ℝ) + 1) ^ d₂ * r ^ n) := mul_le_mul_of_nonneg_right (le_abs_self _) q2
            _ ≤ |C₂| * (((n:ℝ) + 1) ^ (max d₁ d₂) * r ^ n) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpw2 hrn) (abs_nonneg _)
            _ = _ := by ring
        nlinarith
  · intro n hn
    simp only [Multiset.map_add, Multiset.sum_add, htr n]
    ring

/-- The Ramanujan–Petersson bound on `Γ₀(N)`: if `f ∈ S_k(Γ₀(N))`, `k ≥ 2`, has `a₁(f) = 1` and is
an eigenform of `T_p` for every prime `p ∤ N`, then `‖a_p(f)‖ ≤ 2 p^((k-1)/2)` for every prime
`p ∤ N`. -/
theorem norm_coeff_le (N : ℕ) [NeZero N] (k : ℤ) (hk : 2 ≤ k)
    (f : CuspForm (Gamma0 N) k) (h₁ : coeff f 1 = 1)
    (heigen : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ c : ℂ, IsHeckeEigenformAt f p c) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖coeff f p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  intro p hp hpN
  haveI : Fact p.Prime := ⟨hp⟩
  have hf0 : f ≠ 0 := ne_zero_of_coeff_one f h₁
  have hke : Even k := even_of_ne_zero f hf0
  obtain ⟨ℓ, hℓ5, hℓp, hℓprime, hℓ57⟩ : ∃ ℓ : ℕ, 5 ≤ ℓ ∧ ℓ ≠ p ∧ ℓ.Prime ∧ (ℓ = 5 ∨ ℓ = 7) := by
    by_cases h5 : p = 5
    · exact ⟨7, by norm_num, by omega, by decide, Or.inr rfl⟩
    · exact ⟨5, le_rfl, fun h => h5 h.symm, Nat.prime_five, Or.inl rfl⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  haveI : NeZero (N * ℓ) := ⟨by have := hℓprime.pos; positivity⟩
  obtain ⟨g, hg⟩ := exists_restrict (M := N * ℓ) (Dvd.intro _ rfl) f
  have hpℓ : ¬ p ∣ ℓ := fun h =>
    hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓprime).mp h).symm
  have hpN' : ¬ p ∣ N * ℓ := fun h => by
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hpN h
    · exact hpℓ h
  have h5 : 5 ≤ N * ℓ := by nlinarith
  obtain ⟨c, hc⟩ := heigen p hp hpN
  have hg1 : coeff g 1 = 1 := by rw [hg]; exact h₁
  have hgc : IsHeckeEigenformAt g p c := by
    intro n
    simp only [hg]
    exact hc n
  have := norm_coeff_le_of_five_le (N * ℓ) h5
    (by rcases hℓ57 with rfl | rfl <;> simp) k hk hke p hpN' g hg1 c hgc
  rw [hg] at this
  exact this

end RamanujanPeterssonGeneral
