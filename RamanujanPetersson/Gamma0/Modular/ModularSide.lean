module

public import RamanujanPetersson.Gamma0.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeModule
public import RamanujanPetersson.Gamma0.Modular.Deuring.EllN

/-!
# The modular side at level `N`

For `N ≥ 5` divisible by `5` or `7`, a prime `p ∤ N`, even `k ≥ 2` and `q = pⁿ`: there is a
finite-dimensional Hecke module `V` with commuting operators `Tp = T_p` and `D = ⟨p⟩`, receiving
every `T_p`-eigenform of `S_k(Γ₀(N))` as a joint eigenvector, such that
`tr(T_{pⁿ} - p^(k-1) ⟨p⟩ T_{pⁿ⁻²} | V)` equals `-2 ∑_{(E,P)/F_q} h_{k-2}(a_E, q) + 2 [k = 2] q` up
to `O((n+1)^d q^((k-1)/2))` (Ihara; Kaplan–Petrow, arXiv:1510.03980, for `Γ₁(N)`). The sum is over
the isomorphism classes of elliptic curves `E/F_q` with a point `P` of exact order `N`, written as
`ellSumLevel / ((q - 1) q³)`; the factor `2` comes from `V ≅ S_k ⊕ S̄_k`, a space of cuspidal
modular symbols.

## Main results

* `modular_side`: the Hecke module `V` and the trace estimate.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open CongruenceSubgroup RamanujanPetersson

/-- For `N ≥ 5` divisible by `5` or `7`, even `k ≥ 2` and a prime `p ∤ N`, there are a
finite-dimensional complex vector space `V` and commuting operators `Tp`, `D` on it such that every
nonzero `f ∈ S_k(Γ₀(N))` with `IsHeckeEigenformAt f p c` gives a nonzero `v` with `Tp v = c • v`
and `D v = v`, and, for some `C` and `d` and all `n ≥ 1`, the norm of
`tr(heckeSeq Tp D p k n) + 2 ellSumLevel (GaloisField p n) N (symTr k pⁿ) / variableChangeCard pⁿ`
minus `2 ∑_{x ∈ bigMain p k} xⁿ` is at most `C (n + 1)^d ramanujanRadius p k ^ n`. -/
theorem modular_side (N : ℕ) (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N) (k : ℤ) (hk : 2 ≤ k) (hke : Even k)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (Tp D : V →ₗ[ℂ] V), Commute Tp D ∧
      (∀ (f : CuspForm (Gamma0 N) k) (c : ℂ), f ≠ 0 → IsHeckeEigenformAt f p c →
        ∃ v : V, v ≠ 0 ∧ Tp v = c • v ∧ D v = v) ∧
      ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
        ‖LinearMap.trace ℂ V (heckeSeq Tp D p k n)
          + 2 * ((ellSumLevel (GaloisField p n) N (symTr k (p ^ n)) : ℂ) /
              (variableChangeCard (p ^ n) : ℂ))
          - 2 * ((bigMain p k).map (· ^ n)).sum‖ ≤ C * (n + 1) ^ d * ramanujanRadius p k ^ n := by
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, k = (w : ℤ) + 2 := ⟨(k - 2).toNat, by omega⟩
  have hw : Even w := by
    have : Even (w : ℤ) := by simpa using hke
    exact_mod_cast this
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨V, i1, i2, i3, Tp, D, hc, he, C₁, d₁, h₁⟩ := exists_heckeModule N hN w hw p hpN
  obtain ⟨C₂, d₂, h₂⟩ := sum_symTr_ellN N hN hN0 w hw p hpN
  refine ⟨V, i1, i2, i3, Tp, D, hc, he, |C₁| + |C₂|, max d₁ d₂, fun n hn => ?_⟩
  have hR : 0 ≤ ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    unfold ramanujanRadius
    positivity
  have hx : (1 : ℝ) ≤ n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have e1 : (n + 1 : ℝ) ^ d₁ ≤ (n + 1) ^ (max d₁ d₂) := pow_le_pow_right₀ hx (le_max_left _ _)
  have e2 : (n + 1 : ℝ) ^ d₂ ≤ (n + 1) ^ (max d₁ d₂) := pow_le_pow_right₀ hx (le_max_right _ _)
  have a1 := h₁ n hn
  have a2 := h₂ n hn
  have hid : LinearMap.trace ℂ V (heckeSeq Tp D p ((w : ℤ) + 2) n)
      + 2 * ((ellSumLevel (GaloisField p n) N (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
          (variableChangeCard (p ^ n) : ℂ))
      - 2 * ((bigMain p ((w : ℤ) + 2)).map (· ^ n)).sum =
      (LinearMap.trace ℂ V (heckeSeq Tp D p ((w : ℤ) + 2) n)
        + ∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
            (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((bigMain p ((w : ℤ) + 2)).map (· ^ n)).sum) -
      (∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((ellSumLevel (GaloisField p n) N (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))) := by ring
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  have b1 : C₁ * (n + 1) ^ d₁ * ramanujanRadius p ((w : ℤ) + 2) ^ n ≤
      |C₁| * (n + 1) ^ (max d₁ d₂) * ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    gcongr
    exact le_abs_self _
  have b2 : C₂ * (n + 1) ^ d₂ * ramanujanRadius p ((w : ℤ) + 2) ^ n ≤
      |C₂| * (n + 1) ^ (max d₁ d₂) * ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    gcongr
    exact le_abs_self _
  nlinarith

end RamanujanPeterssonGeneral
