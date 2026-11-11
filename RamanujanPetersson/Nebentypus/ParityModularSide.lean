module

public import RamanujanPetersson.Nebentypus.ParityHeckeModule
public import RamanujanPetersson.Nebentypus.ParityNonEllBound
public import RamanujanPetersson.Nebentypus.ParityDeuringAssembly

/-!
# The modular side of the comparison, for every `w`

For `N ≥ 5` divisible by `5` or `7` and a prime `p ∤ N`, there are a finite-dimensional complex
vector space `V` and commuting operators `Tp`, `D` on `V` such that every nonzero cusp form of
weight `w + 2` with nebentypus `χ`, `χ(-1) = (-1)^w`, that is a `T_p`-eigenform with eigenvalue `c`
gives a common eigenvector `v ≠ 0` with `Tp v = χ(p)⁻¹ c v` and `D v = χ(p)⁻¹ v`, and such that for
every `n ≥ 1`, with `q = pⁿ` and `E = ellSumLevel (GaloisField p n) N (symTr (w + 2) q)`,
`tr (heckeSeq Tp D p (w + 2) n) + 2 E / ((q - 1) q³)` differs from `2 ∑_{γ ∈ bigMain p (w + 2)} γⁿ`
by at most `C (n + 1)^d ramanujanRadius p (w + 2) ^ n`.

## Main results

* `modular_side_parity`: the statement above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open CongruenceSubgroup RamanujanPetersson
open RamanujanPeterssonGeneral

/-- For `N ≥ 5` divisible by `5` or `7` and a prime `p ∤ N`, there are a finite-dimensional complex
vector space `V`, commuting `Tp`, `D` on `V`, and `C ≥ 0`, `d` such that: for every Dirichlet
character `χ` mod `N` with `χ (-1) = centralScalar w`, every nonzero cusp form of weight `w + 2`
and nebentypus `χ` that is a `T_p`-eigenform with eigenvalue `c` gives `v ≠ 0` with
`Tp v = (χ p)⁻¹ c • v` and `D v = (χ p)⁻¹ • v`; and for every `n ≥ 1`, with `q = pⁿ` and
`E = ellSumLevel (GaloisField p n) N (symTr (w + 2) q)`,
`‖tr (heckeSeq Tp D p (w + 2) n) + 2 E / ((q - 1) q³) - 2 ∑_{γ ∈ bigMain p (w + 2)} γⁿ‖` is at most
`C (n + 1)^d ramanujanRadius p (w + 2) ^ n`. -/
theorem modular_side_parity
    (N : ℕ) [NeZero N]
    (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N)
    (w : ℕ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (V : Type) (_ : AddCommGroup V)
      (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (Tp D : V →ₗ[ℂ] V),
      Commute Tp D ∧
      (∀ (χ : DirichletCharacter ℂ N),
        χ (-1) = centralScalar w →
        ∀ (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
          (c : ℂ),
          f.toCuspForm ≠ 0 →
          IsHeckeEigenformAtχ f p c →
          ∃ v : V, v ≠ 0 ∧
            Tp v = ((χ p)⁻¹ * c) • v ∧
            D v = (χ p)⁻¹ • v) ∧
      ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        ‖LinearMap.trace ℂ V
              (heckeSeq Tp D p ((w : ℤ) + 2) n) +
            2 * ((ellSumLevel (GaloisField p n) N
              (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
                (variableChangeCard (p ^ n) : ℂ)) -
            2 * ((bigMain p ((w : ℤ) + 2)).map
              (· ^ n)).sum‖ ≤
          C * (n + 1) ^ d *
            ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  obtain ⟨V, i1, i2, i3, Tp, D, hc, he, htrace⟩ :=
    exists_heckeModule_parity_raw N hN w p hpN
  obtain ⟨C₁, d₁, h₁⟩ :=
    bdryComboParity_bound N hN w p hpN
  obtain ⟨C₂, d₂, h₂⟩ :=
    sum_symTr_ellNParity N hN hN0 w p hpN
  refine
    ⟨V, i1, i2, i3, Tp, D, hc, he,
      |C₁| + |C₂|, max d₁ d₂,
      add_nonneg (abs_nonneg _) (abs_nonneg _),
      fun n hn => ?_⟩
  let E : ℂ :=
    (ellSumLevel (GaloisField p n) N
      (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
        (variableChangeCard (p ^ n) : ℂ)
  let S : ℂ :=
    ∑ t ∈ Finset.Icc
        (-(2 * p ^ n : ℤ)) (2 * p ^ n),
      (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) *
        ellNParity N w p n t
  have hmain :
      2 * ((bigMain p ((w : ℤ) + 2)).map
          (· ^ n)).sum =
        if w = 0 then 2 * (p : ℂ) ^ n else 0 := by
    by_cases hw : w = 0
    · subst w
      simp [bigMain]
    · have hk : ((w : ℤ) + 2) ≠ 2 := by omega
      simp [bigMain, hw, hk]
  have hid :
      LinearMap.trace ℂ V
            (heckeSeq Tp D p ((w : ℤ) + 2) n) +
          2 * E -
          2 * ((bigMain p ((w : ℤ) + 2)).map
            (· ^ n)).sum =
        (bdryComboParity N w p n -
          (if w = 0 then 2 * (p : ℂ) ^ n else 0)) -
          (S - 2 * E) := by
    rw [htrace n hn, hmain]
    ring
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  have b1 := h₁ n hn
  have b2 := h₂ n hn
  change ‖bdryComboParity N w p n -
      (if w = 0 then 2 * (p : ℂ) ^ n else 0)‖ +
      ‖S - 2 * E‖ ≤ _
  have hR :
      0 ≤ ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    unfold ramanujanRadius
    positivity
  have hx : (1 : ℝ) ≤ n + 1 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have e1 :
      (n + 1 : ℝ) ^ d₁ ≤
        (n + 1) ^ (max d₁ d₂) :=
    pow_le_pow_right₀ hx (le_max_left _ _)
  have e2 :
      (n + 1 : ℝ) ^ d₂ ≤
        (n + 1) ^ (max d₁ d₂) :=
    pow_le_pow_right₀ hx (le_max_right _ _)
  have q1 :
      0 ≤ (n + 1 : ℝ) ^ d₁ *
        ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    positivity
  have q2 :
      0 ≤ (n + 1 : ℝ) ^ d₂ *
        ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    positivity
  have b1' :
      C₁ * (n + 1) ^ d₁ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n ≤
        |C₁| * (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    calc
      _ = C₁ * ((n + 1 : ℝ) ^ d₁ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) := by ring
      _ ≤ |C₁| * ((n + 1 : ℝ) ^ d₁ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) q1
      _ ≤ |C₁| * ((n + 1 : ℝ) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right e1 hR) (abs_nonneg _)
      _ = _ := by ring
  have b2' :
      C₂ * (n + 1) ^ d₂ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n ≤
        |C₂| * (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    calc
      _ = C₂ * ((n + 1 : ℝ) ^ d₂ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) := by ring
      _ ≤ |C₂| * ((n + 1 : ℝ) ^ d₂ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) q2
      _ ≤ |C₂| * ((n + 1 : ℝ) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right e2 hR) (abs_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ C₁ * (n + 1) ^ d₁ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n +
        C₂ * (n + 1) ^ d₂ *
          ramanujanRadius p ((w : ℤ) + 2) ^ n :=
      add_le_add b1 b2
    _ ≤ |C₁| * (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n +
        |C₂| * (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n :=
      add_le_add b1' b2'
    _ = (|C₁| + |C₂|) *
          (n + 1) ^ (max d₁ d₂) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n := by
      ring

end RamanujanPeterssonNebentypus
