module

public import RamanujanPetersson.Nebentypus.ParityDeuring

/-!
# The comparison of the signed class numbers with the curve counts

For `N ≥ 5` divisible by `5` or `7` and a prime `p ∤ N`, the sum
`∑_{|t| ≤ 2pⁿ} symTrace w t pⁿ · ellNParity N w p n t` differs from
`2 · ellSumLevel (GaloisField p n) N h / ((pⁿ - 1) p³ⁿ)`, where `h t = symTrace w t pⁿ`, by at most
`C (n + 1)^d · ramanujanRadius p (w + 2) ^ n`, for every `n ≥ 1` and every `w`, even or odd.

## Main results

* `sum_symTrace_ellNParity`: the comparison above.
* `sum_symTr_ellNParity`: the same comparison, written with `symTr (w + 2) pⁿ`.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open RamanujanPeterssonGeneral

/-- For `N ≥ 5` divisible by `5` or `7` and a prime `p ∤ N`, there are `C` and `d` such that for
every `n ≥ 1`, with `q = pⁿ` and `h t = symTrace w t q`,
`‖∑_{|t| ≤ 2q} h(t) · ellNParity N w p n t - 2 · ellSumLevel (GaloisField p n) N h / ((q - 1) q³)‖`
is at most `C (n + 1)^d · ramanujanRadius p (w + 2) ^ n`. -/
theorem sum_symTrace_ellNParity (N : ℕ) [NeZero N] (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N) (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((ellSumLevel (GaloisField p n) N (fun t => symTrace w t (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))‖ ≤
        C * (n + 1) ^ d * ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  classical
  have hN3 : 3 ≤ N := by omega
  obtain ⟨C₁, h1⟩ := exists_ord_part_le_parity N hN3 w p hpN
  obtain ⟨C₂, h2⟩ := exists_ss_class_le_parity N hN3 w p hpN
  obtain ⟨C₃, h3⟩ := exists_ss_curve_le_parity N w p hpN
  refine ⟨|C₁| + |C₂| + |C₃|, 0, fun n hn => ?_⟩
  set g : ℤ → ℤ := fun t => symTrace w t (p ^ n) with hg
  have hsplit1 := Finset.sum_filter_add_sum_filter_not (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n))
    (fun t => (p : ℤ) ∣ t) (fun t => (g t : ℂ) * (ellNParity N w p n t : ℂ))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((univ : Finset (Fin 5 → GaloisField p n)).filter (fun a => (weierstrassOfCoeffs a).Δ ≠ 0))
    (fun a => (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a))
    (fun a => g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hell : ellSumLevel (GaloisField p n) N g = ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)).filter
      (fun a => (weierstrassOfCoeffs a).Δ ≠ 0),
      g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) := rfl
  have hdec : (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((ellSumLevel (GaloisField p n) N (fun t => symTrace w t (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))) =
      (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)) +
      (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)) -
      2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ) := by
    rw [← hsplit1, hell, ← hsplit2]
    push_cast
    ring
  rw [hdec]
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hK : ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) ≤ ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    have e : ramanujanRadius p ((w : ℤ) + 2) ^ n = ((p : ℝ) ^ n) ^ (((w : ℝ) + 1) / 2) := by
      unfold ramanujanRadius
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]
      push_cast
      ring_nf
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hK0 : 0 ≤ ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by positivity
  calc _ ≤ ‖(∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))‖ + ‖(∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ))‖ +
      ‖2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ C₁ * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) + C₂ * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) +
        C₃ * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
        gcongr
        · exact h1 n hn
        · exact h2 n hn
        · exact h3 n hn
    _ ≤ (|C₁| + |C₂| + |C₃|) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
        have := le_abs_self C₁; have := le_abs_self C₂; have := le_abs_self C₃
        nlinarith
    _ ≤ (|C₁| + |C₂| + |C₃|) * ramanujanRadius p ((w : ℤ) + 2) ^ n :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by simp


/-- For `N ≥ 5` divisible by `5` or `7` and a prime `p ∤ N`, there are `C` and `d` such that for
every `n ≥ 1`, with `q = pⁿ` and `h = symTr (w + 2) q`,
`‖∑_{|t| ≤ 2q} h(t) · ellNParity N w p n t - 2 · ellSumLevel (GaloisField p n) N h / ((q - 1) q³)‖`
is at most `C (n + 1)^d · ramanujanRadius p (w + 2) ^ n`. -/
theorem sum_symTr_ellNParity
    (N : ℕ) [NeZero N] (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N)
    (w p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) *
            ellNParity N w p n t
        - 2 * ((ellSumLevel (GaloisField p n) N
            (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
              (variableChangeCard (p ^ n) : ℂ))‖ ≤
        C * (n + 1) ^ d *
          ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  obtain ⟨C, d, h⟩ := sum_symTrace_ellNParity N hN hN0 w p hpN
  refine ⟨C, d, fun n hn => ?_⟩
  have hfun :
      symTr ((w : ℤ) + 2) (p ^ n) =
        fun t => symTrace w t (p ^ n) := by
    funext t
    exact symTr_add_two_eq_symTrace w (p ^ n) t
  rw [hfun]
  exact h n hn

end RamanujanPeterssonNebentypus
