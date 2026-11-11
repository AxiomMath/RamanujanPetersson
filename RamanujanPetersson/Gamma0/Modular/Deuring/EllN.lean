module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.Parts

/-!
# Level-`N` Hurwitz class numbers count elliptic curves with a point of order `N`

Let `N ≥ 5` be divisible by `5` or `7`, `q = pⁿ` with `p ∤ N` prime, `w` even, and
`h(t) = symTr (w + 2) q t` (the weight-`w` symmetric-power trace `h_w(t, q)`). Then

`∑_{|t| ≤ 2q} h(t) · ellN N p n t = 2 · ellSumLevel 𝔽_q N h / ((q - 1) q³) + O(q^((w+1)/2))`.

Here `ellSumLevel 𝔽_q N h` sums `h(a_W) · #{P ∈ W(𝔽_q) : ord P = N}` over all Weierstrass equations
`W` with `Δ ≠ 0`. The `(q - 1) q³` changes of variables act on the pairs `(W, P)` with stabilisers
`Aut(E, P) = 1` (`N ≥ 5`), so the quotient counts the isomorphism classes of pairs `(E, P)` over
`𝔽_q` with `P` of exact order `N`, each weighted by `h(a_E)`. Every prime `p ∤ N` is allowed,
including `p = 2, 3`.

## Main results

* `sum_symTr_ellN`: the estimate above, with error at most
  `C (n + 1)^d ramanujanRadius p (w + 2) ^ n`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset CongruenceSubgroup

/-- For `N ≥ 5` divisible by `5` or `7`, even `w` and a prime `p ∤ N`, there are `C` and `d` such
that for every `n ≥ 1`, with `q = pⁿ` and `h = symTr (w + 2) q`,
`‖∑_{|t| ≤ 2q} h(t) · ellN N p n t - 2 · ellSumLevel (GaloisField p n) N h / ((q - 1) q³)‖`
is at most `C (n + 1)^d · ramanujanRadius p (w + 2) ^ n`. -/
theorem sum_symTr_ellN (N : ℕ) [NeZero N] (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N) (w : ℕ)
    (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((ellSumLevel (GaloisField p n) N (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))‖ ≤
        C * (n + 1) ^ d * ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  classical
  have hN3 : 3 ≤ N := by omega
  obtain ⟨C₁, h1⟩ := exists_ord_part_le N hN3 w hw p hpN
  obtain ⟨C₂, h2⟩ := exists_ss_class_le N w p hpN
  obtain ⟨C₃, h3⟩ := exists_ss_curve_le N w p hpN
  refine ⟨|C₁| + |C₂| + |C₃|, 0, fun n hn => ?_⟩
  set g : ℤ → ℤ := symTr ((w : ℤ) + 2) (p ^ n) with hg
  have hsplit1 := Finset.sum_filter_add_sum_filter_not (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n))
    (fun t => (p : ℤ) ∣ t) (fun t => (g t : ℂ) * (ellN N p n t : ℂ))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((univ : Finset (Fin 5 → GaloisField p n)).filter (fun a => (weierstrassOfCoeffs a).Δ ≠ 0))
    (fun a => (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a))
    (fun a => g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hell : ellSumLevel (GaloisField p n) N g = ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)).filter
      (fun a => (weierstrassOfCoeffs a).Δ ≠ 0),
      g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) := rfl
  have hdec : (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((ellSumLevel (GaloisField p n) N (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))) =
      (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)) +
      (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)) -
      2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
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
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))‖ + ‖(∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ))‖ +
      ‖2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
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

end RamanujanPeterssonGeneral
