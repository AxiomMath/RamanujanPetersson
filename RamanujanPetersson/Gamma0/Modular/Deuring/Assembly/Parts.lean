module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.Count
public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.HNsSum
public import RamanujanPetersson.EllipticCurve.SymTrace
public import RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.PartsAux
public import RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.LevelBound
public import RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.ClassSide

/-!
# The ordinary and supersingular parts of the main estimate

Let `q = pⁿ`, `V = (q - 1) q³`, `w` even and `g = symTr (w + 2) q`, so that
`|g(t)| ≤ (w + 1) q^(w/2)` for `t² ≤ 4q` (`abs_symTrace_le`) and `g` is even in `t`
(`symTrace_neg_of_even`). The class-number side `∑_t g(t) ellN N p n t` and the curve side
`(2/V) ∑_W g(a_W) levelPointCount W N` are compared separately over the traces prime to `p` and
over those divisible by `p`.

* For `p ∤ t` and `D = 4q - t² > 0`,
  `ellN N p n t = ½ ∑_f H'(D/f²) (fixPlus N (ordMat t q f) + fixPlus N (ordMat (-t) q f))`. Since
  `g` and `D` are unchanged under `t ↦ -t`, the class-number side is
  `∑_{p ∤ t} g(t) ∑_f H'(D/f²) fixPlus N (ordMat t q f)`, while the curve side is
  `(2/V) ∑_{p ∤ t} ∑_f g(t) fixPlus N (ordMat t q f) ellCount t f`. Since `fixPlus ≤ N²`, the
  squeeze `exists_sum_ellCount_sub_le` bounds their difference by `2 (w + 1) q^(w/2) N² C`.
* For `p ∣ t`, the class-number side is at most `(w + 1) q^(w/2) C` (`exists_sum_abs_ellN_ss_le`),
  and the curve side at most `2 (w + 1) q^(w/2) N² C`, since there are at most `C V` such equations
  (`exists_card_ss_le`), each with at most `N²` points of order `N` (`levelPointCount_le`).

## Main results

* `exists_ord_part_le`: over `p ∤ t`, the two sides differ by `O(q^(w/2))`.
* `exists_ss_class_le`: over `p ∣ t`, the class-number side is `O(q^(w/2))`.
* `exists_ss_curve_le`: over `p ∣ a_W`, the curve side is `O(q^(w/2))`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- For `N ≥ 3`, even `w` and a prime `p ∤ N`, there is `C` such that for every `n ≥ 1` the
difference between `∑_{|t| ≤ 2pⁿ, p ∤ t} symTr (w + 2) pⁿ t * ellN N p n t` and `2 / V` times the
sum of `symTr (w + 2) pⁿ a_W * levelPointCount W N` over the `a ∈ F_{pⁿ}⁵` with `Δ ≠ 0` and
`p ∤ a_W` has norm at most `C (pⁿ) ^ (w / 2)`; here `W` is the curve of `a`, `a_W = traceFrob W`
and `V = variableChangeCard (p ^ n)`. -/
theorem exists_ord_part_le (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_sum_ellCount_sub_le p
  refine ⟨2 * ((w : ℝ) + 1) * (N : ℝ) ^ 2 * C₁, fun n hn => ?_⟩
  set B : ℝ := ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) with hBdef
  have hB : 0 ≤ B := by positivity
  set Tp : Finset ℤ := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t) with hTp
  set Fs : ℤ → Finset ℕ := fun t => (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
    (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) with hFs
  set g : ℤ → ℤ := symTr ((w : ℤ) + 2) (p ^ n) with hg
  set V : ℕ := variableChangeCard (p ^ n) with hVdef
  have hV : (0 : ℝ) < V := by
    have h2 : 2 ≤ p ^ n := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    rw [hVdef]; unfold variableChangeCard
    have : 0 < (p ^ n - 1) * (p ^ n) ^ 3 := Nat.mul_pos (by omega) (by positivity)
    exact_mod_cast this
  have hgneg : ∀ t, g (-t) = g t := by
    intro t
    simp only [hg, symTr]
    exact symTrace_neg_of_even _ (by simpa using hw) _ _
  have hX : ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
        g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) =
      ∑ t ∈ Tp, ∑ f ∈ Fs t, g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ) *
        (ellCount (GaloisField p n) t f : ℤ) := sum_ord_eq_sum_ellCount p n hn N hpN g
  have hP : ∑ t ∈ Tp, (g t : ℚ) * ellN N p n t =
      ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
        (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) := by
    have h1 : ∀ t ∈ Tp, (g t : ℚ) * ellN N p n t = (1 / 2) *
        (∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
        ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
      intro t ht
      simp only [hTp, mem_filter] at ht
      have key : (g t : ℚ) * ellN N p n t = (1 / 2) * ∑ f ∈ Fs t,
          ((g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
            (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
          (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
        rw [ellN_eq_half_sum N hN p n t ht.2, mul_left_comm (g t : ℚ),
          Finset.mul_sum (a := (g t : ℚ))]
        congr 1
        refine Finset.sum_congr rfl fun f _ => ?_
        ring
      rw [key, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h2 : ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ) =
        ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) := by
      refine Finset.sum_nbij' (fun t => -t) (fun t => -t) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        simp only [hTp, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun h => ht.2 ?_⟩
        simpa using (dvd_neg.mp h)
      · intro t ht
        simp only [hTp, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun h => ht.2 ?_⟩
        simpa using (dvd_neg.mp h)
      · intro t _; simp
      · intro t _; simp
      · intro t _
        simp only [hFs, neg_sq, hgneg]
    rw [h2]; ring
  have hR : (∑ t ∈ Tp, (g t : ℚ) * ellN N p n t) - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℚ) / (V : ℚ) =
      -2 * ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) *
        ((ellCount (GaloisField p n) t f : ℚ) / (V : ℚ) -
          hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) / 2) := by
    rw [hP, hX]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun f _ => ?_
    ring
  have hcx : (∑ t ∈ Tp, (g t : ℂ) * (ellN N p n t : ℂ)) -
      2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) / (V : ℂ) =
      (((∑ t ∈ Tp, (g t : ℚ) * ellN N p n t) - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℚ) / (V : ℚ) : ℚ) : ℂ) := by
    push_cast; rfl
  show ‖(∑ t ∈ Tp, (g t : ℂ) * (ellN N p n t : ℂ)) - _‖ ≤ _
  rw [hcx, Complex.norm_ratCast, hR]
  push_cast
  set S : ℝ := ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℝ) * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℝ) *
        ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) with hS
  have hmem : ∀ t ∈ Tp, ∀ f ∈ Fs t, ¬ (p : ℤ) ∣ t ∧ 0 < 4 * (p : ℤ) ^ n - t ^ 2 ∧ 1 ≤ f ∧
      ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 := by
    intro t ht f hf
    simp only [hTp, hFs, mem_filter, mem_Icc] at ht hf
    exact ⟨ht.2, by omega, hf.1.1, hf.2⟩
  have hxnn : ∀ t ∈ Tp, ∀ f ∈ Fs t, 0 ≤ (ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
      (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2 := by
    intro t ht f hf
    obtain ⟨h1, h2, h3, h4⟩ := hmem t ht f hf
    exact ellCount_div_sub_nonneg p n hn t h1 f h3 h4 h2
  have hS : |S| ≤ B * (N : ℝ) ^ 2 * C₁ := by
    have h1 : |S| ≤ ∑ t ∈ Tp, ∑ f ∈ Fs t, B * (N : ℝ) ^ 2 *
        ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun t ht => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun f hf => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hmem t ht f hf
      have hx := hxnn t ht f hf
      have hg : |(g t : ℝ)| ≤ B := abs_symTr_le w p n t (by omega)
      have hfp : (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast fixPlus_le N _
      rw [abs_mul, abs_mul, abs_of_nonneg hx,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ))))]
      have := mul_le_mul hg hfp (Nat.cast_nonneg _) hB
      exact mul_le_mul_of_nonneg_right this hx
    refine h1.trans ?_
    simp only [← Finset.mul_sum]
    have h2 := hC₁ n hn
    have h3 : ∑ t ∈ Tp, ∑ f ∈ Fs t, ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) ≤ C₁ := h2
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  calc |-2 * S| = 2 * |S| := by rw [abs_mul]; norm_num
    _ ≤ 2 * (B * (N : ℝ) ^ 2 * C₁) := by linarith
    _ = _ := by rw [hBdef]; ring

/-- For a prime `p ∤ N`, there is `C` with
`‖∑_{|t| ≤ 2pⁿ, p ∣ t} symTr (w + 2) pⁿ t * ellN N p n t‖ ≤ C (pⁿ) ^ (w / 2)` for every `n ≥ 1`. -/
theorem exists_ss_class_le (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  obtain ⟨C₀, hC₀⟩ := exists_sum_abs_ellN_ss_le N p hpN
  refine ⟨((w : ℝ) + 1) * C₀, fun n hn => ?_⟩
  have hB : 0 ≤ ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by positivity
  calc _ ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          ‖(symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) * |(ellN N p n t : ℝ)| := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul, Complex.norm_intCast, Complex.norm_ratCast]
        by_cases h : 4 * (p : ℤ) ^ n ≤ t ^ 2
        · rw [ellN_eq_zero_of_le N p n t h]; simp
        · exact mul_le_mul_of_nonneg_right (abs_symTr_le w p n t (by omega)) (abs_nonneg _)
    _ = ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) *
          ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t, |(ellN N p n t : ℝ)| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) * C₀ :=
        mul_le_mul_of_nonneg_left (hC₀ n hn) hB
    _ = _ := by ring

/-- For a prime `p ∤ N`, there is `C` such that for every `n ≥ 1`, `2 / V` times the sum of
`symTr (w + 2) pⁿ a_W * levelPointCount W N` over the `a ∈ F_{pⁿ}⁵` with `Δ ≠ 0` and `p ∣ a_W` has
norm at most `C (pⁿ) ^ (w / 2)`; here `W` is the curve of `a`, `a_W = traceFrob W` and
`V = variableChangeCard (p ^ n)`. -/
theorem exists_ss_curve_le (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_card_ss_le p
  refine ⟨2 * ((w : ℝ) + 1) * (N : ℝ) ^ 2 * C₁, fun n hn => ?_⟩
  set B : ℝ := ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) with hBdef
  have hB : 0 ≤ B := by positivity
  have hV : (0 : ℝ) < variableChangeCard (p ^ n) := by
    have h2 : 2 ≤ p ^ n := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    unfold variableChangeCard
    have : 0 < (p ^ n - 1) * (p ^ n) ^ 3 := Nat.mul_pos (by omega) (by positivity)
    exact_mod_cast this
  set SS : Finset (Fin 5 → GaloisField p n) := (univ : Finset (Fin 5 → GaloisField p n)).filter
    (fun a => (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)) with hSS
  have hterm : ∀ a ∈ SS, |((symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℝ)| ≤ B * (N : ℝ) ^ 2 := by
    intro a ha
    simp only [hSS, mem_filter, mem_univ, true_and] at ha
    haveI : (weierstrassOfCoeffs a).IsElliptic := ⟨isUnit_iff_ne_zero.mpr ha.1⟩
    have h1 := abs_symTr_le w p n _ (traceFrob_sq_le p n a ha.1 hn)
    have h2 : (levelPointCount (weierstrassOfCoeffs a) N : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast levelPointCount_le p N hpN (weierstrassOfCoeffs a)
    push_cast
    rw [abs_mul]
    refine mul_le_mul h1 ?_ (abs_nonneg _) hB
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact h2
  have hsum : |((∑ a ∈ SS, symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℝ)| ≤ (#SS : ℝ) * (B * (N : ℝ) ^ 2) := by
    push_cast
    calc _ ≤ ∑ a ∈ SS, |((symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) : ℝ) *
        (levelPointCount (weierstrassOfCoeffs a) N : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ SS, B * (N : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun a ha => ?_
        have := hterm a ha
        push_cast at this
        exact this
      _ = _ := by simp
  have hnorm : ‖2 * ((∑ a ∈ SS, symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) / (variableChangeCard (p ^ n) : ℂ)‖ =
      2 * |((∑ a ∈ SS, symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℝ)| / variableChangeCard (p ^ n) := by
    rw [norm_div, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
    simp
  have hc := hC₁ n hn
  have hcard : (#SS : ℝ) / variableChangeCard (p ^ n) ≤ C₁ := by
    rw [div_le_iff₀ hV]; exact hc
  show ‖2 * ((∑ a ∈ SS, symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) / (variableChangeCard (p ^ n) : ℂ)‖ ≤ _
  rw [hnorm]
  have hN2 : 0 ≤ 2 * (B * (N : ℝ) ^ 2) := by positivity
  calc _ ≤ 2 * ((#SS : ℝ) * (B * (N : ℝ) ^ 2)) / variableChangeCard (p ^ n) := by
        gcongr
    _ = 2 * (B * (N : ℝ) ^ 2) * ((#SS : ℝ) / variableChangeCard (p ^ n)) := by ring
    _ ≤ 2 * (B * (N : ℝ) ^ 2) * C₁ := mul_le_mul_of_nonneg_left hcard hN2
    _ = _ := by rw [hBdef]; ring

end RamanujanPeterssonGeneral
