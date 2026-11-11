module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.Decomp
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Lower
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Singular
public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.SSBound
public import RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.IccSum

/-!
# The squeeze between point counts and class numbers

Let `q = pⁿ`, `V = (q - 1) q³` (`variableChangeCard`) and, for a trace `t`, `D = 4q - t²`. For
`p ∤ t` and `f² ∣ D`, each difference `ellCount t f / V - H'(D/f²)/2` is nonnegative. Their sum
over these pairs `(t, f)` is `#{equations with p ∤ t} / V - ∑_{p ∤ t} H(D)/2`; since there are at
most `q⁵ - q⁴` nonsingular Weierstrass equations and `∑_t hurwitzP p (4q - t²) = 2q`
(Kronecker–Hurwitz with Ihara's correction), it is at most `½ ∑_{p ∣ t} hurwitzP p (4q - t²)`,
which is bounded independently of `n`. Likewise the number of nonsingular equations with `p ∣ t` is
at most a constant times `V`.

## Main results

* `ellCount_div_sub_nonneg`: `ellCount t f / V - H'(D/f²)/2 ≥ 0` for `p ∤ t`.
* `exists_sum_ellCount_sub_le`: the sum of these differences over `p ∤ t` and `f² ∣ D` is bounded
  independently of `n`.
* `exists_card_ss_le`: the number of nonsingular Weierstrass equations over `F_q` with trace
  divisible by `p` is at most `C V`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

private lemma dvd_sq_of_dvd_D (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (h : (p : ℤ) ∣ 4 * (p : ℤ) ^ n - t ^ 2) : (p : ℤ) ∣ t := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
  have h2 : (p : ℤ) ∣ t ^ 2 := by
    have := dvd_sub h1 h
    simpa using this
  exact hp.dvd_of_dvd_pow h2

private lemma D_ne_zero (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) : 4 * (p : ℤ) ^ n - t ^ 2 ≠ 0 := by
  intro h
  exact ht (dvd_sq_of_dvd_D p n hn t (by rw [h]; exact dvd_zero _))

private lemma hurwitzP_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) : hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) = hurwitz (4 * (p : ℤ) ^ n - t ^ 2) := by
  unfold hurwitzP
  rw [ite_eq_right, sub_zero]
  intro h
  exact ht (dvd_sq_of_dvd_D p n hn t (dvd_trans (dvd_pow_self _ (by norm_num)) h))

private lemma inner_sum (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) :
    ∑ f ∈ (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
        (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2),
        hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) =
      hurwitz (4 * (p : ℤ) ^ n - t ^ 2) := by
  have h0 := D_ne_zero p n hn t ht
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have e1 : (4 * (p : ℤ) ^ n - t ^ 2).toNat = 0 := by omega
    rw [e1]
    simp only [Finset.Icc_eq_empty_of_lt (show 0 < 1 by norm_num), Finset.filter_empty,
      Finset.sum_empty]
    unfold hurwitz
    rw [ite_eq_right h0, Finset.Icc_eq_empty_of_lt (show 4 * (p : ℤ) ^ n - t ^ 2 < 1 by omega)]
    simp
  · rw [hurwitz_eq_sum_prim _ hpos]
    exact (sum_Icc_int_eq_nat (4 * (p : ℤ) ^ n - t ^ 2) (fun f => f ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / f ^ 2))).symm

private lemma key_identity (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          ((ellCount (GaloisField p n) t f : ℝ) / variableChangeCard (p ^ n) -
            (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) =
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) /
          variableChangeCard (p ^ n) - (p : ℝ) ^ n +
        (1 / 2) * ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ) := by
  classical
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  have hE : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          (ellCount (GaloisField p n) t f : ℝ) =
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) := by
    rw [card_ord_eq_sum_ellCount p n hn]; push_cast; rfl
  have hH : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) =
      ((∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitz (4 * (p : ℤ) ^ n - t ^ 2) : ℚ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [mem_filter] at ht
    rw [← inner_sum p n hn t ht.2]
    push_cast
    rfl
  have h7 := sum_hurwitzP_all p Fact.out n hn
  rw [← Finset.sum_filter_add_sum_filter_not (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n))
    (fun t => (p : ℤ) ∣ t)] at h7
  have h8 : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) = ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitz (4 * (p : ℤ) ^ n - t ^ 2) :=
    Finset.sum_congr rfl fun t ht => hurwitzP_eq p n hn t (Finset.mem_filter.mp ht).2
  rw [h8] at h7
  rw [hE, hH]
  have h9 : ((∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitz (4 * (p : ℤ) ^ n - t ^ 2) : ℚ) : ℝ) =
      2 * (p : ℝ) ^ n - ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ) := by
    have : (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        hurwitz (4 * (p : ℤ) ^ n - t ^ 2) : ℚ) =
        2 * (p : ℚ) ^ n - ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) := by linarith
    rw [this]; push_cast; ring
  rw [h9]; ring

private lemma card_total (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} +
    #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)}
      ≤ variableChangeCard (p ^ n) * p ^ n := by
  classical
  have hc : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]
  have h1 := card_singular_ge (GaloisField p n)
  have h2 : #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ = 0} +
      #{a : Fin 5 → GaloisField p n | ¬ (weierstrassOfCoeffs a).Δ = 0} = (p ^ n) ^ 5 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp [Fintype.card_fun, hc]
  have h3 : #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} +
      #{a : Fin 5 → GaloisField p n | (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)}
      = #{a : Fin 5 → GaloisField p n | ¬ (weierstrassOfCoeffs a).Δ = 0} := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ.filter fun a : Fin 5 → GaloisField p n => ¬ (weierstrassOfCoeffs a).Δ = 0))
      (fun a => (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a))
    rw [← this, Finset.filter_filter, Finset.filter_filter, add_comm]
  rw [h3]
  have hq : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 1 := ⟨p ^ n - 1, by omega⟩
  unfold variableChangeCard
  rw [hc] at h1
  rw [hm] at h1 h2 ⊢
  simp only [Nat.add_sub_cancel]
  nlinarith

private lemma V_pos (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < variableChangeCard (p ^ n) := by
  have h2 : 2 ≤ p ^ n := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
  unfold variableChangeCard
  have : 0 < (p ^ n - 1) * (p ^ n) ^ 3 := Nat.mul_pos (by omega) (by positivity)
  exact_mod_cast this

/-- For a prime `p` there is `C` such that, for every `n ≥ 1`, the sum over `|t| ≤ 2pⁿ` with
`p ∤ t` and over the natural numbers `1 ≤ f ≤ D` with `f² ∣ D = 4pⁿ - t²` of
`ellCount (GaloisField p n) t f / V - hurwitzPrim (D / f²) / 2` is at most `C`, where
`V = variableChangeCard (p ^ n)`. -/
theorem exists_sum_ellCount_sub_le (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          ((ellCount (GaloisField p n) t f : ℝ) / variableChangeCard (p ^ n) -
            (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_sum_hurwitzP_ss_le p
  refine ⟨C / 2, fun n hn => ?_⟩
  rw [key_identity p n hn]
  have hV := V_pos p n hn
  have h1 := card_total p n hn
  have h2 : (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) ≤
        variableChangeCard (p ^ n) * (p : ℝ) ^ n := by
    have : (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℕ) ≤
        variableChangeCard (p ^ n) * p ^ n := le_trans (Nat.le_add_right _ _) h1
    exact_mod_cast this
  have h3 : (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) /
          variableChangeCard (p ^ n) ≤ (p : ℝ) ^ n := by
    rw [div_le_iff₀ hV]; linarith
  have h4 := (abs_le.mp (hC n hn)).2
  linarith

/-- For `p ∤ t`, `D = 4pⁿ - t² > 0` and `f ≥ 1` with `f² ∣ D`:
`ellCount (GaloisField p n) t f / V - hurwitzPrim (D / f²) / 2 ≥ 0`, where
`V = variableChangeCard (p ^ n)`. -/
theorem ellCount_div_sub_nonneg (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) (f : ℕ) (hf : 1 ≤ f) (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
    (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    0 ≤ (ellCount (GaloisField p n) t f : ℝ) / variableChangeCard (p ^ n) -
      (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) : ℝ) / 2 := by
  have hV := V_pos p n hn
  have hlt : t ^ 2 < 4 * (p : ℤ) ^ n := by omega
  have := ellCount_ge p n hn t ht hlt f (by omega) hdvd
  have h5 : (variableChangeCard (p ^ n) : ℝ) * (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) : ℝ) / 2 ≤
      (ellCount (GaloisField p n) t f : ℝ) := by exact_mod_cast this
  rw [sub_nonneg, le_div_iff₀ hV]
  linarith

/-- For a prime `p` there is `C` such that, for every `n ≥ 1`, the number of `a ∈ F_{pⁿ}⁵` whose
Weierstrass curve has `Δ ≠ 0` and trace of Frobenius divisible by `p` is at most
`C * variableChangeCard (p ^ n)`. -/
theorem exists_card_ss_le (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) ≤
        C * variableChangeCard (p ^ n) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_hurwitzP_ss_le p
  refine ⟨C / 2, fun n hn => ?_⟩
  have hV := V_pos p n hn
  have h1 := card_total p n hn
  have hnn : 0 ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          ((ellCount (GaloisField p n) t f : ℝ) / variableChangeCard (p ^ n) -
            (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) := by
    refine Finset.sum_nonneg fun t ht => Finset.sum_nonneg fun f hf => ?_
    simp only [mem_filter, mem_Icc] at ht hf
    have hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2 := by
      have h0 := D_ne_zero p n hn t ht.2
      by_contra hneg
      have : (4 * (p : ℤ) ^ n - t ^ 2).toNat = 0 := by omega
      omega
    exact ellCount_div_sub_nonneg p n hn t ht.2 f hf.1.1 hf.2 hpos
  rw [key_identity p n hn] at hnn
  have h2 : (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) +
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) ≤
        variableChangeCard (p ^ n) * (p : ℝ) ^ n := by exact_mod_cast h1
  have h4 := (abs_le.mp (hC n hn)).2
  have h5 : (p : ℝ) ^ n * variableChangeCard (p ^ n) ≤ (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) +
        (1 / 2) * (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)) * variableChangeCard (p ^ n) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (p : ℝ) ^ n ≤
      (#{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} : ℝ) /
          variableChangeCard (p ^ n) + (1 / 2) * ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℝ)) hV.le
    calc _ ≤ _ := this
      _ = _ := by field_simp
  nlinarith

end RamanujanPeterssonGeneral
