module

public import RamanujanPetersson.EllipticSums
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# `τ(n)` as a coefficient of a finite product

From `Δ = q ∏_{n ≥ 1} (1 - qⁿ)²⁴`: for `n ≤ N + 1`, `τ(n)` is the `n`-th coefficient of the
polynomial `X ∏_{i=1}^{N} (1 - Xⁱ)²⁴`.

## Main results

* `tau_eq_coeff_prod`: `τ(n)` is the `n`-th coefficient of `X ∏_{i=1}^{N} (1 - Xⁱ)²⁴ ∈ ℤ[X]` for
  `n ≤ N + 1`.
-/

@[expose] public section

namespace RamanujanPetersson

open Filter Topology Metric

/-- For `0 ≤ x ≤ B`, `eˣ - 1 ≤ x e^B`. -/
lemma exp_sub_one_le_mul (x B : ℝ) (hx : 0 ≤ x) (hxB : x ≤ B) :
    Real.exp x - 1 ≤ x * Real.exp B := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp x ≤ Real.exp B := Real.exp_le_exp.2 hxB
  have h4 : 0 < Real.exp x := Real.exp_pos x
  nlinarith

/-- For `‖q‖ = r ≤ 1/2` and a finite set `t`,
`‖(∏_{i ∈ t} (1 - q^(i + N + 1)))²⁴ - 1‖ ≤ exp(24 (exp(2 r^(N + 1)) - 1)) - 1`. -/
lemma norm_prod_pow_sub_one_le (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (q : ℂ) (hq : ‖q‖ = r)
    (N : ℕ) (t : Finset ℕ) :
    ‖(∏ i ∈ t, (1 - q ^ (i + N + 1))) ^ 24 - 1‖ ≤
      Real.exp (24 * (Real.exp (2 * r ^ (N + 1)) - 1)) - 1 := by
  have hsum : ∑ i ∈ t, ‖-q ^ (i + N + 1)‖ ≤ 2 * r ^ (N + 1) := by
    have hs : Summable fun i : ℕ => r ^ (i + N + 1) := by
      have := summable_geometric_of_lt_one hr0 (by linarith : r < 1)
      simpa [pow_add, mul_comm, mul_assoc] using (this.mul_left (r ^ (N + 1)))
    calc ∑ i ∈ t, ‖-q ^ (i + N + 1)‖ = ∑ i ∈ t, r ^ (i + N + 1) := by simp [hq]
      _ ≤ ∑' i, r ^ (i + N + 1) := hs.sum_le_tsum t (fun i _ => by positivity)
      _ = r ^ (N + 1) * (1 - r)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hr0 (by linarith)]
          rw [← tsum_mul_left]; congr 1; ext i; ring
      _ ≤ 2 * r ^ (N + 1) := by
          have : (1 - r)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          nlinarith [pow_nonneg hr0 (N + 1)]
  have h1 := Finset.norm_prod_one_add_sub_one_le t (fun i => -q ^ (i + N + 1))
  simp only [← sub_eq_add_neg] at h1
  set d := ∏ i ∈ t, (1 - q ^ (i + N + 1)) - 1 with hd
  have hd' : ‖d‖ ≤ Real.exp (2 * r ^ (N + 1)) - 1 :=
    h1.trans (by gcongr)
  have h2 := Finset.norm_prod_one_add_sub_one_le (Finset.range 24) (fun _ => d)
  simp only [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] at h2
  have e : ∏ i ∈ t, (1 - q ^ (i + N + 1)) = 1 + d := by rw [hd]; ring
  rw [e]
  refine h2.trans ?_
  have : ((24 : ℕ) : ℝ) * ‖d‖ ≤ 24 * (Real.exp (2 * r ^ (N + 1)) - 1) := by
    push_cast; gcongr
  have := Real.exp_le_exp.2 this
  linarith


/-- For `‖q‖ < 1`, the product `∏_i (1 - q^(i + N + 1))` is multipliable. -/
lemma multipliable_tail (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun i : ℕ => 1 - q ^ (i + N + 1) := by
  apply multipliable_one_add_of_summable (f := fun i : ℕ => -q ^ (i + N + 1))
  have := summable_geometric_of_lt_one (norm_nonneg q) hq
  simpa [pow_add, mul_comm, mul_assoc] using (this.mul_left (‖q‖ ^ (N + 1)))

/-- For `‖q‖ ≤ 1/2`, `‖(∏'_i (1 - q^(i + N + 1)))²⁴ - 1‖ ≤ exp(24 (exp(2 ‖q‖^(N + 1)) - 1)) - 1`.
-/
lemma norm_tail_pow_sub_one_le (N : ℕ) (q : ℂ) (hq : ‖q‖ ≤ 1 / 2) :
    ‖(∏' i : ℕ, (1 - q ^ (i + N + 1))) ^ 24 - 1‖ ≤
      Real.exp (24 * (Real.exp (2 * ‖q‖ ^ (N + 1)) - 1)) - 1 := by
  have hm := multipliable_tail N (q := q) (by linarith)
  have hc : Continuous fun x : ℂ => ‖x ^ 24 - 1‖ := by fun_prop
  have ht := (hc.tendsto _).comp hm.hasProd
  refine le_of_tendsto' ht fun t => ?_
  exact norm_prod_pow_sub_one_le ‖q‖ (norm_nonneg _) hq q rfl N t


/-- `(∏'_i (1 - q^(i + N + 1)))²⁴ - 1 = O(‖q‖^(N + 1))` as `q → 0`. -/
lemma tail_isBigO (N : ℕ) :
    (fun q : ℂ => (∏' i : ℕ, (1 - q ^ (i + N + 1))) ^ 24 - 1) =O[𝓝 0] fun q => ‖q‖ ^ (N + 1) := by
  refine Asymptotics.IsBigO.of_bound (24 * 2 * Real.exp 2 * Real.exp (48 * Real.exp 2)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have hq' : ‖q‖ ≤ 1 / 2 := by rw [mem_ball_zero_iff] at hq; exact hq.le
  have h0 := norm_tail_pow_sub_one_le N q hq'
  set u := ‖q‖ ^ (N + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
  have e1 := exp_sub_one_le_mul (2 * u) 2 (by positivity) (by linarith)
  have hy0 : 0 ≤ Real.exp (2 * u) - 1 := by
    have := Real.one_le_exp (by positivity : 0 ≤ 2 * u); linarith
  have e2 := exp_sub_one_le_mul (24 * (Real.exp (2 * u) - 1)) (48 * Real.exp 2) (by positivity)
    (by
      have : Real.exp (2 * u) - 1 ≤ 2 * Real.exp 2 := by
        refine e1.trans ?_
        nlinarith [Real.exp_pos 2]
      linarith)
  have e3 : 24 * (Real.exp (2 * u) - 1) ≤ 24 * (2 * u * Real.exp 2) := by linarith
  have hB := Real.exp_pos (48 * Real.exp 2)
  rw [Real.norm_of_nonneg hu0]
  calc _ ≤ _ := h0
    _ ≤ _ := e2
    _ ≤ 24 * (2 * u * Real.exp 2) * Real.exp (48 * Real.exp 2) := by gcongr
    _ = _ := by ring


open Polynomial in
/-- If `q ↦ R(q)` is `O(‖q‖^M)` as `q → 0` for a polynomial `R`, then the coefficients of `R` of
degree `< M` vanish. -/
lemma coeff_eq_zero_of_isBigO (R : ℂ[X]) (M : ℕ)
    (h : (fun q : ℂ => R.eval q) =O[𝓝 0] fun q => ‖q‖ ^ M) : ∀ k < M, R.coeff k = 0 := by
  by_contra hcon
  push Not at hcon
  classical
  let k := Nat.find hcon
  have hk : k < M ∧ R.coeff k ≠ 0 := Nat.find_spec hcon
  have hmin : ∀ j < k, R.coeff j = 0 := fun j hj => by
    have := Nat.find_min hcon hj
    push Not at this
    exact this (hj.trans hk.1)
  obtain ⟨S, hS⟩ := (Polynomial.X_pow_dvd_iff.2 hmin)
  have hS0 : S.coeff 0 = R.coeff k := by
    rw [hS]; simp [coeff_X_pow_mul']
  obtain ⟨C, hC⟩ := h.bound
  have hlim : Tendsto (fun q : ℂ => S.eval q) (𝓝[≠] 0) (𝓝 0) := by
    have hO : (fun q : ℂ => S.eval q) =O[𝓝[≠] 0] fun q => ‖q‖ ^ (M - k) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with q hq hq0
      have hq0' : q ≠ 0 := hq0
      have hpos : 0 < ‖q‖ ^ k := pow_pos (norm_pos_iff.2 hq0') k
      have : ‖q‖ ^ k * ‖S.eval q‖ ≤ ‖q‖ ^ k * (C * ‖q‖ ^ (M - k)) := by
        have e : ‖q‖ ^ M = ‖q‖ ^ k * ‖q‖ ^ (M - k) := by rw [← pow_add]; congr 1; omega
        rw [hS] at hq
        simp only [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, norm_norm] at hq
        rw [e] at hq
        linarith
      simpa using le_of_mul_le_mul_left this hpos
    refine hO.trans_tendsto ?_
    have : Tendsto (fun q : ℂ => ‖q‖ ^ (M - k)) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ (M - k))) :=
      (continuous_norm.pow _).tendsto 0
    rw [norm_zero, zero_pow (by omega)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun q : ℂ => S.eval q) (𝓝[≠] 0) (𝓝 (S.eval 0)) :=
    (S.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hc hlim
  rw [← Polynomial.coeff_zero_eq_eval_zero] at this
  exact hk.2 (hS0 ▸ this)


open Polynomial in
/-- If `f` has the power series `∑ aₖ qᵏ` at `0` and `f(q) - Q(q) = O(‖q‖^M)` as `q → 0` for a
polynomial `Q`, then `aₖ` is the `k`-th coefficient of `Q` for every `k < M`. -/
lemma coeff_eq_of_isBigO (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0) (Q : ℂ[X]) (M : ℕ)
    (h : (fun q : ℂ => f q - Q.eval q) =O[𝓝 0] fun q => ‖q‖ ^ M) :
    ∀ k < M, a k = Q.coeff k := by
  have h1 := hf.isBigO_sub_partialSum_pow M
  simp only [zero_add] at h1
  have hT : ∀ q : ℂ, (FormalMultilinearSeries.ofScalars ℂ a).partialSum M q =
      (∑ k ∈ Finset.range M, C (a k) * X ^ k).eval q := by
    intro q
    simp only [FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have h2 : (fun q : ℂ => (∑ k ∈ Finset.range M, C (a k) * X ^ k - Q).eval q) =O[𝓝 0]
      fun q => ‖q‖ ^ M := by
    have := (h.sub h1)
    refine this.congr_left fun q => ?_
    simp [hT]
  intro k hk
  have := coeff_eq_zero_of_isBigO _ M h2 k hk
  rw [coeff_sub, finsetSum_coeff] at this
  simp only [coeff_C_mul, coeff_X_pow] at this
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp [hk])] at this
  simpa [sub_eq_zero] using this


open Polynomial ModularForm UpperHalfPlane in
/-- For `n ≤ N + 1`, `τ n` is the `n`-th coefficient of `X ∏_{i=1}^{N} (1 - Xⁱ)²⁴ ∈ ℂ[X]`. -/
theorem tau_eq_coeff_prod_complex (n N : ℕ) (hn : n ≤ N + 1) :
    tau n = ((X * ∏ i ∈ Finset.range N, (1 - X ^ (i + 1)) ^ 24 : ℂ[X]).coeff n) := by
  set f := cuspFunction 1 discriminant with hfdef
  have hdiff : DifferentiableOn ℂ f (ball 0 1) := by
    refine DifferentiableOn.congr ?_ discriminant_cuspFunction_eqOn
    exact differentiableOn_id.mul (differentiableOn_tprod_one_sub_pow_pow 24)
  have han : AnalyticAt ℂ f 0 :=
    hdiff.analyticAt (by simpa using ball_mem_nhds (0 : ℂ) zero_lt_one)
  have hps : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      fun m => (qExpansion 1 discriminant).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  refine coeff_eq_of_isBigO f _ hps _ (N + 2) ?_ n (by omega)
  set P : ℂ → ℂ := fun q => ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24 with hP
  have hPc : Continuous P := by simp only [hP]; fun_prop
  have hb1 : (fun q : ℂ => P q) =O[𝓝 0] fun _ => (1 : ℝ) := by
    simpa using (hPc.tendsto 0).isBigO_one ℝ
  have hid : (fun q : ℂ => q) =O[𝓝 0] fun q : ℂ => ‖q‖ :=
    Asymptotics.isBigO_norm_right.2 (Asymptotics.isBigO_refl _ _)
  have hb2 := hb1.mul ((tail_isBigO N).mul hid)
  have hb3 : (fun q : ℂ => P q * (((∏' i : ℕ, (1 - q ^ (i + N + 1))) ^ 24 - 1) * q))
      =O[𝓝 0] fun q => ‖q‖ ^ (N + 2) := by
    refine hb2.congr_right (fun q => ?_)
    ring
  refine hb3.congr' ?_ ?_
  · filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    have hq1 : ‖q‖ < 1 := by simpa using hq
    have hm := multipliable_one_sub_pow hq1
    have hmt := multipliable_tail N hq1
    have hm24 : Multipliable fun i : ℕ => (1 - q ^ (i + N + 1)) ^ 24 :=
      (hmt.hasProd.pow 24).multipliable
    have hsplit : (∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 24) *
        ∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24 = ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24 :=
      Multipliable.prod_mul_tprod_nat_mul' (f := fun i : ℕ => (1 - q ^ (i + 1)) ^ 24) hm24
    have hG : ∏' i : ℕ, (1 - q ^ (i + N + 1)) ^ 24 = (∏' i : ℕ, (1 - q ^ (i + N + 1))) ^ 24 :=
      hmt.tprod_pow 24
    rw [hfdef, discriminant_cuspFunction_eqOn hq]
    simp only [hP, eval_mul, eval_X, eval_prod, eval_pow, eval_sub, eval_one]
    rw [← hsplit]
    rw [hG]
    ring
  · exact Filter.EventuallyEq.rfl

open Polynomial in
/-- **`τ n` as a coefficient of a finite product.** For `n ≤ N + 1`, `τ n` is the `n`-th
coefficient of `X ∏_{i=1}^{N} (1 - Xⁱ)²⁴ ∈ ℤ[X]`. -/
theorem tau_eq_coeff_prod (n N : ℕ) (hn : n ≤ N + 1) :
    tau n = (((X * ∏ i ∈ Finset.range N, (1 - X ^ (i + 1)) ^ 24 : ℤ[X]).coeff n : ℤ) : ℂ) := by
  rw [tau_eq_coeff_prod_complex n N hn]
  have := Polynomial.coeff_map (Int.castRingHom ℂ) (p := (X * ∏ i ∈ Finset.range N,
    (1 - X ^ (i + 1)) ^ 24 : ℤ[X])) (n := n)
  simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_one, eq_intCast] at this
  simpa using this

end RamanujanPetersson
