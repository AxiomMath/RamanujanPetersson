module

public import Mathlib

/-!
# `q`-expansions near `i∞` with coefficients in a subring

`HasQExp A N M a f` says that near the cusp `i∞` the function `f : ℍ → ℂ` is the Laurent series
`∑ₙ aₙ q^(n - M)` in `q = 𝕢_N(τ) = exp(2πiτ/N)`, absolutely convergent, with all coefficients in
the subring `A ⊆ ℂ`: for `Im τ > T`, `q^M f(τ) = ∑ₙ aₙ qⁿ`. So `f` has a pole of order at most `M`
in `q`, and `a 0` is the coefficient of `q^(-M)` (`HasQExp.tendsto`).

Such expansions are closed under constants, sums, products (Cauchy product of absolutely convergent
series), powers, shifts of the pole order, and the change of parameter `𝕢_N = 𝕢_{kN}^k`.

## Main definitions

* `HasQExp`: the expansion `q^M f(τ) = ∑ₙ aₙ qⁿ` near `i∞`, with coefficients in `A`.
* `cauchy`, `shiftCoeff`, `spreadCoeff`: the coefficient sequences of a product, of
  `q^k · ∑ aₙ qⁿ`, and of `∑ aₙ q^(kn)`.

## Main results

* `HasQExp.add`, `HasQExp.mul`, `HasQExp.pow`, `HasQExp.shift`, `HasQExp.spread`: closure
  properties of expansions.
* `HasQExp.tendsto`: `q^M f(τ) → a 0` as `Im τ → ∞`.
-/

@[expose] public noncomputable section

open UpperHalfPlane Filter Topology Function

namespace RamanujanPetersson.Kronecker

/-- `f` has, near `i∞`, the absolutely convergent expansion `q^M f(τ) = ∑ₙ aₙ qⁿ` in
`q = exp(2πiτ/N)`, with all `aₙ ∈ A`. -/
def HasQExp (A : Subring ℂ) (N : ℕ) (M : ℕ) (a : ℕ → ℂ) (f : ℍ → ℂ) : Prop :=
  (∀ n, a n ∈ A) ∧ ∃ T : ℝ, ∀ τ : ℍ, T < τ.im →
    Summable (fun n ↦ ‖a n‖ * ‖Periodic.qParam N τ‖ ^ n) ∧
      HasSum (fun n ↦ a n * Periodic.qParam N τ ^ n) (Periodic.qParam N τ ^ M * f τ)

/-- The Cauchy product of two coefficient sequences. -/
def cauchy (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

/-- The coefficient sequence of `q^k · ∑ aₙ qⁿ`. -/
def shiftCoeff (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n < k then 0 else a (n - k)

/-- The coefficient sequence of `∑ aₙ q^(kn)`. -/
def spreadCoeff (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if k ∣ n then a (n / k) else 0

variable {A : Subring ℂ} {N M M' : ℕ} {a b : ℕ → ℂ} {f g : ℍ → ℂ}

/-- Cauchy product of two absolutely convergent power series at a point `q`. -/
lemma cauchy_hasSum {q x y : ℂ} (ha : Summable fun n ↦ ‖a n‖ * ‖q‖ ^ n)
    (hb : Summable fun n ↦ ‖b n‖ * ‖q‖ ^ n)
    (hx : HasSum (fun n ↦ a n * q ^ n) x) (hy : HasSum (fun n ↦ b n * q ^ n) y) :
    Summable (fun n ↦ ‖cauchy a b n‖ * ‖q‖ ^ n) ∧
      HasSum (fun n ↦ cauchy a b n * q ^ n) (x * y) := by
  have ha' : Summable fun n ↦ ‖a n * q ^ n‖ := by simpa [norm_mul, norm_pow] using ha
  have hb' : Summable fun n ↦ ‖b n * q ^ n‖ := by simpa [norm_mul, norm_pow] using hb
  have key : ∀ n, cauchy a b n * q ^ n =
      ∑ i ∈ Finset.range (n + 1), (a i * q ^ i) * (b (n - i) * q ^ (n - i)) := by
    intro n
    unfold cauchy
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have : q ^ n = q ^ i * q ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [this]; ring
  have hs := summable_norm_sum_mul_range_of_summable_norm ha' hb'
  have hH := hasSum_sum_range_mul_of_summable_norm ha' hb'
  rw [hx.tsum_eq, hy.tsum_eq] at hH
  refine ⟨?_, ?_⟩
  · refine hs.congr fun n ↦ ?_
    rw [← key, norm_mul, norm_pow]
  · simpa only [key] using hH

/-- A constant `c ∈ A` has the expansion `q⁰ c = c`. -/
theorem HasQExp.const {c : ℂ} (hc : c ∈ A) : HasQExp A N 0 (Pi.single 0 c) (fun _ ↦ c) := by
  refine ⟨fun n ↦ ?_, 0, fun τ _ ↦ ?_⟩
  · by_cases h : n = 0
    · subst h; simpa using hc
    · simp [Pi.single_eq_of_ne h]
  · have h : HasSum (fun n ↦ (Pi.single 0 c : ℕ → ℂ) n * Periodic.qParam N τ ^ n)
        (Periodic.qParam N τ ^ 0 * c) := by
      have := hasSum_single (f := fun n ↦ (Pi.single 0 c : ℕ → ℂ) n * Periodic.qParam N τ ^ n) 0
        (fun n hn ↦ by simp [Pi.single_eq_of_ne hn])
      simpa using this
    refine ⟨?_, h⟩
    refine (hasSum_single (f := fun n ↦ ‖(Pi.single 0 c : ℕ → ℂ) n‖ * ‖Periodic.qParam N τ‖ ^ n) 0
      (fun n hn ↦ by simp [Pi.single_eq_of_ne hn])).summable

/-- If `q^M f = ∑ aₙ qⁿ` and `q^M' g = ∑ bₙ qⁿ`, then `q^(M + M') f g = ∑ (cauchy a b)ₙ qⁿ`. -/
theorem HasQExp.mul (hf : HasQExp A N M a f) (hg : HasQExp A N M' b g) :
    HasQExp A N (M + M') (cauchy a b) (f * g) := by
  obtain ⟨hA, T, hT⟩ := hf
  obtain ⟨hB, T', hT'⟩ := hg
  refine ⟨fun n ↦ Subring.sum_mem _ fun i _ ↦ A.mul_mem (hA i) (hB _), max T T', fun τ hτ ↦ ?_⟩
  obtain ⟨s1, h1⟩ := hT τ (lt_of_le_of_lt (le_max_left _ _) hτ)
  obtain ⟨s2, h2⟩ := hT' τ (lt_of_le_of_lt (le_max_right _ _) hτ)
  obtain ⟨hs, hh⟩ := cauchy_hasSum s1 s2 h1 h2
  refine ⟨hs, ?_⟩
  convert hh using 1
  simp only [Pi.mul_apply]; ring

/-- An expansion with pole order `M` and coefficients `a` is also one with pole order `M + k` and
coefficients `shiftCoeff k a`. -/
theorem HasQExp.shift (hf : HasQExp A N M a f) (k : ℕ) :
    HasQExp A N (M + k) (shiftCoeff k a) f := by
  obtain ⟨hA, T, hT⟩ := hf
  refine ⟨fun n ↦ ?_, T, fun τ hτ ↦ ?_⟩
  · unfold shiftCoeff; split_ifs
    · exact A.zero_mem
    · exact hA _
  obtain ⟨s, h⟩ := hT τ hτ
  set q := Periodic.qParam N τ
  refine ⟨?_, ?_⟩
  · rw [← summable_nat_add_iff k]
    refine (s.mul_right (‖q‖ ^ k)).congr fun n ↦ ?_
    simp [shiftCoeff, pow_add]; ring
  · rw [← hasSum_nat_add_iff' k]
    have := h.mul_right (q ^ k)
    have e : ∑ i ∈ Finset.range k, shiftCoeff k a i * q ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [shiftCoeff, Finset.mem_range.1 hi]
    have hfun : (fun n ↦ shiftCoeff k a (n + k) * q ^ (n + k)) = fun n ↦ a n * q ^ n * q ^ k := by
      ext n; simp only [shiftCoeff, Nat.not_lt.2 (Nat.le_add_left k n), ite_false,
        Nat.add_sub_cancel, pow_add]; ring
    rw [e, sub_zero, hfun, show q ^ (M + k) * f τ = q ^ M * f τ * q ^ k by ring]
    exact this

/-- If `f` and `g` have expansions with the same pole order `M` and coefficients `a` and `b`, then
`f + g` has the expansion with pole order `M` and coefficients `a + b`. -/
theorem HasQExp.add (hf : HasQExp A N M a f) (hg : HasQExp A N M b g) :
    HasQExp A N M (a + b) (f + g) := by
  obtain ⟨hA, T, hT⟩ := hf
  obtain ⟨hB, T', hT'⟩ := hg
  refine ⟨fun n ↦ A.add_mem (hA n) (hB n), max T T', fun τ hτ ↦ ?_⟩
  obtain ⟨s1, h1⟩ := hT τ (lt_of_le_of_lt (le_max_left _ _) hτ)
  obtain ⟨s2, h2⟩ := hT' τ (lt_of_le_of_lt (le_max_right _ _) hτ)
  refine ⟨?_, ?_⟩
  · refine (s1.add s2).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    simp only [Pi.add_apply]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  · convert h1.add h2 using 1
    · ext n; simp [add_mul]
    · simp [mul_add]

/-- If `f` has the expansion with coefficients `a`, then `-f` has the one with coefficients `-a`.
-/
theorem HasQExp.neg (hf : HasQExp A N M a f) : HasQExp A N M (-a) (-f) := by
  obtain ⟨hA, T, hT⟩ := hf
  refine ⟨fun n ↦ A.neg_mem (hA n), T, fun τ hτ ↦ ?_⟩
  obtain ⟨s, h⟩ := hT τ hτ
  refine ⟨by simpa using s, ?_⟩
  simpa [neg_mul, mul_neg] using h.neg

/-- If `f` and `g` have expansions with the same pole order `M` and coefficients `a` and `b`, then
`f - g` has the expansion with pole order `M` and coefficients `a - b`. -/
theorem HasQExp.sub (hf : HasQExp A N M a f) (hg : HasQExp A N M b g) :
    HasQExp A N M (a - b) (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- For `c ∈ A`, if `f` has the expansion with coefficients `a`, then `c f` has the one with
coefficients `c • a`. -/
theorem HasQExp.const_mul {c : ℂ} (hc : c ∈ A) (hf : HasQExp A N M a f) :
    HasQExp A N M (c • a) (fun τ ↦ c * f τ) := by
  obtain ⟨hA, T, hT⟩ := hf
  refine ⟨fun n ↦ A.mul_mem hc (hA n), T, fun τ hτ ↦ ?_⟩
  obtain ⟨s, h⟩ := hT τ hτ
  refine ⟨?_, ?_⟩
  · refine (s.mul_left ‖c‖).congr fun n ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
  · have e : (fun n ↦ (c • a) n * Periodic.qParam N τ ^ n) =
        fun n ↦ c * (a n * Periodic.qParam N τ ^ n) := by
      ext n; simp [mul_assoc]
    rw [e]
    have h2 := h.mul_left c
    rw [show c * (Periodic.qParam N τ ^ M * f τ) =
      Periodic.qParam N τ ^ M * (fun τ ↦ c * f τ) τ by ring] at h2
    exact h2

/-- A finite product of functions with expansions has an expansion whose pole order is the sum of
the pole orders and whose coefficient `c 0` is the product of the coefficients `aᵢ 0`. -/
theorem HasQExp.prod {ι : Type*} (s : Finset ι) {M : ι → ℕ} {a : ι → ℕ → ℂ} {f : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, HasQExp A N (M i) (a i) (f i)) :
    ∃ c : ℕ → ℂ, HasQExp A N (∑ i ∈ s, M i) c (fun τ ↦ ∏ i ∈ s, f i τ) ∧
      c 0 = ∏ i ∈ s, a i 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Pi.single 0 1, ?_, by simp⟩
    simpa using HasQExp.const (N := N) (A.one_mem)
  | insert j s hj ih =>
    obtain ⟨c, hc, hc0⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    refine ⟨cauchy (a j) c, ?_, ?_⟩
    · have := (h j (Finset.mem_insert_self _ _)).mul hc
      have e : (fun τ ↦ ∏ i ∈ insert j s, f i τ) = f j * fun τ ↦ ∏ i ∈ s, f i τ := by
        ext τ; simp [Finset.prod_insert hj]
      rw [Finset.sum_insert hj, e]
      exact this
    · rw [Finset.prod_insert hj, ← hc0]; simp [cauchy]

/-- If `f` has an expansion with pole order `M`, then `f^k` has one with pole order `M k` and
coefficient `c 0 = (a 0)^k`. -/
theorem HasQExp.pow (hf : HasQExp A N M a f) (k : ℕ) :
    ∃ c : ℕ → ℂ, HasQExp A N (M * k) c (f ^ k) ∧ c 0 = a 0 ^ k := by
  obtain ⟨c, hc, hc0⟩ := HasQExp.prod (A := A) (N := N) (Finset.range k)
    (M := fun _ ↦ M) (a := fun _ ↦ a) (f := fun _ ↦ f) fun _ _ ↦ hf
  refine ⟨c, ?_, by simpa using hc0⟩
  convert hc using 1
  · simp [mul_comm]
  · ext τ; simp

/-- An expansion with coefficients in `A` has its coefficients in every subring `B ⊇ A`. -/
theorem HasQExp.mono {B : Subring ℂ} (hAB : A ≤ B) (hf : HasQExp A N M a f) :
    HasQExp B N M a f :=
  ⟨fun n ↦ hAB (hf.1 n), hf.2⟩

/-- Change of parameter `𝕢_N = 𝕢_{kN}^k`: an expansion in `𝕢_N` with pole order `M` and
coefficients `a` is an expansion in `𝕢_{kN}` with pole order `k M` and coefficients
`spreadCoeff k a`. -/
theorem HasQExp.spread (hf : HasQExp A N M a f) {k : ℕ} (hk : 0 < k) :
    HasQExp A (k * N) (k * M) (spreadCoeff k a) f := by
  obtain ⟨hA, T, hT⟩ := hf
  refine ⟨fun n ↦ ?_, T, fun τ hτ ↦ ?_⟩
  · unfold spreadCoeff; split_ifs
    · exact hA _
    · exact A.zero_mem
  obtain ⟨s, h⟩ := hT τ hτ
  set q' := Periodic.qParam ((k * N : ℕ) : ℝ) τ with hq'
  have hq : q' ^ k = Periodic.qParam N τ := by
    rw [hq']; unfold Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    by_cases hN : N = 0
    · simp [hN]
    · have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      push_cast
      field_simp
  have hinj : Injective (fun m : ℕ ↦ k * m) := fun x y hxy ↦ Nat.eq_of_mul_eq_mul_left hk hxy
  have hz : ∀ n ∉ Set.range (fun m : ℕ ↦ k * m), spreadCoeff k a n = 0 := by
    intro n hn
    unfold spreadCoeff
    rw [ite_eq_right]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩
  have hcomp : ∀ m, spreadCoeff k a (k * m) = a m := by
    intro m; simp [spreadCoeff, Nat.mul_div_cancel_left _ hk]
  have hnorm : ‖q'‖ ^ k = ‖Periodic.qParam N τ‖ := by rw [← hq, norm_pow]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (f := fun n ↦ ‖spreadCoeff k a n‖ * ‖q'‖ ^ n)
      (fun n hn ↦ by simp [hz n hn])]
    refine s.congr fun m ↦ ?_
    simp only [Function.comp, hcomp, pow_mul, hnorm]
  · rw [← hinj.hasSum_iff (f := fun n ↦ spreadCoeff k a n * q' ^ n)
      (fun n hn ↦ by simp [hz n hn])]
    have e : q' ^ (k * M) = Periodic.qParam N τ ^ M := by rw [pow_mul, hq]
    rw [e]
    convert h using 2 with m
    simp only [Function.comp, hcomp, pow_mul, hq]

/-- Leading coefficient: `q^M f(τ) → a 0` as `Im τ → ∞`. -/
theorem HasQExp.tendsto (hf : HasQExp A N M a f) (hN : 0 < N) :
    Tendsto (fun τ : ℍ ↦ Periodic.qParam N τ ^ M * f τ) atImInfty (𝓝 (a 0)) := by
  obtain ⟨-, T, hT⟩ := hf
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set s : ℝ := max T 0 + 1 with hs_def
  have hs0 : 0 < s := by have := le_max_right T 0; linarith
  have hsT : T < s := by have := le_max_left T 0; linarith
  let τ1 : ℍ := ⟨Complex.I * s, by simpa using hs0⟩
  have hτ1 : τ1.im = s := by simp [τ1]
  have hτ1' : (τ1 : ℂ).im = s := hτ1
  obtain ⟨s1, -⟩ := hT τ1 (by rw [hτ1]; exact hsT)
  set R := ‖Periodic.qParam N τ1‖
  have hmono : ∀ τ : ℍ, s ≤ τ.im → ‖Periodic.qParam N τ‖ ≤ R := by
    intro τ hτ
    simp only [R]
    rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, hτ1']
    apply Real.exp_le_exp.2
    have : -2 * Real.pi * τ.im ≤ -2 * Real.pi * s := by nlinarith [Real.pi_pos]
    exact div_le_div_of_nonneg_right this hNr.le
  have hev : ∀ᶠ τ : ℍ in atImInfty, s ≤ τ.im := (atImInfty_mem _).2 ⟨s, fun z hz ↦ hz⟩
  have hlim : Tendsto (fun τ : ℍ ↦ ∑' n, a n * Periodic.qParam N τ ^ n) atImInfty
      (𝓝 (∑' n, (Pi.single 0 (a 0) : ℕ → ℂ) n)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ ‖a n‖ * R ^ n) s1 ?_ ?_
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have := ((UpperHalfPlane.qParam_tendsto_atImInfty (h := N) hNr).pow n).const_mul (a n)
        rw [zero_pow hn.ne', mul_zero] at this
        simpa [Pi.single_eq_of_ne hn.ne'] using this
    · filter_upwards [hev] with τ hτ n
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmono τ hτ) n)
        (norm_nonneg _)
  have hv : ∑' n, (Pi.single 0 (a 0) : ℕ → ℂ) n = a 0 := by
    rw [tsum_eq_single 0 fun n hn ↦ Pi.single_eq_of_ne hn _]; simp
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with τ hτ
  exact (hT τ (lt_of_lt_of_le hsT hτ)).2.tsum_eq

end RamanujanPetersson.Kronecker
