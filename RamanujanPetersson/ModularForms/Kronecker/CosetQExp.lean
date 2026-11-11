module

public import RamanujanPetersson.ModularForms.Kronecker.JQExp
public import RamanujanPetersson.ModularForms.Kronecker.Cosets

/-!
# `q_N`-expansion of `j(τ) - j((aτ + b)/d)`

For `(a, b, d) ∈ primCosetReps N`, put `q_N = exp(2πiτ/N)` and `ζ = exp(2πi/d)`. Then
`exp(2πi(aτ + b)/d) = ζ^b q_N^(a²)` (as `N/d = a`), so from `q j(w) = ∑ cₙ qⁿ`
(`exists_hasQExp_jFun`, `q = exp(2πiw)`):

* `j(τ) = ∑ cₙ q_N^(N(n - 1))`, pole order `N = a d` with leading coefficient `1`
  (`HasQExp.spread`);
* `j((aτ + b)/d) = ∑ cₙ ζ^(b(n-1)) q_N^(a²(n - 1))`, pole order `a²`, leading coefficient `ζ^(-b)`.

Since `Im((aτ + b)/d) = (a/d) Im τ`, both expansions are valid for `Im τ` large. If `a ≠ d`, the
pole orders `a d ≠ a²` differ, and `j(τ) - j((aτ + b)/d)` has pole order `max(ad, a²)` with leading
coefficient `1` (if `a < d`) or `-ζ^(-b)` (if `a > d`): in both cases a unit of the ring of
algebraic integers (roots of unity are integral: `Complex.isPrimitiveRoot_exp`,
`IsPrimitiveRoot.isIntegral`).

## Main definitions

* `algInt`: the algebraic integers in `ℂ`, as a subring.
* `zeta`: the primitive `d`-th root of unity `exp(2πi/d)`.

## Main results

* `hasQExp_jFun_cosetMap`: the `q_N`-expansion of `j((aτ + b)/d)`, with pole order `a²`.
* `exists_hasQExp_jFun_sub_cosetMap`: for `a ≠ d`, `j(τ) - j((aτ + b)/d)` has a `q_N`-expansion
  with coefficients in `algInt` and leading coefficient a unit of `algInt`.
-/

@[expose] public noncomputable section

open UpperHalfPlane

namespace RamanujanPetersson.Kronecker

/-- The algebraic integers in `ℂ`, as a subring. -/
abbrev algInt : Subring ℂ := (integralClosure ℤ ℂ).toSubring

/-- Membership in `algInt` is integrality over `ℤ`. -/
theorem mem_algInt_iff {z : ℂ} : z ∈ algInt ↔ IsIntegral ℤ z := Iff.rfl

/-- The primitive `d`-th root of unity `exp(2πi/d)`. -/
def zeta (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- Every power of `zeta d` (`d > 0`) is an algebraic integer. -/
theorem zeta_pow_mem_algInt {d : ℕ} (hd : 0 < d) (m : ℕ) : zeta d ^ m ∈ algInt := by
  rw [mem_algInt_iff]
  exact ((Complex.isPrimitiveRoot_exp d hd.ne').isIntegral hd).pow m

/-- `(zeta d)^d = 1` for `d > 0`. -/
theorem zeta_pow_self {d : ℕ} (hd : 0 < d) : zeta d ^ d = 1 :=
  (Complex.isPrimitiveRoot_exp d hd.ne').pow_eq_one

/-- `‖zeta d‖ = 1`. -/
theorem norm_zeta (d : ℕ) : ‖zeta d‖ = 1 := by
  unfold zeta
  rw [Complex.norm_exp]
  simp [Complex.div_re, Complex.normSq]

/-- `(ζ^b)⁻¹ = ζ^(bd - b)` for `ζ = zeta d`, `d > 0`. -/
theorem inv_zeta_pow {d : ℕ} (hd : 0 < d) (b : ℕ) (hb : b ≤ b * d) :
    (zeta d ^ b)⁻¹ = zeta d ^ (b * d - b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_cancel' hb, pow_mul', zeta_pow_self hd, one_pow]

/-- `exp(2πi (aτ + b)/d) = ζ^b q_N^(a²)` when `a d = N`. -/
theorem qParam_one_cosetMap {N : ℕ} {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2)
    (hN : x.1 * x.2.2 = N) (τ : ℍ) :
    Function.Periodic.qParam 1 (cosetMap x τ : ℂ) =
      zeta x.2.2 ^ x.2.1 * Function.Periodic.qParam N τ ^ (x.1 * x.1) := by
  unfold Function.Periodic.qParam zeta
  rw [coe_cosetMap ha hd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have : (N : ℂ) = x.1 * x.2.2 := by rw [← hN]; push_cast; ring
  have ha' : (x.1 : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd' : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  rw [this]
  field_simp
  ring

/-- `Im((aτ + b)/d) = a Im τ / d`. -/
theorem im_cosetMap {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2) (τ : ℍ) :
    (cosetMap x τ).im = x.1 * τ.im / x.2.2 := by
  have := congrArg Complex.im (coe_cosetMap ha hd τ)
  simpa [Complex.div_natCast_im] using this

/-- For `k > 0`, `∑ₘ spreadCoeff k g m · yᵐ = s` iff `∑ₙ g n · (yᵏ)ⁿ = s`. -/
theorem hasSum_spreadCoeff_mul {k : ℕ} (hk : 0 < k) (g : ℕ → ℂ) (y s : ℂ) :
    HasSum (fun m ↦ spreadCoeff k g m * y ^ m) s ↔ HasSum (fun n ↦ g n * (y ^ k) ^ n) s := by
  have inj : Function.Injective (fun n : ℕ ↦ k * n) := mul_right_injective₀ hk.ne'
  rw [← inj.hasSum_iff]
  · simp only [Function.comp_def, spreadCoeff, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ hk, pow_mul]
  · intro m hm
    have : ¬ k ∣ m := by
      rintro ⟨n, rfl⟩; exact hm ⟨n, rfl⟩
    simp [spreadCoeff, this]

/-- For `k > 0`, `∑ₘ ‖spreadCoeff k g m‖ yᵐ` is summable iff `∑ₙ ‖g n‖ (yᵏ)ⁿ` is. -/
theorem summable_norm_spreadCoeff_mul {k : ℕ} (hk : 0 < k) (g : ℕ → ℂ) (y : ℝ) :
    Summable (fun m ↦ ‖spreadCoeff k g m‖ * y ^ m) ↔ Summable (fun n ↦ ‖g n‖ * (y ^ k) ^ n) := by
  have inj : Function.Injective (fun n : ℕ ↦ k * n) := mul_right_injective₀ hk.ne'
  rw [← inj.summable_iff]
  · simp only [Function.comp_def, spreadCoeff, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ hk, pow_mul]
  · intro m hm
    have : ¬ k ∣ m := by
      rintro ⟨n, rfl⟩; exact hm ⟨n, rfl⟩
    simp [spreadCoeff, this]

/-- The expansion of `j ∘ cosetMap x` in `q_N`, with pole order `a²`: if `q j(w) = ∑ cₙ qⁿ` with
`cₙ ∈ algInt` and `a d = N`, then `q_N^(a²) j((aτ + b)/d) = ∑ₘ eₘ q_Nᵐ` with `eₘ = 0` unless
`a² ∣ m`, and `eₘ = ζ'⁻¹ cₙ ζ'ⁿ` for `m = a² n`, where `ζ' = ζ_d^b`. -/
theorem hasQExp_jFun_cosetMap {N : ℕ} {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2)
    (hN : x.1 * x.2.2 = N) {c : ℕ → ℂ} (hc : HasQExp algInt 1 1 c jFun) :
    HasQExp algInt N (x.1 * x.1)
      ((zeta x.2.2 ^ x.2.1)⁻¹ • spreadCoeff (x.1 * x.1) (fun n ↦ c n * (zeta x.2.2 ^ x.2.1) ^ n))
      (fun τ ↦ jFun (cosetMap x τ)) := by
  set ζ' := zeta x.2.2 ^ x.2.1 with hζ'
  have hk : 0 < x.1 * x.1 := Nat.mul_pos ha ha
  have hinv : ζ'⁻¹ ∈ algInt := by
    rw [hζ', inv_zeta_pow hd x.2.1 (Nat.le_mul_of_pos_right _ hd)]
    exact zeta_pow_mem_algInt hd _
  have hζmem : ∀ n, ζ' ^ n ∈ algInt := fun n ↦ by
    rw [hζ', ← pow_mul]; exact zeta_pow_mem_algInt hd _
  have hζn : ‖ζ'‖ = 1 := by rw [hζ', norm_pow, norm_zeta, one_pow]
  obtain ⟨hcm, T, hT⟩ := hc
  refine ⟨fun m ↦ ?_, T * x.2.2 / x.1, fun τ hτ ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, spreadCoeff]
    refine algInt.mul_mem hinv ?_
    split_ifs
    · exact algInt.mul_mem (hcm _) (hζmem _)
    · exact algInt.zero_mem
  · have him : T < (cosetMap x τ).im := by
      rw [im_cosetMap ha hd]
      have ha' : (0 : ℝ) < x.1 := by exact_mod_cast ha
      have hd' : (0 : ℝ) < x.2.2 := by exact_mod_cast hd
      rw [lt_div_iff₀ hd']
      rw [div_lt_iff₀ ha'] at hτ
      linarith
    obtain ⟨hs, hh⟩ := hT _ him
    have hq := qParam_one_cosetMap ha hd hN τ
    simp only [Nat.cast_one] at hs hh
    rw [hq] at hs hh
    set q := Function.Periodic.qParam N τ
    have hqn : ‖ζ' * q ^ (x.1 * x.1)‖ = ‖q‖ ^ (x.1 * x.1) := by
      rw [norm_mul, hζn, one_mul, norm_pow]
    constructor
    · have : Summable (fun n ↦ ‖c n * ζ' ^ n‖ * (‖q‖ ^ (x.1 * x.1)) ^ n) := by
        refine hs.congr fun n ↦ ?_
        simp [hζ', norm_pow, norm_zeta]
      have h2 := (summable_norm_spreadCoeff_mul hk (fun n ↦ c n * ζ' ^ n) ‖q‖).2 this
      refine h2.congr fun m ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, hζn, inv_one, one_mul]
    · have h1 : HasSum (fun n ↦ c n * ζ' ^ n * (q ^ (x.1 * x.1)) ^ n)
          (ζ' * q ^ (x.1 * x.1) * jFun (cosetMap x τ)) := by
        convert hh using 1
        · ext n; rw [mul_pow]; ring
        · simp [hζ']
      have h2 := ((hasSum_spreadCoeff_mul hk (fun n ↦ c n * ζ' ^ n) q _).2 h1).mul_left ζ'⁻¹
      have hζ0 : ζ' ≠ 0 := by
        intro h; rw [h, norm_zero] at hζn; exact zero_ne_one hζn
      have e2 : ζ'⁻¹ * (ζ' * q ^ (x.1 * x.1) * jFun (cosetMap x τ)) =
          q ^ (x.1 * x.1) * jFun (cosetMap x τ) := by field_simp
      rw [e2] at h2
      convert h2 using 2 with m
      all_goals first
        | rfl
        | (change ζ'⁻¹ * spreadCoeff _ _ m * q ^ m = ζ'⁻¹ * (spreadCoeff _ _ m * q ^ m)
           ring)

/-- `(ζ_d^b)⁻¹` is the value of a unit of `algInt`. -/
theorem exists_unit_inv_zeta_pow {d : ℕ} (hd : 0 < d) (b : ℕ) :
    ∃ u : algIntˣ, ((u : algInt) : ℂ) = (zeta d ^ b)⁻¹ := by
  have hb : b ≤ b * d := Nat.le_mul_of_pos_right _ hd
  have h1 : (zeta d ^ b)⁻¹ ∈ algInt := by
    rw [inv_zeta_pow hd b hb]; exact zeta_pow_mem_algInt hd _
  have h2 : zeta d ^ b ≠ 0 := pow_ne_zero _ (by
    intro h; have := norm_zeta d; rw [h, norm_zero] at this; exact zero_ne_one this)
  refine ⟨⟨⟨(zeta d ^ b)⁻¹, h1⟩, ⟨zeta d ^ b, by simpa using zeta_pow_mem_algInt hd b⟩, ?_, ?_⟩,
    rfl⟩
  · apply Subtype.ext; simp [h2]
  · apply Subtype.ext; simp [h2]

/-- **Expansion of `j - j ∘ (aτ + b)/d` with unit leading coefficient.** For
`(a, b, d) ∈ primCosetReps N` with `a ≠ d`, `j(τ) - j((aτ + b)/d)` has a `q_N`-expansion with
coefficients in `algInt` whose coefficient `e 0` is a unit of `algInt`. -/
theorem exists_hasQExp_jFun_sub_cosetMap {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ}
    (hx : x ∈ primCosetReps N) (had : x.1 ≠ x.2.2) :
    ∃ (M : ℕ) (e : ℕ → ℂ) (u : algIntˣ),
      HasQExp algInt N M e (fun τ ↦ jFun τ - jFun (cosetMap x τ)) ∧ e 0 = ((u : algInt) : ℂ) := by
  obtain ⟨ha, hd⟩ := pos_of_mem_primCosetReps hx
  have hN : x.1 * x.2.2 = N := by
    simp only [primCosetReps, Finset.mem_filter] at hx; exact hx.2.1
  obtain ⟨c, hc, hc0⟩ := exists_hasQExp_jFun
  have hc' := hc.mono (bot_le : (⊥ : Subring ℂ) ≤ algInt)
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : HasQExp algInt N N (spreadCoeff N c) jFun := by
    simpa using hc'.spread hNpos
  have h2 := hasQExp_jFun_cosetMap ha hd hN hc'
  obtain ⟨u, hu⟩ := exists_unit_inv_zeta_pow hd x.2.1
  rcases lt_or_gt_of_ne had with h | h
  · obtain ⟨k, hk⟩ : ∃ k, N = x.1 * x.1 + k :=
      ⟨N - x.1 * x.1, by have := Nat.mul_le_mul_left x.1 h.le; omega⟩
    have h2' := h2.shift k
    rw [← hk] at h2'
    refine ⟨N, spreadCoeff N c - shiftCoeff k _, 1, h1.sub h2', ?_⟩
    have hk0 : 0 < k := by
      have := Nat.mul_lt_mul_of_pos_left h ha; omega
    simp [spreadCoeff, shiftCoeff, hk0, hc0]
  · obtain ⟨k, hk⟩ : ∃ k, x.1 * x.1 = N + k :=
      ⟨x.1 * x.1 - N, by have := Nat.mul_le_mul_left x.1 h.le; omega⟩
    have h1' := h1.shift k
    rw [← hk] at h1'
    refine ⟨x.1 * x.1, _, -u, h1'.sub h2, ?_⟩
    have hk0 : 0 < k := by
      have := Nat.mul_lt_mul_of_pos_left h ha; omega
    simp [spreadCoeff, shiftCoeff, hk0, hu, hc0]

end RamanujanPetersson.Kronecker
