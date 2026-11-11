module

public import RamanujanPetersson.ModularForms.Kronecker.JQExp

/-!
# Modular functions with integral `q`-expansion are polynomials in `j`

Let `f : ℍ → ℂ` be holomorphic and `SL(2, ℤ)`-invariant with a `q`-expansion `q^m f = ∑ aₙ qⁿ`
(`q = exp(2πiτ)`) near `i∞`, all `aₙ` in a subring `A ⊆ ℂ`. Then `f = P(j)` for a polynomial
`P ∈ A[X]` of degree `≤ m` whose coefficient of `X^m` is `a₀` (`exists_polynomial_jFun`).

A `1`-periodic function with an expansion in `q_N = exp(2πiτ/N)` and nonzero leading coefficient
has `N ∣ M` (`HasQExp.dvd_of_periodic`), and its expansion is then an expansion in `q = q_N^N`
(`HasQExp.of_periodic`).

## Main results

* `exists_polynomial_jFun`: holomorphic modular functions with `q`-expansion over `A` are
  polynomials over `A` in `j`.
* `HasQExp.dvd_of_periodic`, `HasQExp.of_periodic`: expansions of `1`-periodic functions in `q_N`.
-/

@[expose] public noncomputable section

open UpperHalfPlane Polynomial

open scoped Manifold MatrixGroups ModularForm

namespace RamanujanPetersson.Kronecker

variable {A : Subring ℂ}

/-- The `q`-parameter of `τ + k`: `q_N(τ + k) = ζ^k q_N(τ)` for `ζ = exp(2πi/N)`. -/
lemma qParam_vadd_nat (N : ℕ) [NeZero N] (k : ℕ) (τ : ℍ) :
    Function.Periodic.qParam N (((k : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / N) ^ k * Function.Periodic.qParam N τ := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

/-- `Im (k + τ) = Im τ` for `k ∈ ℕ`. -/
lemma im_vadd_nat (k : ℕ) (τ : ℍ) : (((k : ℝ) +ᵥ τ : ℍ)).im = τ.im := by
  simp [UpperHalfPlane.vadd_im]

/-- A `1`-periodic function on `ℍ` satisfies `f (k + τ) = f τ` for every `k ∈ ℕ`. -/
lemma periodic_nat {f : ℍ → ℂ} (hper : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) (k : ℕ) (τ : ℍ) :
    f ((k : ℝ) +ᵥ τ) = f τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (((k + 1 : ℕ) : ℝ) +ᵥ τ : ℍ) = (1 : ℝ) +ᵥ ((k : ℝ) +ᵥ τ) := by
      ext; simp; ring
    rw [this, hper, ih]

/-- A `1`-periodic function with a `q_N`-expansion with nonzero leading coefficient has `N ∣ M`. -/
theorem HasQExp.dvd_of_periodic {N M : ℕ} [NeZero N] {a : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasQExp A N M a f) (hper : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) (ha : a 0 ≠ 0) : N ∣ M := by
  have h1 := h.tendsto (Nat.pos_of_ne_zero (NeZero.ne N))
  have hshift : Filter.Tendsto (fun τ : ℍ ↦ (1 : ℝ) +ᵥ τ) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    simpa [Function.comp_def, UpperHalfPlane.vadd_im] using Filter.tendsto_comap
  have h2 := h1.comp hshift
  have h3 : Filter.Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam N (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ M *
      f ((1 : ℝ) +ᵥ τ)) atImInfty
      (nhds (Complex.exp (2 * Real.pi * Complex.I / N) ^ M * a 0)) := by
    have := h1.const_mul (Complex.exp (2 * Real.pi * Complex.I / N) ^ M)
    refine this.congr fun τ ↦ ?_
    have := qParam_vadd_nat N 1 τ
    simp only [Nat.cast_one, pow_one] at this
    rw [this, hper]; ring
  have h4 := tendsto_nhds_unique h3 h2
  have h5 : Complex.exp (2 * Real.pi * Complex.I / N) ^ M = 1 := by
    have : (Complex.exp (2 * Real.pi * Complex.I / N) ^ M - 1) * a 0 = 0 := by
      rw [sub_mul, h4]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact (ha h).elim
  exact (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one_iff_dvd M |>.mp h5

/-- For `ζ = exp(2πi/N)`, `∑_{k < N} (ζᵏ)ⁿ` is `N` if `N ∣ n` and `0` otherwise. -/
lemma sum_zeta_pow (N : ℕ) [NeZero N] (n : ℕ) :
    ∑ k ∈ Finset.range N, (Complex.exp (2 * Real.pi * Complex.I / N) ^ k) ^ n =
      if N ∣ n then (N : ℂ) else 0 := by
  have hz := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have : ∀ k, (Complex.exp (2 * Real.pi * Complex.I / N) ^ k) ^ n =
      (Complex.exp (2 * Real.pi * Complex.I / N) ^ n) ^ k := fun k ↦ by
    rw [← pow_mul, ← pow_mul, mul_comm k n]
  simp_rw [this]
  split_ifs with hd
  · rw [(hz.pow_eq_one_iff_dvd n).mpr hd]; simp
  · have hne : Complex.exp (2 * Real.pi * Complex.I / N) ^ n ≠ 1 := fun h ↦
      hd ((hz.pow_eq_one_iff_dvd n).mp h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm n N, pow_mul, hz.pow_eq_one]
    simp

/-- A `1`-periodic function with a `q_N`-expansion of pole order `N m` has a `q`-expansion of pole
order `m`, with the same leading coefficient. -/
theorem HasQExp.of_periodic {N m : ℕ} [NeZero N] {a : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasQExp A N (N * m) a f) (hper : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) :
    HasQExp A 1 m (fun n ↦ a (N * n)) f := by
  obtain ⟨hA, T, hT⟩ := h
  refine ⟨fun n ↦ hA _, T, fun τ hτ ↦ ?_⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set q := Function.Periodic.qParam N τ with hq
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N) with hζ
  have hq1 : Function.Periodic.qParam (1 : ℝ) (τ : ℂ) = q ^ N := by
    simp only [hq, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp
  have hinj : Function.Injective (fun n : ℕ ↦ N * n) := fun x y hxy ↦
    Nat.eq_of_mul_eq_mul_left hNpos hxy
  obtain ⟨hs, -⟩ := hT τ hτ
  simp only [Nat.cast_one]
  refine ⟨?_, ?_⟩
  · have := hs.comp_injective hinj
    simpa [hq1, Function.comp_def, ← pow_mul, norm_pow] using this
  · have hk : ∀ k ∈ Finset.range N, HasSum (fun n ↦ a n * ζ ^ (k * n) * q ^ n)
        (q ^ (N * m) * f τ) := by
      intro k _
      have hτk := (hT ((k : ℝ) +ᵥ τ) (by rw [im_vadd_nat]; exact hτ)).2
      rw [qParam_vadd_nat, periodic_nat hper] at hτk
      have hz : (ζ ^ k * q) ^ (N * m) = q ^ (N * m) := by
        rw [mul_pow, ← pow_mul, show k * (N * m) = N * (k * m) by ring, pow_mul,
          (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one, one_pow, one_mul]
      rw [hz] at hτk
      have e : (fun n ↦ a n * ζ ^ (k * n) * q ^ n) = fun n ↦ a n * (ζ ^ k * q) ^ n := by
        funext n; rw [mul_pow, ← pow_mul]; ring
      rw [e]; exact hτk
    have hsum := hasSum_sum hk
    have e1 : ∀ n, ∑ k ∈ Finset.range N, a n * ζ ^ (k * n) * q ^ n =
        a n * q ^ n * (if N ∣ n then (N : ℂ) else 0) := by
      intro n
      rw [← sum_zeta_pow N n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_mul]; ring
    simp_rw [e1, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hsupp : ∀ x ∉ Set.range (fun n : ℕ ↦ N * n),
        a x * q ^ x * (if N ∣ x then (N : ℂ) else 0) = 0 := by
      intro x hx
      have : ¬ N ∣ x := fun ⟨c, hc⟩ ↦ hx ⟨c, hc.symm⟩
      simp [this]
    have hs2 := (hinj.hasSum_iff hsupp).mpr hsum
    have hs3 := hs2.mul_left (N : ℂ)⁻¹
    rw [hq1]
    have hs4 := hs3
    have e2 : (fun n : ℕ ↦ (N : ℂ)⁻¹ * ((fun x ↦ a x * q ^ x * if N ∣ x then (N : ℂ) else 0) ∘
        (fun n : ℕ ↦ N * n)) n) = fun n ↦ a (N * n) * (q ^ N) ^ n := by
      funext n
      simp only [Function.comp_def, dvd_mul_right, ite_true, ← pow_mul]
      field_simp
    have e3 : (N : ℂ)⁻¹ * ((N : ℂ) * (q ^ (N * m) * f τ)) = (q ^ N) ^ m * f τ := by
      rw [← pow_mul]; field_simp
    rw [e2, e3] at hs4
    exact hs4

/-- Dropping a vanishing leading coefficient lowers the pole order. -/
theorem HasQExp.of_coeff_zero {N M : ℕ} {a : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasQExp A N (M + 1) a f) (ha : a 0 = 0) : HasQExp A N M (fun n ↦ a (n + 1)) f := by
  obtain ⟨hA, T, hT⟩ := h
  refine ⟨fun n ↦ hA _, T, fun τ hτ ↦ ?_⟩
  obtain ⟨hs, hsum⟩ := hT τ hτ
  set q := Function.Periodic.qParam N τ with hq
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨?_, ?_⟩
  · have := ((summable_nat_add_iff 1).mpr hs).mul_right ‖q‖⁻¹
    refine this.congr fun n ↦ ?_
    simp only [pow_succ]
    field_simp
  · have := (hasSum_nat_add_iff' 1 |>.mpr hsum)
    simp only [Finset.range_one, Finset.sum_singleton, ha, zero_mul, sub_zero] at this
    have := this.mul_left q⁻¹
    have e1 : (fun n ↦ a (n + 1) * q ^ n) = fun i ↦ q⁻¹ * (a (i + 1) * q ^ (i + 1)) := by
      funext i; rw [pow_succ]; field_simp
    have e2 : q ^ M * f τ = q⁻¹ * (q ^ (M + 1) * f τ) := by rw [pow_succ]; field_simp
    change HasSum (fun n ↦ a (n + 1) * q ^ n) (q ^ M * f τ)
    rw [e1, e2]; exact this

/-- A holomorphic `SL(2, ℤ)`-invariant function with a `q`-expansion without pole is constant. -/
theorem exists_const_of_hasQExp_zero {a : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (h : HasQExp A 1 0 a f) : ∃ c, ∀ τ, f τ = c := by
  have hb : IsBoundedAtImInfty f := by
    exact ((h.tendsto one_pos).isBigO_one ℝ).congr_left fun τ ↦ by simp
  have hslash : ∀ γ : SL(2, ℤ), f ∣[(0 : ℤ)] γ = f := fun γ ↦ by
    ext τ
    simpa [ModularForm.SL_slash_apply] using hinv γ τ
  let F : ModularForm 𝒮ℒ 0 :=
    { toFun := f
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hslash γ
      holo' := hf
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hslash]; exact hb }
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const F
  exact ⟨c, fun τ ↦ congrFun hc τ⟩

/-- **Holomorphic modular functions with `q`-expansion over `A` are polynomials over `A` in `j`.**
If `f` is holomorphic and `SL(2, ℤ)`-invariant with `q^m f = ∑ aₙ qⁿ` near `i∞`, `aₙ ∈ A`, then
`f = P(j)` for some `P ∈ A[X]` of degree `≤ m` whose coefficient of `X^m` is `a₀`. -/
theorem exists_polynomial_jFun {m : ℕ} {a : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (h : HasQExp A 1 m a f) :
    ∃ P : A[X], P.natDegree ≤ m ∧ (P.coeff m : ℂ) = a 0 ∧
      ∀ τ, f τ = (P.map A.subtype).eval (jFun τ) := by
  induction m generalizing a f with
  | zero =>
    obtain ⟨c, hc⟩ := exists_const_of_hasQExp_zero hf hinv h
    have ha : a 0 = c := by
      have h1 := h.tendsto one_pos
      have h2 : Filter.Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ 0 * f τ)
          atImInfty (nhds c) := by
        simp only [pow_zero, one_mul, hc]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    refine ⟨Polynomial.C ⟨a 0, h.1 0⟩, by simp, by simp, fun τ ↦ ?_⟩
    simp [hc, ha]
  | succ m ih =>
    obtain ⟨c, hc, hc0⟩ := exists_hasQExp_jFun
    obtain ⟨d, hd, hd0⟩ := hc.pow (m + 1)
    have hd' := (hd.mono (bot_le : (⊥ : Subring ℂ) ≤ A)).const_mul (h.1 0)
    rw [one_mul] at hd'
    have hg := h.sub hd'
    have hg0 : (a - a 0 • d) 0 = 0 := by simp [hd0, hc0]
    have hg' := hg.of_coeff_zero hg0
    have hjm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ a 0 * (jFun ^ (m + 1)) τ) := by
      exact (mdifferentiable_jFun.pow (m + 1)).const_smul (a 0)
    obtain ⟨P, hP1, hP2, hP3⟩ := ih (hf.sub hjm)
      (fun γ τ ↦ by simp only [Pi.sub_apply, Pi.pow_apply, hinv, jFun_smul]) hg'
    refine ⟨P + Polynomial.C ⟨a 0, h.1 0⟩ * X ^ (m + 1), ?_, ?_, fun τ ↦ ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (hP1.trans (by omega)) ?_)
      exact (natDegree_C_mul_X_pow_le _ _)
    · have : P.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
    · have := hP3 τ
      simp only [Pi.sub_apply] at this
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        map_X, eval_add, eval_mul, eval_C, eval_pow, eval_X, ← this]
      simp

end RamanujanPetersson.Kronecker
