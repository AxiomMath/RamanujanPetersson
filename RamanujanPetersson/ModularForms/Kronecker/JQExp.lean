module

public import RamanujanPetersson.ModularForms.Kronecker.JFunction
public import RamanujanPetersson.ModularForms.Kronecker.QExp

/-!
# The `q`-expansion of `j` has integer coefficients

`j(τ) = q⁻¹ + 744 + 196884 q + …`: there are integers `cₙ` with `c₀ = 1` and `q j(τ) = ∑ₙ cₙ qⁿ`
near `i∞`, absolutely convergent (`q = exp(2πiτ)`). Here `Δ = q u` with `u = ∏ₙ (1 - qⁿ)²⁴` (`uF`)
and `q j = E₄³ / u` (`wF`); the `q`-expansions of `E₄`, `u` and `q j` have integer coefficients and
constant term `1`.

## Main definitions

* `IntTaylor`: having integer Taylor coefficients at `0`.
* `etaProd`: the function `q ↦ ∏' i, (1 - q^(i+1))^24` on the unit disc.
* `uF`, `wF`: `Δ / q` and `q j` as functions on `ℍ`.

## Main results

* `exists_hasQExp_jFun`: `q j(τ) = ∑ₙ cₙ qⁿ` near `i∞` with `cₙ ∈ ℤ` and `c₀ = 1`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Kronecker

open Filter Topology Polynomial Metric

/-- `f` has integer Taylor coefficients at `0`. -/
def IntTaylor (f : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, ∃ m : ℤ, ((n.factorial : ℂ))⁻¹ * iteratedDeriv n f 0 = m

/-- Iterated derivatives at `0` converge under locally uniform convergence of holomorphic functions
on the unit disc (Weierstrass). -/
theorem tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 1))
    (h : TendstoLocallyUniformlyOn F g l (ball 0 1)) (n : ℕ) :
    Tendsto (fun i ↦ iteratedDeriv n (F i) 0) l (𝓝 (iteratedDeriv n g 0)) := by
  induction n generalizing F g with
  | zero => simpa using h.tendsto_at (mem_ball_self one_pos)
  | succ n ih =>
    simp_rw [iteratedDeriv_succ']
    exact ih (F := fun i ↦ deriv (F i)) (g := deriv g)
      (fun i ↦ (hF i).deriv isOpen_ball) (h.deriv (.of_forall hF) isOpen_ball)

/-- A locally uniform limit (along a nontrivial filter) of functions with integer Taylor
coefficients has integer Taylor coefficients. -/
theorem IntTaylor.of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 1))
    (hint : ∀ i, IntTaylor (F i)) (h : TendstoLocallyUniformlyOn F g l (ball 0 1)) :
    IntTaylor g := by
  intro n
  have ht := (tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn hF h n).const_mul
    ((n.factorial : ℂ))⁻¹
  have hc : IsClosed (Set.range ((↑) : ℤ → ℂ)) := Complex.isClosed_range_intCast
  obtain ⟨m, hm⟩ := hc.mem_of_tendsto ht
    (.of_forall fun i ↦ by obtain ⟨m, hm⟩ := hint i n; exact ⟨m, hm.symm⟩)
  exact ⟨m, hm.symm⟩

/-- Integer polynomials have integer Taylor coefficients. -/
theorem intTaylor_polynomial (p : ℤ[X]) :
    IntTaylor (fun q ↦ (p.map (Int.castRingHom ℂ)).eval q) := by
  intro n
  set p' := p.map (Int.castRingHom ℂ)
  have key : ∀ n : ℕ, iteratedDeriv n (fun q ↦ p'.eval q) =
      fun q ↦ (derivative^[n] p').eval q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext q
      simp [Function.iterate_succ_apply', Polynomial.deriv]
  refine ⟨p.coeff n, ?_⟩
  rw [key]
  change _ * (eval 0 _) = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [p', Nat.descFactorial_self, Nat.factorial_ne_zero]

/-- The partial products `∏_{i ∈ I} (1 - q^(i+1))^k` converge locally uniformly on the unit disc to
`∏' i, (1 - q^(i+1))^k`. -/
theorem tendstoLocallyUniformlyOn_prod_one_sub_pow_pow (k : ℕ) :
    TendstoLocallyUniformlyOn (fun (I : Finset ℕ) (q : ℂ) ↦ ∏ i ∈ I, (1 - q ^ (i + 1)) ^ k)
      (fun q ↦ ∏' i : ℕ, (1 - q ^ (i + 1)) ^ k) atTop (ball 0 1) := by
  have h1 := ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hc : ContinuousOn (fun q : ℂ ↦ ∏' i : ℕ, (1 - q ^ (i + 1))) (ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have h2 : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun (I : Finset ℕ) (q : ℂ) ↦ (∏ i ∈ I, (1 - q ^ (i + 1))) ^ k)
      (fun q ↦ (∏' i : ℕ, (1 - q ^ (i + 1))) ^ k) atTop (ball 0 1) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      exact fun _ _ ↦ tendsto_const_uniformity
    | succ k ih =>
      simp_rw [pow_succ]
      exact ih.mul₀ h1 (hc.pow k) hc
  have h3 := h2 k
  simp only [← Finset.prod_pow] at h3
  refine h3.congr_right fun q hq ↦ ?_
  exact ((ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow k).symm

/-- The analytic function `q ↦ ∏' i, (1 - q^(i+1))^24`, so that `Δ = q · etaProd q`. -/
def etaProd (q : ℂ) : ℂ := ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24

/-- `etaProd 0 = 1`. -/
theorem etaProd_zero : etaProd 0 = 1 := by simp [etaProd]

/-- `etaProd` is holomorphic on the unit disc. -/
theorem differentiableOn_etaProd : DifferentiableOn ℂ etaProd (ball 0 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow_pow 24

/-- `q ↦ ∏' i, (1 - q^(i+1))^24` has integer Taylor coefficients at `0`. -/
theorem intTaylor_etaProd : IntTaylor etaProd := by
  have hpoly : ∀ I : Finset ℕ, (fun q : ℂ ↦ ∏ i ∈ I, (1 - q ^ (i + 1)) ^ 24) =
      fun q ↦ ((∏ i ∈ I, (1 - (X : ℤ[X]) ^ (i + 1)) ^ 24).map (Int.castRingHom ℂ)).eval q := by
    intro I; ext q; simp [Polynomial.map_prod, Polynomial.eval_prod]
  refine IntTaylor.of_tendstoLocallyUniformlyOn (l := atTop)
    (F := fun (I : Finset ℕ) (q : ℂ) ↦ ∏ i ∈ I, (1 - q ^ (i + 1)) ^ 24) (fun I ↦ ?_) (fun I ↦ ?_)
    (tendstoLocallyUniformlyOn_prod_one_sub_pow_pow 24)
  · rw [hpoly I]; exact (Polynomial.differentiable _).differentiableOn
  · have := intTaylor_polynomial (∏ i ∈ I, (1 - (X : ℤ[X]) ^ (i + 1)) ^ 24)
    rwa [← hpoly I] at this

open UpperHalfPlane ModularForm EisensteinSeries Function
open scoped Manifold
open scoped MatrixGroups

/-- `Δ / q` as a function on `ℍ`: `τ ↦ ∏' i, (1 - q^(i+1))^24` with `q = 𝕢 1 τ`. -/
def uF (τ : ℍ) : ℂ := etaProd (Periodic.qParam 1 τ)

/-- `Δ(τ) = q · uF τ` with `q = exp(2πiτ)`. -/
theorem discriminant_eq_qParam_mul (τ : ℍ) :
    ModularForm.discriminant τ = Periodic.qParam 1 τ * uF τ := by
  rw [ModularForm.discriminant_eq_q_prod]; rfl

/-- `uF τ ≠ 0`. -/
theorem uF_ne_zero (τ : ℍ) : uF τ ≠ 0 := fun h ↦
  ModularForm.discriminant_ne_zero τ (by rw [discriminant_eq_qParam_mul, h, mul_zero])

/-- `uF` is `1`-periodic. -/
theorem periodic_uF : Function.Periodic (uF ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  simp only [uF]
  congr 1
  simp [Periodic.qParam, mul_add, Complex.exp_add]

/-- `uF` is holomorphic on `ℍ`. -/
theorem mdifferentiable_uF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) uF := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have : DifferentiableOn ℂ (fun z : ℂ ↦ etaProd (Periodic.qParam 1 z)) {z | 0 < z.im} :=
    differentiableOn_etaProd.comp Periodic.differentiable_qParam.differentiableOn
      fun z hz ↦ by simpa using Periodic.norm_qParam_lt_one one_pos hz
  refine this.congr fun z hz ↦ ?_
  simp [uF, ofComplex_apply_of_im_pos hz]

/-- `uF τ → 1` as `Im τ → ∞`. -/
theorem tendsto_uF : Tendsto uF atImInfty (𝓝 1) :=
  ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow

/-- `uF` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_uF : IsBoundedAtImInfty uF :=
  tendsto_uF.isBigO_one ℝ

/-- The cusp function of `uF` (of period `1`) agrees with `etaProd` on the unit disc. -/
theorem cuspFunction_uF_eqOn : Set.EqOn (cuspFunction 1 uF) etaProd (ball 0 1) := by
  have hA := analyticAt_cuspFunction_zero one_pos periodic_uF mdifferentiable_uF
    isBoundedAtImInfty_uF
  have hne : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → cuspFunction 1 uF q = etaProd q := by
    intro q hq hq0
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq0
    simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq0,
      ofComplex_apply_of_im_pos him, uF, Periodic.qParam_right_inv one_ne_zero hq0]
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    have hP : ContinuousAt etaProd 0 :=
      differentiableOn_etaProd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)
    have h1 : Tendsto (cuspFunction 1 uF) (𝓝[≠] 0) (𝓝 (etaProd 0)) :=
      (hP.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) one_pos),
          self_mem_nhdsWithin] with x hx hx0
        exact (hne x hx.2 hx0).symm)
    exact tendsto_nhds_unique (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h1
  · exact hne q hq hq0

/-- The `q`-expansion coefficients of `uF` are integers. -/
theorem exists_intCast_coeff_qExpansion_uF (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 uF).coeff n = m := by
  have h : cuspFunction 1 uF =ᶠ[𝓝 0] etaProd :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) cuspFunction_uF_eqOn
  rw [qExpansion_coeff, h.iteratedDeriv_eq]
  exact intTaylor_etaProd n

/-- The constant term of the `q`-expansion of `uF` is `1`. -/
theorem qExpansion_uF_coeff_zero : (qExpansion 1 uF).coeff 0 = 1 := by
  have h : cuspFunction 1 uF =ᶠ[𝓝 0] etaProd :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) cuspFunction_uF_eqOn
  simp [qExpansion_coeff, h.iteratedDeriv_eq, etaProd_zero]

/-- `E₄³ / (Δ / q) = q j`. -/
def wF (τ : ℍ) : ℂ := E₄ τ ^ 3 / uF τ

/-- `wF τ = q · j(τ)` with `q = exp(2πiτ)`. -/
theorem wF_eq (τ : ℍ) : wF τ = Periodic.qParam 1 τ * jFun τ := by
  have := Periodic.qParam_ne_zero (h := 1) (τ : ℂ)
  simp only [wF, jFun, discriminant_eq_qParam_mul]
  field_simp [uF_ne_zero τ]

/-- `wF` is `1`-periodic. -/
theorem periodic_wF : Function.Periodic (wF ∘ ofComplex) 1 := by
  have hE := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  intro z
  have h1 := hE z
  have h2 := periodic_uF z
  simp only [comp_apply, Complex.ofReal_one] at h1 h2 ⊢
  simp only [wF, h1, h2]

/-- `wF` is holomorphic on `ℍ`. -/
theorem mdifferentiable_wF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) wF := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hE := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have hU := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_uF
  exact (hE.pow 3).div hU fun z hz ↦ uF_ne_zero (ofComplex z)

/-- `wF τ → 1` as `Im τ → ∞`. -/
theorem tendsto_wF : Tendsto wF atImInfty (𝓝 1) := by
  have := ((tendsto_E_atImInfty (k := 4)).pow 3).div tendsto_uF one_ne_zero
  rw [one_pow, div_one] at this
  exact this.congr fun τ ↦ by simp [wF]

/-- `wF` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_wF : IsBoundedAtImInfty wF :=
  tendsto_wF.isBigO_one ℝ

/-- `E₄³ = wF · uF` as functions on `ℍ`. -/
theorem coe_E₄_pow_three : ((E₄ : ℍ → ℂ) ^ 3) = wF * uF := by
  ext τ
  simp [wF, uF_ne_zero τ]

/-- `B₄ = -1/30`. -/
theorem bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four,
    div_eq_mul_inv, neg_one_mul]

/-- The `q`-expansion coefficients of `E₄` are integers. -/
theorem exists_intCast_coeff_qExpansion_E₄ (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 E₄).coeff n = m := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, by simp [E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩]⟩
  · refine ⟨240 * ArithmeticFunction.sigma 3 n, ?_⟩
    have := E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ n
    simp only [hn, ite_false, bernoulli_four_eq] at this
    rw [E₄, this]
    push_cast
    norm_num

/-- A power series over `ℂ` with integer coefficients is the image of a power series over `ℤ`. -/
theorem exists_map_of_intCast_coeff (p : PowerSeries ℂ) (h : ∀ n, ∃ m : ℤ, p.coeff n = m) :
    ∃ p' : PowerSeries ℤ, p'.map (Int.castRingHom ℂ) = p := by
  choose f hf using h
  refine ⟨PowerSeries.mk f, ?_⟩
  ext n
  simp [hf]

/-- The cube of the `q`-expansion of `E₄` is the product of the `q`-expansions of `wF` and `uF`. -/
theorem qExpansion_E₄_pow_three :
    (qExpansion 1 E₄) ^ 3 = qExpansion 1 wF * qExpansion 1 uF := by
  have hw := analyticAt_cuspFunction_zero one_pos periodic_wF mdifferentiable_wF
    isBoundedAtImInfty_wF
  have hu := analyticAt_cuspFunction_zero one_pos periodic_uF mdifferentiable_uF
    isBoundedAtImInfty_uF
  have h3 := ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 3
  rw [ModularForm.coe_pow] at h3
  rw [← h3, coe_E₄_pow_three, UpperHalfPlane.qExpansion_mul hw hu]

/-- The `q`-expansion coefficients of `wF` are integers. -/
theorem exists_intCast_coeff_qExpansion_wF (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 wF).coeff n = m := by
  obtain ⟨e, he⟩ := exists_map_of_intCast_coeff _ exists_intCast_coeff_qExpansion_E₄
  obtain ⟨u, hu⟩ := exists_map_of_intCast_coeff _ exists_intCast_coeff_qExpansion_uF
  have hu0 : PowerSeries.constantCoeff u = 1 := by
    have := qExpansion_uF_coeff_zero
    rw [← hu, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    simpa using this
  have hu1 : u * PowerSeries.invOfUnit u 1 = 1 :=
    PowerSeries.mul_invOfUnit u 1 (by simpa using hu0)
  have hne : qExpansion 1 uF ≠ 0 := fun h ↦ by
    have := qExpansion_uF_coeff_zero
    simp [h] at this
  have key : (e ^ 3 * PowerSeries.invOfUnit u 1).map (Int.castRingHom ℂ) = qExpansion 1 wF := by
    refine mul_right_cancel₀ hne ?_
    rw [← qExpansion_E₄_pow_three, ← he, ← hu, ← map_pow, ← map_mul, mul_assoc, mul_comm _ u,
      hu1, mul_one]
  refine ⟨(e ^ 3 * PowerSeries.invOfUnit u 1).coeff n, ?_⟩
  rw [← key, PowerSeries.coeff_map]
  simp

/-- The constant term of the `q`-expansion of `wF` is `1`. -/
theorem qExpansion_wF_coeff_zero : (qExpansion 1 wF).coeff 0 = 1 := by
  have h := congrArg (PowerSeries.constantCoeff) qExpansion_E₄_pow_three
  simp only [map_pow, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩] at h
  rw [qExpansion_uF_coeff_zero] at h
  simpa using h.symm

/-- **The `q`-expansion of `j`**: integer coefficients, leading coefficient `1` at `q⁻¹`. -/
theorem exists_hasQExp_jFun :
    ∃ c : ℕ → ℂ, HasQExp (⊥ : Subring ℂ) 1 1 c jFun ∧ c 0 = 1 := by
  refine ⟨fun n ↦ (qExpansion 1 wF).coeff n, ⟨fun n ↦ ?_, 0, fun τ _ ↦ ?_⟩,
    qExpansion_wF_coeff_zero⟩
  · obtain ⟨m, hm⟩ := exists_intCast_coeff_qExpansion_wF n
    exact Subring.mem_bot.2 ⟨m, hm.symm⟩
  · have hs := UpperHalfPlane.hasSum_qExpansion one_pos periodic_wF mdifferentiable_wF
      isBoundedAtImInfty_wF τ
    constructor
    · simpa [norm_smul] using hs.summable.norm
    · rw [wF_eq] at hs
      simpa [smul_eq_mul] using hs

end RamanujanPetersson.Kronecker
