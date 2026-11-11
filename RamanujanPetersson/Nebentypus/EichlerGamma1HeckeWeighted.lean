module

public import RamanujanPetersson.Nebentypus.EichlerGamma1HeckeCoset
public import RamanujanPetersson.Nebentypus.EichlerGamma1SPoly
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Hecke

/-!
# The Hecke operator `T_p^∞` on the Eichler family of a form with nebentypus

Let `f` be a cusp form for `Γ₁(N)` with nebentypus `χ` which is a `T_p`-eigenform with eigenvalue
`c` for a prime `p ∤ N`. Permuting the representatives `[[a, b], [0, p/a]]` of
`T_p^∞ = heckeInfty p` by the Hermite normal form contributes the factor `χ(p/a)⁻¹` on each coset,
so `T_p^∞` acts on the Eichler family `eichFam₁ N w f` by the scalar `χ(p)⁻¹ c`.

## Main results

* `hecke_qexp_eigen_gamma1_weighted`: the `T_p`-eigenrelation of `f` weighted by `χ(p)⁻¹`.
* `algActF_heckeInfty_eichFam₁`: `T_p^∞` acts on `eichFam₁ N w f` by `χ(p)⁻¹ c`.
* `Fm₁_hecke`: `T_p^∞` acts on the masked family `Fm₁ f` by `χ(p)⁻¹ c`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset CongruenceSubgroup UpperHalfPlane
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4 MeasureTheory Set
open scoped MatrixGroups ModularForm

/-- `1` is a strict period of `Γ₁(N)`: translation by `1` lies in `Γ₁(N)`. -/
theorem one_mem_strictPeriods_gamma1 (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  have hT : Matrix.SpecialLinearGroup.mapGL ℝ (slT_an2 1) =
      Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) := by
    ext i j
    change (((slT_an2 1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) i j = _
    fin_cases i <;> fin_cases j <;> simp [slT_an2]
  rw [← hT]
  refine Subgroup.mem_map_of_mem _ ?_
  rw [Gamma1_mem]
  simp [slT_an2]

private theorem chi_p_ne_zero {N p : ℕ} [NeZero N] [Fact p.Prime]
    (hpN : ¬ p ∣ N) (χ : DirichletCharacter ℂ N) : χ p ≠ 0 := by
  have hu : IsUnit ((p : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).2
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN)
  exact (hu.map χ).ne_zero

/-- If `f` is a `T_p`-eigenform with eigenvalue `c` for a prime `p ∤ N`, then for `z ∈ ℍ`,
`χ(p)⁻¹ (1/p) ∑_{b < p} f((z + b)/p) + p^(k-1) f(pz) = χ(p)⁻¹ c f(z)`. -/
theorem hecke_qexp_eigen_gamma1_weighted (N : ℕ) [NeZero N] (k : ℤ)
    {χ : DirichletCharacter ℂ N} (f : NebentypusCuspForm N k χ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ)
    (he : IsHeckeEigenformAtχ f p c) (z : ℍ) :
    ((χ p)⁻¹ * ((1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
        f.toCuspForm (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ))))) +
      (p : ℂ) ^ (k - 1) *
        f.toCuspForm (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + ((0 : ℕ) : ℂ)) /
          ((1 : ℕ) : ℂ))) =
      (χ p)⁻¹ * c * f.toCuspForm z := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hχ : χ p ≠ 0 := chi_p_ne_zero hpN χ
  have hF : ∀ w : ℍ, HasSum (fun n => (qExpansion 1 (⇑f.toCuspForm)).coeff n *
      Function.Periodic.qParam 1 (w : ℂ) ^ n) (f.toCuspForm w) :=
    fun w => ModularForm.hasSum_qExpansion f.toCuspForm one_pos
      (one_mem_strictPeriods_gamma1 N) w
  have h1 := RamanujanPetersson.hasSum_hecke_piece
    (fun n => (qExpansion 1 (⇑f.toCuspForm)).coeff n) (⇑f.toCuspForm) hF
    1 p one_pos hp z
  have h2 := RamanujanPetersson.hasSum_hecke_piece
    (fun n => (qExpansion 1 (⇑f.toCuspForm)).coeff n) (⇑f.toCuspForm) hF
    p 1 hp one_pos z
  have h3 := (h1.mul_left ((χ p)⁻¹ * (1 / (p : ℂ)))).add
    (h2.mul_left ((p : ℂ) ^ (k - 1)))
  have h4 := (hF z).mul_left ((χ p)⁻¹ * c)
  have h3' := h3
  simp only [mul_assoc] at h3'
  have h5 : HasSum (fun n => ((χ p)⁻¹ * c) *
      ((qExpansion 1 (⇑f.toCuspForm)).coeff n *
        Function.Periodic.qParam 1 (z : ℂ) ^ n))
      ((χ p)⁻¹ * ((1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
          f.toCuspForm (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ)))) +
        (p : ℂ) ^ (k - 1) * ∑ b ∈ Finset.range 1,
          f.toCuspForm (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + (b : ℂ)) /
            ((1 : ℕ) : ℂ)))) := by
    refine Eq.mp (congrArg (fun F => HasSum F _) ?_) h3'
    funext n
    have hn := he n
    simp only [coeffχ, RamanujanPeterssonNebentypus.coeff] at hn
    by_cases hpn : p ∣ n
    · simp only [hpn, ite_true, one_dvd, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      field_simp [hχ]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
    · simp only [hpn, ite_false, one_dvd, ite_true, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      field_simp [hχ]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
  have h6 := h5.unique h4
  simpa [Finset.sum_range_one] using h6

/-- If `σ₁₁ · d ≡ 1 (mod N)`, then `χ(σ₁₁) = χ(d)⁻¹`. -/
theorem chi_lowerRight_eq_inv {N : ℕ} (χ : DirichletCharacter ℂ N)
    (σ : SL(2, ℤ)) (d : ℕ)
    (h : (((σ 1 1 : ℤ) : ZMod N) * (d : ZMod N) = 1)) :
    χ (((σ 1 1 : ℤ) : ZMod N)) = (χ (d : ZMod N))⁻¹ := by
  have hm := congrArg χ h
  simp only [map_mul, map_one] at hm
  exact eq_inv_of_mul_eq_one_left hm

/-- For a cusp form `f` with nebentypus `χ`: if `γx M = σ M' γy` with `σ ∈ Γ₀(N)`, `det M ≠ 0` and
`det M' > 0`, then `(f ∣ γx) ∣ M = χ(σ₁₁) • ((f ∣ M') ∣ γy)`. -/
theorem slash_term_gamma1_weighted (N : ℕ) [NeZero N] (k : ℤ)
    {χ : DirichletCharacter ℂ N} (f : NebentypusCuspForm N k χ)
    (γx γy σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 N)
    (M M' : Mat2) (hM : M.det ≠ 0) (hM' : 0 < M'.det)
    (h : (γx : Mat2) * M = (σ : Mat2) * M' * (γy : Mat2)) :
    ((⇑f.toCuspForm ∣[k] γx) ∣[k] glM_an2 M) =
      χ (((σ 1 1 : ℤ) : ZMod N)) •
        ((⇑f.toCuspForm ∣[k] glM_an2 M') ∣[k] γy) := by
  have hdet : ∀ g : SL(2, ℤ), (g : Mat2).det ≠ 0 := fun g => by simp
  have hσ' : ⇑f.toCuspForm ∣[k] glM_an2 (σ : Mat2) =
      χ (((σ 1 1 : ℤ) : ZMod N)) • ⇑f.toCuspForm := by
    rw [glM_an2_sl]
    exact f.nebentypus σ hσ
  have hscalar : UpperHalfPlane.σ (glM_an2 M') =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left]
    rw [det_glM_an2 M' hM'.ne']
    exact_mod_cast hM'
  rw [ModularForm.SL_slash f.toCuspForm, ModularForm.SL_slash,
    ← glM_an2_sl, ← glM_an2_sl,
    ← SlashAction.slash_mul, ← glM_an2_mul _ _ (hdet _) hM, h,
    glM_an2_mul _ _ (by rw [Matrix.det_mul]; exact mul_ne_zero (hdet _) hM'.ne') (hdet _),
    glM_an2_mul _ _ (hdet _) hM'.ne', SlashAction.slash_mul,
    SlashAction.slash_mul, hσ', ModularForm.smul_slash, hscalar]
  have hscalarY : UpperHalfPlane.σ (glM_an2 (γy : Mat2)) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left]
    rw [det_glM_an2 (γy : Mat2) (hdet γy)]
    simp
  rw [ModularForm.smul_slash, hscalarY]
  rfl

/-- Let `f` be a `T_p`-eigenform with eigenvalue `c` for a prime `p ∤ N`, `y` a primitive row, and
`x i` primitive rows with `x i · [[a, b], [0, p/a]] = y` for the representatives `i = (a, b)` of
`T_p^∞`. Then `∑_i ((f ∣ liftSL N (x i)) ∣ [[a, b], [0, p/a]])(τ)` equals
`χ(p)⁻¹ c (f ∣ liftSL N y)(τ)`. -/
theorem sum_slash_coset_gamma1_weighted (N : ℕ) [NeZero N] (k : ℤ)
    {χ : DirichletCharacter ℂ N} (f : NebentypusCuspForm N k χ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ)
    (he : IsHeckeEigenformAtχ f p c) (y : PVec N)
    (hy : addOrderOf y = N) (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y) (τ : ℍ) :
    ∑ i ∈ idx_an2 p,
      ((⇑f.toCuspForm ∣[k] liftSL N (x i)) ∣[k]
        glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      (χ p)⁻¹ * c * (⇑f.toCuspForm ∣[k] liftSL N y) τ := by
  have hpp : p.Prime := Fact.out
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hex : ∀ i ∈ idx_an2 p,
      ∃ (σ : SL(2, ℤ)) (j : Σ _ : ℕ, ℕ),
        σ ∈ Gamma0 N ∧ j ∈ idx_an2 p ∧
        ((liftSL N (x i) : SL(2, ℤ)) : Mat2) * upM_an2 i.1 i.2 (p / i.1) =
          (σ : Mat2) * upM_an2 j.1 j.2 (p / j.1) *
            ((liftSL N y : SL(2, ℤ)) : Mat2) ∧
        (((σ 1 1 : ℤ) : ZMod N) * ((p / j.1 : ℕ) : ZMod N) = 1) := by
    intro i hi
    obtain ⟨σ0, a', b', hσ, ha', hb', h, hd⟩ :=
      exists_coset_an2_with_lowerRight N p hpN y (x i) hy (hx i hi).1
        i.1 i.2 (hmem i hi).1 (hmem i hi).2 (hx i hi).2
    exact ⟨σ0, ⟨a', b'⟩, hσ,
      (mem_idx_an2 p a' b' hpp.pos).2 ⟨ha', hb'⟩, h, hd⟩
  choose! σ ψ hσ hψ hh hd using hex
  have hdet : ∀ a b, a ∣ p → (upM_an2 a b (p / a)).det ≠ 0 := fun a b ha => by
    rw [det_upM_an2 p a b ha]
    exact_mod_cast hpp.ne_zero
  have hdetpos : ∀ a b, a ∣ p → 0 < (upM_an2 a b (p / a)).det := fun a b ha => by
    rw [det_upM_an2 p a b ha]
    exact_mod_cast hpp.pos
  have step1 : ∀ i ∈ idx_an2 p,
      ((⇑f.toCuspForm ∣[k] liftSL N (x i)) ∣[k]
        glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      (χ ((p / (ψ i).1 : ℕ) : ZMod N))⁻¹ *
        (((⇑f.toCuspForm ∣[k]
          glM_an2 (upM_an2 (ψ i).1 (ψ i).2 (p / (ψ i).1))) ∣[k]
            liftSL N y) τ) := by
    intro i hi
    have hj := hmem (ψ i) (hψ i hi)
    have ht := congrFun (slash_term_gamma1_weighted N k f _ _ (σ i) (hσ i hi) _ _
      (hdet _ _ (hmem i hi).1) (hdetpos _ _ hj.1) (hh i hi)) τ
    rw [chi_lowerRight_eq_inv χ (σ i) (p / (ψ i).1) (hd i hi)] at ht
    simpa [Pi.smul_apply, smul_eq_mul] using ht
  rw [Finset.sum_congr rfl step1]
  have hinj : Set.InjOn ψ (idx_an2 p) := by
    intro i hi j hj hij
    have hi' := hmem i hi
    have hj' := hmem j hj
    have hci := coset_inj_an2 N p (x i) (x j) y i.1 i.2 j.1 j.2
      (ψ i).1 (ψ i).2 hi'.1 hi'.2 hj'.1 hj'.2 hpp.pos
      (σ i) (σ j) (hh i hi) (by rw [hij]; exact hh j hj)
    obtain ⟨a, b⟩ := i
    obtain ⟨a₂, b₂⟩ := j
    simp only at hci
    obtain ⟨rfl, rfl⟩ := hci
    rfl
  have himg : (idx_an2 p).image ψ = idx_an2 p :=
    Finset.eq_of_subset_of_card_le (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact hψ i hi) (by rw [Finset.card_image_of_injOn hinj])
  rw [← Finset.sum_image (f := fun j : Σ _ : ℕ, ℕ =>
      (χ ((p / j.1 : ℕ) : ZMod N))⁻¹ *
        (((⇑f.toCuspForm ∣[k]
          glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k] liftSL N y) τ)) hinj,
    himg]
  have hweighted :
      ∑ j ∈ idx_an2 p, (χ ((p / j.1 : ℕ) : ZMod N))⁻¹ •
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) =
      ((χ p)⁻¹ * c) • (⇑f.toCuspForm : ℍ → ℂ) := by
    funext v
    have H := hecke_qexp_eigen_gamma1_weighted N k f p hpN c he v
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    unfold idx_an2
    rw [Finset.sum_sigma, hpp.divisors, Finset.sum_pair hpp.one_lt.ne]
    simp only [Nat.div_one, Nat.div_self hpp.pos, Finset.range_one,
      Finset.sum_singleton, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_one, map_one, inv_one, one_mul]
    have hterm : ∀ a b, a ∣ p →
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 a b (p / a))) v =
          f.toCuspForm
              (ofComplex (((a : ℕ) * (v : ℂ) + (b : ℂ)) /
                ((p / a : ℕ) : ℂ))) *
            (p : ℂ) ^ (k - 1) * ((p / a : ℕ) : ℂ) ^ (-k) := by
      intro a b ha
      rw [slash_upM_an2 k _ p a b ha hpp.pos,
        glM_smul_eq_ofComplex_an2]
      · simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01,
          Int.cast_natCast]
      · rw [det_upM_an2 p a b ha]
        exact_mod_cast hpp.pos
    have h1 : ∀ b : ℕ,
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 1 b p)) v =
          (1 / (p : ℂ)) * f.toCuspForm
            (ofComplex (((1 : ℕ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) := by
      intro b
      have ht := hterm 1 b (one_dvd p)
      rw [Nat.div_one] at ht
      rw [ht, mul_assoc]
      have hz : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) = 1 / p := by
        rw [← zpow_add₀ hp0]
        have : (k - 1) + -k = -1 := by ring
        rw [this]
        simp
      rw [hz]
      ring
    have h2 :
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 p 0 1)) v =
          (p : ℂ) ^ (k - 1) * f.toCuspForm
            (ofComplex ((((p : ℕ) : ℂ) * (v : ℂ) + ((0 : ℕ) : ℂ)) /
              ((1 : ℕ) : ℂ))) := by
      have ht := hterm p 0 dvd_rfl
      rw [Nat.div_self hpp.pos] at ht
      rw [ht]
      simp only [Nat.cast_one, one_zpow, mul_one]
      ring
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      one_mul]
    change
      (∑ b ∈ Finset.range p, (χ p)⁻¹ *
        ((⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 1 b p)) v)) +
          ((⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 p 0 1)) v) =
        (χ p)⁻¹ * c * f.toCuspForm v
    rw [Finset.sum_congr rfl (fun b _ => congrArg ((χ p)⁻¹ * ·) (h1 b)),
      h2, ← Finset.mul_sum]
    rw [← Finset.mul_sum]
    exact H
  have hsum :
      ∑ j ∈ idx_an2 p, (χ ((p / j.1 : ℕ) : ZMod N))⁻¹ *
        (((⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k]
          liftSL N y) τ) =
      ((∑ j ∈ idx_an2 p, (χ ((p / j.1 : ℕ) : ZMod N))⁻¹ •
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1)))) ∣[k]
          liftSL N y) τ := by
    rw [SlashAction.sum_slash]
    simp [Finset.sum_apply, ModularForm.smul_slash]
  rw [hsum, hweighted, ModularForm.SL_slash, ModularForm.SL_slash,
    ModularForm.smul_slash]
  have hsigma : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (liftSL N y))) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left]
    simp
  rw [hsigma]
  rfl

/-- `sum_slash_coset_gamma1_weighted` written with `famF₁`: for `Im σ > 0`, the sum over the
representatives `(a, b)` of `a^(w+1) / (p/a) · famF₁ (x (a, b)) ((aσ + b)/(p/a))` is
`χ(p)⁻¹ c famF₁ y σ`. -/
theorem pointwise_gamma1_weighted (N : ℕ) [NeZero N] (w : ℕ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) (c : ℂ)
    (he : IsHeckeEigenformAtχ f p c) (y : PVec N) (hy : addOrderOf y = N)
    (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y)
    (σ : ℂ) (hσ : 0 < σ.im) :
    ∑ i ∈ idx_an2 p, ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
      famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i)
        (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ)) =
      ((χ p)⁻¹ * c) * famF₁ N ((w : ℤ) + 2) f.toCuspForm y σ := by
  have hpp : p.Prime := Fact.out
  have key := sum_slash_coset_gamma1_weighted N ((w : ℤ) + 2) f p hpN c he
    y hy x hx ⟨σ, hσ⟩
  have fam_eq : ∀ (x : PVec N) (u : ℂ) (hu : 0 < u.im),
      famF₁ N ((w : ℤ) + 2) f.toCuspForm x u =
        (⇑f.toCuspForm ∣[((w : ℤ) + 2)] liftSL N x) ⟨u, hu⟩ := by
    intro x u hu
    simp [famF₁, hu]
  rw [fam_eq y σ hσ, ← key]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨a, b⟩ := i
  obtain ⟨ha, hb⟩ := (mem_idx_an2 p a b hpp.pos).1 hi
  have hdet := det_upM_an2 p a b ha
  have hdpos : 0 < p / a :=
    Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)
  have hMpos : 0 < (upM_an2 a b (p / a)).det := by
    rw [hdet]
    exact_mod_cast hpp.pos
  rw [slash_glM_an2 _ _ _ hMpos, hdet, jj_upM_an2]
  have hmob : ((glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) : ℍ) : ℂ) =
      ((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ) := by
    rw [coe_smul_glM_an2 _ hMpos]
    simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
  have him : 0 < (((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ)).im := by
    rw [← hmob]
    exact UpperHalfPlane.im_pos _
  rw [fam_eq (x ⟨a, b⟩) _ him]
  have e : (⟨((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ), him⟩ : ℍ) =
      glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) :=
    UpperHalfPlane.ext hmob.symm
  rw [e]
  have hd0 : (((p / a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hpa : (p : ℂ) = (a : ℂ) * ((p / a : ℕ) : ℂ) := by
    have : a * (p / a) = p := Nat.mul_div_cancel' ha
    exact_mod_cast this.symm
  have hk : ((w : ℤ) + 2 - 1) = ((w + 1 : ℕ) : ℤ) := by push_cast; ring
  have hk2 : -((w : ℤ) + 2) = -((w + 2 : ℕ) : ℤ) := by push_cast; ring
  dsimp only
  simp only [Int.cast_natCast]
  rw [hk, hk2, zpow_natCast, zpow_neg, zpow_natCast, hpa]
  push_cast
  field_simp
  ring

private theorem integrableOn_famF₁_scaled (N : ℕ) [NeZero N] (w : ℕ)
    (f : CuspForm (Gamma1 N) ((w : ℤ) + 2)) (x : PVec N)
    (a d b : ℕ) (ha : 0 < a) (hd : 0 < d)
    (z : ℂ) (hz : 0 < z.im) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => famF₁ N ((w : ℤ) + 2) f x
        (((a : ℂ) * (z + Complex.I * t) + b) / d) *
        (Complex.I * t) ^ w * Complex.I) (Set.Ioi 0) := by
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by positivity
  obtain ⟨hdec, hdiff⟩ := slash_cuspForm_gamma1 N hk f (liftSL N x)
  have hbase : ∀ (u : ℂ), 0 < u.im →
      MeasureTheory.IntegrableOn
        (fun t : ℝ => famF₁ N ((w : ℤ) + 2) f x
          (u + Complex.I * t) * (Complex.I * t) ^ w * Complex.I)
        (Set.Ioi 0) := by
    intro u hu
    exact integrableOn_eichInt_an3 hdiff.continuousOn hdec w hu
  have hr : (0 : ℝ) < (a : ℝ) / d := by positivity
  set r : ℝ := (a : ℝ) / d with hrdef
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : 0 < (((a : ℂ) * z + b) / d).im := by
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    positivity
  have h1 := hbase (((a : ℂ) * z + b) / d) hu
  have h2 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff _ 0 hr).2
    (by simpa using h1)
  have h3 : MeasureTheory.IntegrableOn (fun t : ℝ => ((r : ℂ) ^ w)⁻¹ *
      (famF₁ N ((w : ℤ) + 2) f x
        (((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ)) *
        (Complex.I * ((r * t : ℝ) : ℂ)) ^ w * Complex.I)) (Set.Ioi 0) :=
    MeasureTheory.Integrable.const_mul h2 _
  refine MeasureTheory.IntegrableOn.congr_fun h3 (fun t ht => ?_)
    measurableSet_Ioi
  have hrC : (r : ℂ) = (a : ℂ) / d := by simp [hrdef]
  have harg : ((a : ℂ) * z + b) / d +
      Complex.I * ((r * t : ℝ) : ℂ) =
      ((a : ℂ) * (z + Complex.I * t) + b) / d := by
    push_cast
    rw [hrC]
    field_simp
    ring
  rw [harg]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [mul_pow]
  field_simp
  simp only [mul_pow]
  ring

/-- For `N ≥ 5`, a prime `p ∤ N`, a `T_p`-eigenform `f` with eigenvalue `c`, a primitive row `y`
and `Im z > 0`: `algActF N w (heckeInfty p) (eichFam₁ N w f) y z = χ(p)⁻¹ c eichFam₁ N w f y z`. -/
theorem algActF_heckeInfty_eichFam₁ (N : ℕ) [NeZero N] (hN : 5 ≤ N)
    (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) (c : ℂ)
    (he : IsHeckeEigenformAtχ f p c) (y : PVec N) (hy : addOrderOf y = N)
    (z : ℂ) (hz : 0 < z.im) :
    algActF N w (heckeInfty p) (eichFam₁ N w f.toCuspForm) y z =
      (χ p)⁻¹ * c * eichFam₁ N w f.toCuspForm y z := by
  have hpp : p.Prime := Fact.out
  have hheckeInfty : heckeInfty p =
      ∑ i ∈ idx_an2 p, hk (upM_an2 i.1 i.2 (p / i.1)) := by
    unfold heckeInfty idx_an2
    rw [Finset.sum_sigma]
    rfl
  rw [hheckeInfty, algActF_sum_hk_an2]
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hunit : IsUnit ((p : ℤ) : ZMod N) := by
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime p N).2
      ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpN)
  have hex : ∀ i ∈ idx_an2 p, ∃ x : PVec N,
      rowAct N x (upM_an2 i.1 i.2 (p / i.1)) = y ∧
      ∀ x' : PVec N, rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y → x' = x :=
    fun i hi => exists_unique_row_an2 N _
      (by rw [det_upM_an2 p _ _ (hmem i hi).1]; exact hunit) y
  choose! x hxr hxu using hex
  have hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y := fun i hi =>
    ⟨addOrderOf_of_rowAct_an2 N _ (x i) y hy (hxr i hi), hxr i hi⟩
  have hact : ∀ i ∈ idx_an2 p,
      actF N w (upM_an2 i.1 i.2 (p / i.1))
        (eichFam₁ N w f.toCuspForm) y z =
      ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
        eich w (fun σ => famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i)
          (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z := by
    intro i hi
    obtain ⟨ha, hb⟩ := hmem i hi
    have hfilt : Finset.univ.filter (fun x' : PVec N =>
        rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y) = {x i} := by
      ext x'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hxu i hi x', fun h => h ▸ hxr i hi⟩
    unfold actF
    rw [hfilt, Finset.sum_singleton, jj_upM_an2]
    simp only [eichFam₁, mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
    have ht := eich_comp_upper_an2 w (famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i))
      i.1 (p / i.1) (i.2 : ℤ) (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha)
        (Nat.pos_of_dvd_of_pos ha hpp.pos)) z
    simpa using ht
  rw [Finset.sum_congr rfl hact]
  have hint : ∀ i ∈ idx_an2 p, MeasureTheory.IntegrableOn
      (fun t : ℝ => famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i)
        (((i.1 : ℂ) * (z + Complex.I * t) + (i.2 : ℂ)) /
          ((p / i.1 : ℕ) : ℂ)) * (Complex.I * t) ^ w * Complex.I)
      (Set.Ioi 0) := fun i hi => by
    obtain ⟨ha, hb⟩ := hmem i hi
    exact integrableOn_famF₁_scaled N w f.toCuspForm (x i)
      i.1 (p / i.1) i.2
      (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha)
        (Nat.pos_of_dvd_of_pos ha hpp.pos)) z hz
  rw [← eich_sum_an2 w (idx_an2 p)
    (fun i => (i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ))
    (fun i σ => famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i)
      (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z hint]
  rw [eich_congr_an2 w _
    (fun σ => ((χ p)⁻¹ * c) * famF₁ N ((w : ℤ) + 2) f.toCuspForm y σ)
    z hz (fun σ hσ => pointwise_gamma1_weighted N w p hpN f c he y hy x hx σ hσ),
    eich_const_mul_an2]
  rfl

/-- For `N ≥ 5`, a prime `p ∤ N` and a `T_p`-eigenform `f` with eigenvalue `c`, `T_p^∞` acts on the
masked family `Fm₁ f` by `χ(p)⁻¹ c`. -/
theorem Fm₁_hecke {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hN : 5 ≤ N) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (c : ℂ) (he : IsHeckeEigenformAtχ f p c)
    (y : PVec N) (z : ℂ) :
    algActF N w (heckeInfty p) (Fm₁ f) y z =
      (χ p)⁻¹ * c * Fm₁ f y z := by
  have hg : GoodAlg N (heckeInfty p) :=
    GoodAlg.of_supportedDet (Fact.out : p.Prime).one_lt.le
      (unit_natCast_of_not_dvd N p hpN) (SupportedDet_heckeInfty p)
  unfold Fm₁
  rw [algActF_msk N w _ hg]
  unfold msk
  split_ifs with h
  · exact algActF_heckeInfty_eichFam₁ N hN w p hpN f c he
      y h.1 z h.2
  · simp

end RamanujanPeterssonNebentypus
