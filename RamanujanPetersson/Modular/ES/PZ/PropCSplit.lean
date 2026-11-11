module

public import RamanujanPetersson.Modular.ES.PZ.PropCBase
public import RamanujanPetersson.Modular.ES.HypAux
public import RamanujanPetersson.Modular.ES.PZ.Identities

/-!
# Split hyperbolic classes: the sum of `H`

If `M₁ ∈ M₂(ℤ)` has eigenvalues `0 < l < m` (`det M₁ = lm`, `tr M₁ = l + m`), the sum of `H(N)`
over the matrices `N` conjugate to `M₁` up to sign is `1`. The upper triangular matrices
`[[l, b], [0, m]]` in this class are those with `b` in one residue class modulo `m - l`.

## Main results

* `hyp_core`: `∑ᶠ N ∈ {N | PMConj M₁ N}, pzH N = 1`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- If `M γ = γ N` then `cj γ M = N`. -/
lemma cj_eq_of_mul {M N : Mat2} (γ : SL2Z) (h : M * γ.1 = γ.1 * N) : cj γ M = N := by
  change (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1 = N
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul]

/-- If `cj γ M = N` then `M γ = γ N`. -/
lemma mul_of_cj_eq {M N : Mat2} (γ : SL2Z) (h : cj γ M = N) : M * γ.1 = γ.1 * N :=
  (mul_eq_of_conj γ h.symm).symm

/-- If `l < m`, `det M = lm` and `tr M = l + m`, then `M γ = γ [[l, b], [0, m]]` for some
`γ ∈ SL₂(ℤ)` and `b ∈ ℤ`. -/
lemma exists_conj_upper' (l m : ℤ) (hlm : l < m) (M : Mat2) (hdet : M.det = l * m)
    (htr : M.trace = l + m) :
    ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (b : ℤ), M * γ.1 = γ.1 * hypRep l m b := by
  have htr0 := htr
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  set A : Mat2 := !![M 0 0 - l, M 0 1; M 1 0, M 1 1 - l] with hA
  have hAdet : A.det = 0 := by
    rw [hA, Matrix.det_fin_two_of]; linear_combination hdet - l * htr
  have hA0 : A ≠ 0 := by
    intro h
    have h1 : A 0 0 = 0 := by rw [h]; rfl
    have h2 : A 1 1 = 0 := by rw [h]; rfl
    simp [hA] at h1 h2
    omega
  obtain ⟨p, r, hpr, e1, e2⟩ := exists_prim_vec hA0 hAdet
  simp only [hA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at e1 e2
  obtain ⟨γ, hp, hr⟩ := exists_sl_col p r hpr
  have hdetγ : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  set N : Mat2 := (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1 with hN
  have hNγ : γ.1 * N = M * γ.1 := mul_eq_of_conj γ hN
  have hN10 : N 1 0 = 0 := by
    rw [hN, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      hp, hr]
    linear_combination (-r) * e1 + p * e2
  have hN00 : N 0 0 = l := by
    rw [hN, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      hp, hr]
    rw [hp, hr] at hdetγ
    linear_combination (γ.1 1 1) * e1 - (γ.1 0 1) * e2 + l * hdetγ
  have hNtr : N.trace = l + m := by rw [hN, trace_conj']; exact htr0
  rw [Matrix.trace_fin_two] at hNtr
  refine ⟨γ, N 0 1, ?_⟩
  have : N = hypRep l m (N 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hypRep, hN10, hN00]
    omega
  rw [← this, hNγ]


/-- If `l < m` and `[[l, b], [0, m]] γ = γ [[l, b'], [0, m]]` for some `γ ∈ SL₂(ℤ)`, then
`m - l ∣ b - b'`. -/
lemma hypRep_dvd (l m b b' : ℤ) (hlm : l < m) (γ : SL2Z)
    (h : hypRep l m b * γ.1 = γ.1 * hypRep l m b') : (m - l) ∣ (b - b') := by
  have e10 := congrFun (congrFun h 1) 0
  have e01 := congrFun (congrFun h 0) 1
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  simp only [hypRep, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.cons_val_zero, zero_mul,
    zero_add, mul_zero, add_zero] at e10 e01
  have hr : γ.1 1 0 = 0 := by
    have : (m - l) * γ.1 1 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by omega)
  rw [hr] at hdet
  have hps : γ.1 0 0 * γ.1 1 1 = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hps with hp | hp
  · have hs : γ.1 1 1 = 1 := by rw [hp] at hps; linarith
    rw [hp, hs] at e01
    exact ⟨γ.1 0 1, by linarith⟩
  · have hs : γ.1 1 1 = -1 := by rw [hp] at hps; linarith
    rw [hp, hs] at e01
    exact ⟨-γ.1 0 1, by linarith⟩

/-- If `m - l ∣ b - b'`, then `[[l, b], [0, m]] γ = γ [[l, b'], [0, m]]` for some `γ ∈ SL₂(ℤ)`. -/
lemma hypRep_of_dvd (l m b b' : ℤ) (hd : (m - l) ∣ (b - b')) :
    ∃ γ : SL2Z, hypRep l m b * γ.1 = γ.1 * hypRep l m b' := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨unipT k, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hypRep, unipT, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

/-- For `0 < l < m`, `pzH [[l, b], [0, m]]` is `1` for `0 < b < m - l`, `1/2` for `b = 0` or
`b = m - l`, and `0` otherwise. -/
lemma pzH_hypRep (l m b : ℤ) (hl : 0 < l) (hlm : l < m) :
    pzH (hypRep l m b) =
      if 0 ≤ b ∧ b ≤ m - l then (if b = 0 ∨ b = m - l then 1 / 2 else 1) else 0 := by
  unfold pzH wt2
  simp only [hypRep, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  split_ifs <;> (try simp only [true_and] at *) <;> first | rfl | (exfalso; omega)

/-- If `l < m`, `det N = lm`, `tr N = l + m` and `pzH N ≠ 0`, then `N = [[l, N 0 1], [0, m]]`. -/
lemma shape_of_pzH {N : Mat2} {l m : ℤ} (hlm : l < m) (hdet : N.det = l * m)
    (htr : N.trace = l + m) (h : pzH N ≠ 0) : N = hypRep l m (N 0 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := pzH_ne_zero h
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  rw [h1] at hdet
  have ha : N 0 0 = l := by
    have : (N 0 0 - l) * (N 0 0 - m) = 0 := by
      have hd : N 1 1 = l + m - N 0 0 := by linarith
      rw [hd] at hdet; linear_combination (-1 : ℤ) * hdet
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exfalso; omega
  ext i j; fin_cases i <;> fin_cases j <;> simp [hypRep, h1, ha]
  omega

/-- If `0 < l < m`, `det M₁ = lm` and `tr M₁ = l + m`, the sum of `pzH` over the `PMConj`-class of
`M₁` is `1`. -/
theorem hyp_core (l m : ℤ) (hl : 0 < l) (hlm : l < m) (M₁ : Mat2) (hdet : M₁.det = l * m)
    (htr : M₁.trace = l + m) : ∑ᶠ N ∈ {N : Mat2 | PMConj M₁ N}, pzH N = 1 := by
  obtain ⟨γ₀, b₀, h₀⟩ := exists_conj_upper' l m hlm M₁ hdet htr
  have hc₀ : cj γ₀ M₁ = hypRep l m b₀ := cj_eq_of_mul γ₀ h₀
  have key : ∀ b, PMConj M₁ (hypRep l m b) ↔ (m - l) ∣ (b - b₀) := by
    intro b
    constructor
    · intro hN
      obtain ⟨γ, h | h⟩ := pmConj_iff.mp hN
      · have h2 : cj (γ₀⁻¹ * γ) (hypRep l m b₀) = hypRep l m b := by
          rw [← hc₀, ← cj_mul, cj_cj_inv, h]
        have := hypRep_dvd l m b₀ b hlm (γ₀⁻¹ * γ) (mul_of_cj_eq _ h2)
        rw [← dvd_neg]; simpa using this
      · exfalso
        have := congrArg Matrix.trace h
        rw [Matrix.trace_neg, cj_trace, htr] at this
        simp [hypRep, Matrix.trace_fin_two] at this
        omega
    · intro hd
      obtain ⟨δ, hδ⟩ := hypRep_of_dvd l m b₀ b (by rw [← dvd_neg]; simpa using hd)
      exact pmConj_iff.mpr ⟨γ₀ * δ, Or.inl (by rw [← cj_mul, hc₀, cj_eq_of_mul δ hδ])⟩
  have hd : 0 < m - l := by omega
  have hinj : Function.Injective (fun b : ℤ => hypRep l m b) := fun b b' h => by
    simpa [hypRep] using congrFun (congrFun h 0) 1
  have step1 : ∑ᶠ N ∈ {N : Mat2 | PMConj M₁ N}, pzH N =
      ∑ᶠ N ∈ (fun b : ℤ => hypRep l m b) '' {b : ℤ | (m - l) ∣ (b - b₀)}, pzH N := by
    apply fm_congr_supp
    ext N
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Function.mem_support]
    constructor
    · rintro ⟨hN, hne⟩
      obtain ⟨γ, h | h⟩ := pmConj_iff.mp hN
      · have hd' : N.det = l * m := by rw [h, cj_det, hdet]
        have ht : N.trace = l + m := by rw [h, cj_trace, htr]
        have hsh := shape_of_pzH hlm hd' ht hne
        refine ⟨⟨N 0 1, ?_, hsh.symm⟩, hne⟩
        rw [← key]; rw [hsh] at hN; exact hN
      · exfalso
        obtain ⟨h1, h2, h3, h4⟩ := pzH_ne_zero hne
        have := congrArg Matrix.trace h
        rw [Matrix.trace_neg, cj_trace, htr, Matrix.trace_fin_two] at this
        omega
    · rintro ⟨⟨b, hb, rfl⟩, hne⟩; exact ⟨(key b).mpr hb, hne⟩
  rw [step1, finsum_mem_image hinj.injOn]
  set t : Finset ℤ := (Finset.Icc 0 (m - l)).filter (fun b => (m - l) ∣ (b - b₀)) with ht
  have hw : ∀ b, pzH (hypRep l m b) = if 0 ≤ b ∧ b ≤ m - l then
      (if b = 0 ∨ b = m - l then 1 / 2 else 1) else 0 := fun b => pzH_hypRep l m b hl hlm
  rw [finsum_mem_eq_sum_of_inter_support_eq (fun b => pzH (hypRep l m b)) (t := t)]
  · by_cases h0 : (m - l) ∣ b₀
    · have : t = {0, m - l} := by
        ext b
        simp only [ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hb0, hb1⟩, hdv⟩
          have hdb : (m - l) ∣ b := by simpa using dvd_add hdv h0
          obtain ⟨k, hk⟩ := hdb
          have hk0 : 0 ≤ k := by by_contra hk'; push Not at hk'; nlinarith
          have hk1 : k ≤ 1 := by by_contra hk'; push Not at hk'; nlinarith
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · left; simpa using hk
          · right; simpa using hk
        · rintro (rfl | rfl)
          · exact ⟨⟨le_refl _, hd.le⟩, by simpa using h0⟩
          · exact ⟨⟨hd.le, le_refl _⟩, dvd_sub dvd_rfl h0⟩
      rw [this, Finset.sum_pair (by omega), hw, hw]
      simp only [le_refl, hd.le, and_self, true_or, or_true, ite_true]
      norm_num
    · set r := b₀ % (m - l) with hr
      have hr0 : 0 < r := by
        rcases (Int.emod_nonneg b₀ hd.ne').lt_or_eq with h | h
        · exact h
        · exact absurd (Int.dvd_of_emod_eq_zero h.symm) h0
      have hr1 : r < m - l := Int.emod_lt_of_pos _ hd
      have : t = {r} := by
        ext b
        simp only [ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hb0, hb1⟩, hdv⟩
          have hmod : b₀ % (m - l) = b % (m - l) := (Int.modEq_iff_dvd.2 hdv)
          rcases hb1.lt_or_eq with h | h
          · rw [Int.emod_eq_of_lt hb0 h] at hmod; exact hmod.symm
          · rw [h, Int.emod_self] at hmod; omega
        · rintro rfl
          refine ⟨⟨hr0.le, hr1.le⟩, ?_⟩
          exact Int.modEq_iff_dvd.1 (by
            change b₀ % (m - l) = r % (m - l)
            rw [← hr, Int.emod_eq_of_lt hr0.le hr1])
      rw [this, Finset.sum_singleton, hw]
      have e1 : ¬ (r = 0 ∨ r = m - l) := by omega
      simp [hr0.le, hr1.le, e1]
  · ext b
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, ht, Finset.coe_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hb, hne⟩
      refine ⟨⟨?_, hb⟩, hne⟩
      rw [hw] at hne
      constructor <;> by_contra hc <;> simp [hc] at hne
    · rintro ⟨⟨_, hb⟩, hne⟩; exact ⟨hb, hne⟩

end RamanujanPetersson
