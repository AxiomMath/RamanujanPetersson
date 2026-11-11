module

public import RamanujanPetersson.Modular.ES.PZ.PropB

/-!
# Property (A) for `T̃_n` via `T`-orbit sums

Let `ζ = (1 - S) ξ - T_n^∞ (1 - S)` in `R = ℚ[M₂(ℤ)]`, with `ξ` supported on matrices of
determinant `n`. If the sums of the symmetrised coefficients `ζ̂` of `ζ` over all left `T`-orbits
`{TᵏM}` vanish, then `ζ ∈ (1 - T) R` modulo `±1` (Popa–Zagier, eq. (T)). Write `a(M) = ∑ₖ ζ̂(TᵏM)`
(`aFun`). Property (B) for `ξ` gives `a(M) + a(M S⁻¹) = 0` and `a(M) + a(M U⁻¹) + a(M U⁻²) = 0`; as
the support of `a` has only finitely many second rows `(c, d)`, these relations force `a(M) = 0`
once `a` vanishes on `c = 0`. On `c = 0`, `a(M) = ∑ₖ ξ̂(TᵏM) - ∑ₖ ξ̂(S⁻¹TᵏM) - 1`, which vanishes
for `ξ = T̃_n` by `pzHat_upper_sum`.

## Main definitions

* `orbitSum`: the sum of a function over a left `T`-orbit.
* `aFun`: the `T`-orbit sums `a(M)` of the symmetrised coefficients of `ζ`.

## Main results

* `exists_eta_of_orbitSum_zero`: vanishing `T`-orbit sums give `ζ ∈ (1 - T) R` modulo `±1`.
* `aFun_S_rel`, `aFun_U_rel`: the two relations satisfied by `a` under property (B).
* `vanish_of_rel`: an even function with these relations, finitely many second rows in its support,
  and vanishing on `c = 0`, vanishes at determinant `n`.
* `propA_of_pointwise`: property (A) for `ξ` from pointwise identities for its coefficients.
* `pzElem_propA`: the Popa–Zagier element `T̃_n` satisfies property (A).
-/

@[expose] public section

namespace RamanujanPetersson

/-- `T^k = [[1, k], [0, 1]]`. -/
def matTpow (k : ℤ) : Mat2 := !![1, k; 0, 1]

/-- The sum `∑ᶠ k : ℤ, f (TᵏM)` of `f` over the left `T`-orbit of `M`. -/
noncomputable def orbitSum (f : Mat2 → ℚ) (M : Mat2) : ℚ := ∑ᶠ k : ℤ, f (matTpow k * M)

/-- `TᵏM = [[M 0 0 + k M 1 0, M 0 1 + k M 1 1], [M 1 0, M 1 1]]`. -/
theorem matTpow_mul_apply (k : ℤ) (M : Mat2) :
    matTpow k * M = !![M 0 0 + k * M 1 0, M 0 1 + k * M 1 1; M 1 0, M 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTpow, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Tʲ Tᵏ = Tʲ⁺ᵏ`. -/
theorem matTpow_mul_matTpow (j k : ℤ) : matTpow j * matTpow k = matTpow (j + k) := by
  ext i j'; fin_cases i <;> fin_cases j' <;> simp [matTpow, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `T⁰ = 1`. -/
theorem matTpow_zero : matTpow 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTpow]

/-- `T¹ = T`. -/
theorem matTpow_one : matTpow 1 = matT := rfl

/-- Left multiplication by `Tᵏ` does not change the second row. -/
theorem matTpow_mul_row (k : ℤ) (M : Mat2) (j : Fin 2) : (matTpow k * M) 1 j = M 1 j := by
  fin_cases j <;> simp [matTpow_mul_apply]

/-- `det Tᵏ = 1`. -/
theorem det_matTpow (k : ℤ) : (matTpow k).det = 1 := by
  simp [matTpow, Matrix.det_fin_two]

/-- `det S⁻¹ = 1`. -/
theorem det_matSinv : matSinv.det = 1 := by
  simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.det_fin_two]

/-- `det U⁻¹ = 1`. -/
theorem det_matUinv : matUinv.det = 1 := by
  simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.det_fin_two]

/-- `S⁻¹ = [[0, 1], [-1, 0]]`. -/
theorem matSinv_eq : matSinv = !![0, 1; -1, 0] := by
  simp [matSinv, matS, Matrix.adjugate_fin_two]

/-- `U⁻¹ = [[0, 1], [-1, 1]]`. -/
theorem matUinv_eq : matUinv = !![0, 1; -1, 1] := by
  simp [matUinv, matU, Matrix.adjugate_fin_two]

/-- `orbitSum f (TʲM) = orbitSum f M`. -/
theorem orbitSum_shift (f : Mat2 → ℚ) (j : ℤ) (M : Mat2) :
    orbitSum f (matTpow j * M) = orbitSum f M := by
  unfold orbitSum
  have : ∀ k, matTpow k * (matTpow j * M) = matTpow (k + j) * M := fun k => by
    rw [← mul_assoc, matTpow_mul_matTpow]
  simp only [this]
  exact finsum_comp_equiv (Equiv.addRight j) (f := fun k => f (matTpow k * M))

/-- For `g : ℤ → ℚ` of finite support, `∑ᶠ k, (g k - g (k + 1)) = 0`. -/
theorem finsum_sub_shift (g : ℤ → ℚ) (hg : (Function.support g).Finite) :
    ∑ᶠ k, (g k - g (k + 1)) = 0 := by
  have h2 : (Function.support fun k => g (k + 1)).Finite := by
    have : (Function.support fun k => g (k + 1)) = (fun k => k + 1) ⁻¹' Function.support g := rfl
    rw [this]; exact hg.preimage (by intro a _ b _ h; simpa using h)
  rw [finsum_sub_distrib hg h2]
  have := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := g)
  simp only [Equiv.coe_addRight] at this
  rw [this, sub_self]


/-- The function `g : Mat2 → ℚ` has finite support. -/
def FS (g : Mat2 → ℚ) : Prop := (Function.support g).Finite

/-- The symmetrised coefficient function `hcFun x` has finite support. -/
theorem fs_hcFun (x : HeckeAlg) : FS (hcFun x) := by
  unfold FS
  refine (x.coeff.support.finite_toSet.union
    (x.coeff.support.finite_toSet.preimage (f := fun M : Mat2 => -M) neg_injective.injOn)).subset ?_
  intro M hM
  simp only [Function.mem_support, hcFun] at hM
  by_contra h
  simp only [Set.mem_union, Set.mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at h
  exact hM (by rw [h.1, h.2]; simp)

/-- If `f` and `g` have finite support, so does `N ↦ f N + g N`. -/
theorem fs_add {f g : Mat2 → ℚ} (hf : FS f) (hg : FS g) : FS (fun N => f N + g N) :=
  (hf.union hg).subset fun N hN => by
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hN (by simp [h.1, h.2])

/-- If `f` and `g` have finite support, so does `N ↦ f N - g N`. -/
theorem fs_sub {f g : Mat2 → ℚ} (hf : FS f) (hg : FS g) : FS (fun N => f N - g N) :=
  (hf.union hg).subset fun N hN => by
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hN (by simp [h.1, h.2])

/-- Left multiplication by a matrix of determinant `1` is injective. -/
theorem mul_left_injective_of_det {P : Mat2} (hP : P.det = 1) : Function.Injective (P * ·) := by
  intro N N' h
  have := congrArg (Matrix.adjugate P * ·) h
  simpa [← mul_assoc, Matrix.adjugate_mul, hP] using this

/-- Right multiplication by a matrix of determinant `1` is injective. -/
theorem mul_right_injective_of_det {P : Mat2} (hP : P.det = 1) : Function.Injective (· * P) := by
  intro N N' h
  have := congrArg (· * Matrix.adjugate P) h
  simpa [mul_assoc, Matrix.mul_adjugate, hP] using this

/-- If `g` has finite support and `det P = 1`, then `N ↦ g (P * N)` has finite support. -/
theorem fs_mul_left {g : Mat2 → ℚ} (hg : FS g) {P : Mat2} (hP : P.det = 1) :
    FS (fun N => g (P * N)) :=
  hg.preimage (mul_left_injective_of_det hP).injOn

/-- If `g` has finite support and `det P = 1`, then `N ↦ g (N * P)` has finite support. -/
theorem fs_mul_right {g : Mat2 → ℚ} (hg : FS g) {P : Mat2} (hP : P.det = 1) :
    FS (fun N => g (N * P)) :=
  hg.preimage (mul_right_injective_of_det hP).injOn

/-- If `g` has finite support and the second row of `M` is nonzero, then `k ↦ g (TᵏM)` has finite
support. -/
theorem fs_orbit {g : Mat2 → ℚ} (hg : FS g) {M : Mat2} (hM : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0) :
    (Function.support fun k : ℤ => g (matTpow k * M)).Finite := by
  refine hg.preimage (f := fun k : ℤ => matTpow k * M) ?_
  intro k _ k' _ h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp only [matTpow_mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h0 h1
  rcases hM with hM | hM
  · exact mul_right_cancel₀ hM (by linarith)
  · exact mul_right_cancel₀ hM (by linarith)

/-- For `f`, `g` of finite support and `M` with nonzero second row,
`orbitSum (f + g) M = orbitSum f M + orbitSum g M`. -/
theorem orbitSum_add {f g : Mat2 → ℚ} (hf : FS f) (hg : FS g) {M : Mat2}
    (hM : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0) :
    orbitSum (fun N => f N + g N) M = orbitSum f M + orbitSum g M :=
  finsum_add_distrib (fs_orbit hf hM) (fs_orbit hg hM)

/-- For `f`, `g` of finite support and `M` with nonzero second row,
`orbitSum (f - g) M = orbitSum f M - orbitSum g M`. -/
theorem orbitSum_sub {f g : Mat2 → ℚ} (hf : FS f) (hg : FS g) {M : Mat2}
    (hM : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0) :
    orbitSum (fun N => f N - g N) M = orbitSum f M - orbitSum g M :=
  finsum_sub_distrib (fs_orbit hf hM) (fs_orbit hg hM)


/-- `!![a, b; c, d] = N` iff `N 0 0 = a`, `N 0 1 = b`, `N 1 0 = c` and `N 1 1 = d`. -/
theorem mat2_eq_iff (N : Mat2) (a b c d : ℤ) :
    !![a, b; c, d] = N ↔ N 0 0 = a ∧ N 0 1 = b ∧ N 1 0 = c ∧ N 1 1 = d := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2, h3, h4⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

/-- For `n ≥ 1`, the coefficient of `T_n^∞` at `N` is `1` if `N = [[a, b], [0, d]]` with
`a, d > 0`, `ad = n` and `0 ≤ b < d`, and `0` otherwise. -/
theorem coeff_heckeInfty (n : ℕ) (hn : 1 ≤ n) (N : Mat2) :
    (heckeInfty n).coeff N =
      if (N 1 0 = 0 ∧ 0 < N 0 0 ∧ 0 < N 1 1 ∧ N 0 0 * N 1 1 = n ∧ 0 ≤ N 0 1 ∧ N 0 1 < N 1 1)
      then 1 else 0 := by
  have key : (heckeInfty n).coeff N = ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a),
      (if !![(a : ℤ), b; 0, ((n / a : ℕ) : ℤ)] = N then (1 : ℚ) else 0) := by
    simp only [heckeInfty, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, hk,
      MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [key]
  by_cases hc : (N 1 0 = 0 ∧ 0 < N 0 0 ∧ 0 < N 1 1 ∧ N 0 0 * N 1 1 = n ∧ 0 ≤ N 0 1 ∧
      N 0 1 < N 1 1)
  · rw [ite_eq_left hc]
    obtain ⟨h10, h00, h11, hdet, hb0, hb1⟩ := hc
    set a0 : ℕ := (N 0 0).toNat with ha0
    have ha0' : (a0 : ℤ) = N 0 0 := by rw [ha0]; omega
    have hd : a0 ∣ n := by
      refine Int.natCast_dvd_natCast.1 ⟨N 1 1, ?_⟩
      rw [ha0', ← hdet]
    have hnd : (n / a0 : ℕ) = N 1 1 := by
      have : (a0 : ℤ) * ((n / a0 : ℕ) : ℤ) = n := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
      have h2 : (a0 : ℤ) * ((n / a0 : ℕ) : ℤ) = (a0 : ℤ) * N 1 1 := by
        rw [this, ha0', hdet]
      have := mul_left_cancel₀ (by omega : (a0 : ℤ) ≠ 0) h2
      exact_mod_cast this
    set b0 : ℕ := (N 0 1).toNat with hb0'
    have hb0'' : (b0 : ℤ) = N 0 1 := by rw [hb0']; omega
    rw [Finset.sum_eq_single a0]
    · rw [Finset.sum_eq_single b0]
      · rw [ite_eq_left]
        rw [mat2_eq_iff]
        refine ⟨ha0'.symm ▸ rfl, ?_, ?_, ?_⟩ <;> simp [hb0'', h10, hnd]
      · intro b _ hb
        rw [ite_eq_right]
        rw [mat2_eq_iff]
        rintro ⟨_, h, _⟩
        apply hb
        have : (b : ℤ) = (b0 : ℤ) := by rw [hb0'']; simpa using h.symm
        exact_mod_cast this
      · intro h
        exfalso; apply h
        rw [Finset.mem_range]
        have : (b0 : ℤ) < ((n / a0 : ℕ) : ℤ) := by rw [hb0'', hnd]; exact hb1
        exact_mod_cast this
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      rw [ite_eq_right]
      rw [mat2_eq_iff]
      rintro ⟨h, _⟩
      apply ha
      have : (a : ℤ) = (a0 : ℤ) := by rw [ha0']; simpa using h.symm
      exact_mod_cast this
    · intro h
      exfalso; apply h
      rw [Nat.mem_divisors]
      exact ⟨hd, by omega⟩
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [ite_eq_right]
    rw [mat2_eq_iff]
    rintro ⟨h1, h2, h3, h4⟩
    apply hc
    have ha' := (Nat.mem_divisors.1 ha)
    have hb' := Finset.mem_range.1 hb
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha'.1 (by omega)
    have hdpos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha'.1) hapos
    refine ⟨h3, by omega, by omega, ?_, by omega, by omega⟩
    rw [h1, h4, ← Nat.cast_mul, Nat.mul_div_cancel' ha'.1]


/-- For `f` with `f (-N) = f N`, `orbitSum f (-M) = orbitSum f M`. -/
theorem orbitSum_neg (f : Mat2 → ℚ) (hf : ∀ N, f (-N) = f N) (M : Mat2) :
    orbitSum f (-M) = orbitSum f M := by
  unfold orbitSum
  refine finsum_congr fun k => ?_
  rw [Matrix.mul_neg, hf]

/-- `det (-M) = det M` for `M : Mat2`. -/
theorem det_neg_mat2 (M : Mat2) : (-M).det = M.det := by
  simp [Matrix.det_fin_two]

/-- For `M = [[a, b], [0, d]]` with `det M = n ≥ 1` and `a > 0`, the `T`-orbit sum of
`hcFun (T_n^∞)` at `M` is `1`. -/
theorem orbit_hcI_pos (n : ℕ) (hn : 1 ≤ n) (M : Mat2) (hM : M.det = n) (hc : M 1 0 = 0)
    (ha : 0 < M 0 0) : orbitSum (hcFun (heckeInfty n)) M = 1 := by
  have hdet : M 0 0 * M 1 1 = n := by rw [Matrix.det_fin_two, hc] at hM; linarith
  have hd : 0 < M 1 1 := by
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
  set a := M 0 0; set b := M 0 1; set d := M 1 1
  unfold orbitSum
  rw [finsum_eq_single _ (-(b / d))]
  · simp only [hcFun, coeff_heckeInfty n hn, matTpow_mul_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.neg_apply, hc, mul_zero, add_zero]
    have h1 : 0 ≤ b + -(b / d) * d := by
      have := Int.emod_nonneg b hd.ne'
      have h2 := Int.emod_add_mul_ediv b d
      nlinarith
    have h2 : b + -(b / d) * d < d := by
      have := Int.emod_lt_of_pos b hd
      have h2 := Int.emod_add_mul_ediv b d
      nlinarith
    rw [ite_eq_left ⟨by simp, ha, hd, hdet, by simpa using h1, by simpa using h2⟩, ite_eq_right]
    · simp
    · rintro ⟨_, h, _⟩; simp at h; omega
  · intro k hk
    simp only [hcFun, coeff_heckeInfty n hn, matTpow_mul_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.neg_apply, hc, mul_zero, add_zero]
    rw [ite_eq_right, ite_eq_right]
    · simp
    · rintro ⟨_, h, _⟩; simp at h; omega
    · rintro ⟨_, _, _, _, h1, h2⟩
      apply hk
      have h1 : 0 ≤ b + k * d := h1
      have h2 : b + k * d < d := h2
      have e := Int.emod_add_mul_ediv b d
      have e0 := Int.emod_nonneg b hd.ne'
      have h3 : (k + b / d) * d < d := by nlinarith
      have h4 : -d < (k + b / d) * d := by
        have := Int.emod_lt_of_pos b hd
        nlinarith
      have h5 : k + b / d = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · nlinarith
        · nlinarith
      omega

/-- For `det M = n ≥ 1`, the `T`-orbit sum of `hcFun (T_n^∞)` at `M` is `1` if `M 1 0 = 0` and `0`
otherwise. -/
theorem orbit_hcI (n : ℕ) (hn : 1 ≤ n) (M : Mat2) (hM : M.det = n) :
    orbitSum (hcFun (heckeInfty n)) M = if M 1 0 = 0 then 1 else 0 := by
  by_cases hc : M 1 0 = 0
  · rw [ite_eq_left hc]
    have hdet : M 0 0 * M 1 1 = n := by rw [Matrix.det_fin_two, hc] at hM; linarith
    have ha : M 0 0 ≠ 0 := by rintro h; rw [h] at hdet; omega
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [← orbitSum_neg _ (fun N => hcFun_neg _ _) M]
      refine orbit_hcI_pos n hn (-M) (by rw [det_neg_mat2, hM]) (by simpa using hc) ?_
      simp; omega
    · exact orbit_hcI_pos n hn M hM hc hgt
  · rw [ite_eq_right hc]
    unfold orbitSum
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    simp only [hcFun, coeff_heckeInfty n hn, matTpow_mul_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.neg_apply]
    rw [ite_eq_right, ite_eq_right] <;> simp [hc]


/-- A matrix of determinant `n ≥ 1` has a nonzero entry in its second row. -/
theorem row_ne_of_det {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) :
    M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at hM
  omega

/-- `hcFun (x (1 - S)) M = hcFun x M - hcFun x (M S⁻¹)`. -/
theorem hcFun_mulS (x : HeckeAlg) (M : Mat2) :
    hcFun (x * (1 - hk matS)) M = hcFun x M - hcFun x (M * matSinv) := by
  rw [mul_sub, mul_one, hcFun_sub, hcFun_mul_hk _ det_matS]

/-- `hcFun ((1 - S) x) M = hcFun x M - hcFun x (S⁻¹M)`. -/
theorem hcFun_Smul (x : HeckeAlg) (M : Mat2) :
    hcFun ((1 - hk matS) * x) M = hcFun x M - hcFun x (matSinv * M) := by
  rw [sub_mul, one_mul, hcFun_sub, hcFun_hk_mul _ det_matS]

/-- The entry `(M S⁻¹) 1 0` is `-M 1 1`. -/
theorem mulSinv_row (M : Mat2) : (M * matSinv) 1 0 = - M 1 1 := by
  simp [matSinv_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- `det (M S⁻¹) = det M`. -/
theorem det_mul_Sinv (M : Mat2) : (M * matSinv).det = M.det := by
  rw [Matrix.det_mul, det_matSinv, mul_one]

/-- For `M = [[a, b], [c, d]]` of determinant `n ≥ 1`, the `T`-orbit sum at `M` of the symmetrised
coefficients of `T_n^∞ (1 - S)` is `[c = 0] - [d = 0]`. -/
theorem orbitSum_heckeInfty (n : ℕ) (hn : 1 ≤ n) (M : Mat2) (hM : M.det = n) :
    orbitSum (hcFun (heckeInfty n * (1 - hk matS))) M
      = (if M 1 0 = 0 then 1 else 0) - (if M 1 1 = 0 then 1 else 0) := by
  have h1 : hcFun (heckeInfty n * (1 - hk matS)) =
      fun N => hcFun (heckeInfty n) N - hcFun (heckeInfty n) (N * matSinv) :=
    funext fun N => hcFun_mulS _ _
  rw [h1, orbitSum_sub (fs_hcFun _) (fs_mul_right (fs_hcFun _) det_matSinv) (row_ne_of_det hn hM),
    orbit_hcI n hn M hM]
  congr 1
  have : orbitSum (fun N => hcFun (heckeInfty n) (N * matSinv)) M =
      orbitSum (hcFun (heckeInfty n)) (M * matSinv) := by
    unfold orbitSum
    refine finsum_congr fun k => ?_
    simp only [mul_assoc]
  rw [this, orbit_hcI n hn (M * matSinv) (by rw [det_mul_Sinv, hM]), mulSinv_row]
  simp

/-- `a(M)`: the `T`-orbit sum at `M` of the symmetrised coefficients of
`(1 - S) ξ - T_n^∞ (1 - S)`. -/
noncomputable def aFun (n : ℕ) (ξ : HeckeAlg) (M : Mat2) : ℚ :=
  orbitSum (hcFun ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS))) M

/-- For `M = [[a, b], [c, d]]` of determinant `n ≥ 1`,
`a(M) = ∑ₖ (ξ̂(TᵏM) - ξ̂(S⁻¹TᵏM)) - ([c = 0] - [d = 0])`, where `ξ̂ = hcFun ξ`. -/
theorem aFun_eq (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (M : Mat2) (hM : M.det = n) :
    aFun n ξ M = orbitSum (fun N => hcFun ξ N - hcFun ξ (matSinv * N)) M
      - ((if M 1 0 = 0 then 1 else 0) - (if M 1 1 = 0 then 1 else 0)) := by
  unfold aFun
  have h1 : hcFun ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS)) =
      fun N => (hcFun ξ N - hcFun ξ (matSinv * N)) - hcFun (heckeInfty n * (1 - hk matS)) N :=
    funext fun N => by rw [hcFun_sub, hcFun_Smul]
  rw [h1, orbitSum_sub (fs_sub (fs_hcFun _) (fs_mul_left (fs_hcFun _) det_matSinv))
    (fs_hcFun _) (row_ne_of_det hn hM), orbitSum_heckeInfty n hn M hM]


/-- The entry `(M S⁻¹) 1 1` is `M 1 0`. -/
theorem mulSinv_row11 (M : Mat2) : (M * matSinv) 1 1 = M 1 0 := by
  simp [matSinv_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S⁻¹Tᵏ = U⁻¹Tᵏ⁺¹`. -/
theorem matSinv_mul_Tpow (k : ℤ) : matSinv * matTpow k = matUinv * matTpow (k + 1) := by
  rw [matSinv_eq, matUinv_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTpow, Matrix.mul_apply, Fin.sum_univ_two]

/-- For `ξ` supported on determinant `n ≥ 1`, the first half of property (B), as the pointwise
identity `h1`, gives `a(M) + a(M S⁻¹) = 0` for every `M` of determinant `n`. -/
theorem aFun_S_rel (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (_hξ : SupportedDet n ξ)
    (h1 : ∀ N, hcFun ξ (matUinv * N) + hcFun ξ (matUinv * N * matSinv)
      = hcFun ξ N + hcFun ξ (N * matSinv))
    (M : Mat2) (hM : M.det = n) : aFun n ξ M + aFun n ξ (M * matSinv) = 0 := by
  have hM' : (M * matSinv).det = n := by rw [det_mul_Sinv, hM]
  rw [aFun_eq n hn ξ M hM, aFun_eq n hn ξ _ hM', mulSinv_row, mulSinv_row11]
  set x : Mat2 → ℚ := fun N => hcFun ξ N - hcFun ξ (matSinv * N) with hx
  have hfx : FS x := fs_sub (fs_hcFun _) (fs_mul_left (fs_hcFun _) det_matSinv)
  have e1 : orbitSum x (M * matSinv) = orbitSum (fun N => x (N * matSinv)) M := by
    unfold orbitSum
    refine finsum_congr fun k => ?_
    simp only [mul_assoc]
  have e2 : orbitSum x M + orbitSum (fun N => x (N * matSinv)) M = 0 := by
    rw [← orbitSum_add hfx (fs_mul_right hfx det_matSinv) (row_ne_of_det hn hM)]
    set F : Mat2 → ℚ := fun N => hcFun ξ N + hcFun ξ (N * matSinv) with hF
    have hFS : FS F := fs_add (fs_hcFun _) (fs_mul_right (fs_hcFun _) det_matSinv)
    have : ∀ k : ℤ, x (matTpow k * M) + x (matTpow k * M * matSinv)
        = F (matTpow k * M) - F (matTpow (k + 1) * M) := by
      intro k
      have h := h1 (matTpow (k + 1) * M)
      have e : matUinv * (matTpow (k + 1) * M) = matSinv * (matTpow k * M) := by
        rw [← mul_assoc, ← matSinv_mul_Tpow, ← mul_assoc]
      rw [e] at h
      simp only [hx, hF, mul_assoc] at h ⊢
      linarith
    unfold orbitSum
    simp only [this]
    exact finsum_sub_shift (fun k => F (matTpow k * M)) (fs_orbit hFS (row_ne_of_det hn hM))
  rw [e1]
  have : ∀ P Q : ℚ, P = - Q → P + Q = 0 := fun P Q h => by linarith
  split_ifs <;> simp_all


/-- The second row of `M U⁻¹` is `(-M 1 1, M 1 0 + M 1 1)`. -/
theorem mulUinv_row (M : Mat2) :
    (M * matUinv) 1 0 = - M 1 1 ∧ (M * matUinv) 1 1 = M 1 0 + M 1 1 := by
  simp [matUinv_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The second row of `M U⁻²` is `(-M 1 0 - M 1 1, M 1 0)`. -/
theorem mulUinv2_row (M : Mat2) :
    (M * (matUinv * matUinv)) 1 0 = - M 1 0 - M 1 1 ∧ (M * (matUinv * matUinv)) 1 1 = M 1 0 := by
  simp [matUinv_eq, Matrix.mul_apply, Fin.sum_univ_two]
  constructor

/-- `det (M U⁻¹) = det M`. -/
theorem det_mul_Uinv (M : Mat2) : (M * matUinv).det = M.det := by
  rw [Matrix.det_mul, det_matUinv, mul_one]

/-- `det (M U⁻²) = det M`. -/
theorem det_mul_Uinv2 (M : Mat2) : (M * (matUinv * matUinv)).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, det_matUinv, mul_one, mul_one]

/-- For `ξ` supported on determinant `n ≥ 1`, the second half of property (B), as the pointwise
identity `h2`, gives `a(M) + a(M U⁻¹) + a(M U⁻²) = 0` for every `M` of determinant `n`. -/
theorem aFun_U_rel (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (_hξ : SupportedDet n ξ)
    (h2 : ∀ N, hcFun ξ (matSinv * N) + hcFun ξ (matSinv * N * matUinv)
        + hcFun ξ (matSinv * N * (matUinv * matUinv))
      = hcFun ξ N + hcFun ξ (N * matUinv) + hcFun ξ (N * (matUinv * matUinv)))
    (M : Mat2) (hM : M.det = n) :
    aFun n ξ M + aFun n ξ (M * matUinv) + aFun n ξ (M * (matUinv * matUinv)) = 0 := by
  have hM1 : (M * matUinv).det = n := by rw [det_mul_Uinv, hM]
  have hM2 : (M * (matUinv * matUinv)).det = n := by rw [det_mul_Uinv2, hM]
  rw [aFun_eq n hn ξ M hM, aFun_eq n hn ξ _ hM1, aFun_eq n hn ξ _ hM2, (mulUinv_row M).1,
    (mulUinv_row M).2, (mulUinv2_row M).1, (mulUinv2_row M).2]
  set x : Mat2 → ℚ := fun N => hcFun ξ N - hcFun ξ (matSinv * N) with hx
  have hfx : FS x := fs_sub (fs_hcFun _) (fs_mul_left (fs_hcFun _) det_matSinv)
  have e1 : orbitSum x (M * matUinv) = orbitSum (fun N => x (N * matUinv)) M := by
    unfold orbitSum
    refine finsum_congr fun k => ?_
    simp only [mul_assoc]
  have e2 : orbitSum x (M * (matUinv * matUinv)) =
      orbitSum (fun N => x (N * (matUinv * matUinv))) M := by
    unfold orbitSum
    refine finsum_congr fun k => ?_
    simp only [mul_assoc]
  have e3 : orbitSum x M + orbitSum (fun N => x (N * matUinv)) M
      + orbitSum (fun N => x (N * (matUinv * matUinv))) M = 0 := by
    have hr := row_ne_of_det hn hM
    rw [← orbitSum_add hfx (fs_mul_right hfx det_matUinv) hr]
    rw [← orbitSum_add (fs_add hfx (fs_mul_right hfx det_matUinv))
      (fs_mul_right hfx (by rw [Matrix.det_mul, det_matUinv, mul_one])) hr]
    unfold orbitSum
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    have h := h2 (matTpow k * M)
    simp only [hx, mul_assoc] at h ⊢
    linarith
  rw [e1, e2]
  have : orbitSum x M + orbitSum (fun N => x (N * matUinv)) M
      + orbitSum (fun N => x (N * (matUinv * matUinv))) M = 0 := e3
  have hite : ((if M 1 0 = 0 then (1 : ℚ) else 0) - (if M 1 1 = 0 then 1 else 0))
      + ((if -M 1 1 = 0 then (1 : ℚ) else 0) - (if M 1 0 + M 1 1 = 0 then 1 else 0))
      + ((if -M 1 0 - M 1 1 = 0 then (1 : ℚ) else 0) - (if M 1 0 = 0 then 1 else 0)) = 0 := by
    split_ifs <;> first | (exfalso; omega) | norm_num
  linarith


/-- `a(-M) = a(M)`. -/
theorem aFun_even (n : ℕ) (ξ : HeckeAlg) (M : Mat2) : aFun n ξ (-M) = aFun n ξ M := by
  unfold aFun
  exact orbitSum_neg _ (fun N => hcFun_neg _ _) M

/-- For `ξ` supported on determinant `n ≥ 1`, only finitely many second rows `(c, d)` occur among
the matrices `M` of determinant `n` with `a(M) ≠ 0`. -/
theorem aFun_finite_rows (n : ℕ) (_hn : 1 ≤ n) (ξ : HeckeAlg) (_hξ : SupportedDet n ξ) :
    {r : ℤ × ℤ | ∃ M : Mat2, M.det = n ∧ aFun n ξ M ≠ 0 ∧ M 1 0 = r.1 ∧ M 1 1 = r.2}.Finite := by
  have hfs := fs_hcFun ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS))
  refine (hfs.image (fun N : Mat2 => (N 1 0, N 1 1))).subset ?_
  rintro r ⟨M, -, hM, h0, h1⟩
  have : ∃ k : ℤ, hcFun ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS)) (matTpow k * M) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hM
    unfold aFun orbitSum
    exact finsum_eq_zero_of_forall_eq_zero hcon
  obtain ⟨k, hk⟩ := this
  refine ⟨matTpow k * M, hk, ?_⟩
  simp only [matTpow_mul_row, h0, h1]

/-- `T' = [[1, 0], [1, 1]]`. -/
def matT' : Mat2 := !![1, 0; 1, 1]

/-- The second row of `M T` is `(M 1 0, M 1 0 + M 1 1)`. -/
theorem mulT_row (M : Mat2) : (M * matT) 1 0 = M 1 0 ∧ (M * matT) 1 1 = M 1 0 + M 1 1 := by
  simp [matT, Matrix.mul_apply, Fin.sum_univ_two]

/-- The second row of `M T'` is `(M 1 0 + M 1 1, M 1 1)`. -/
theorem mulT'_row (M : Mat2) : (M * matT') 1 0 = M 1 0 + M 1 1 ∧ (M * matT') 1 1 = M 1 1 := by
  simp [matT', Matrix.mul_apply, Fin.sum_univ_two]

/-- `det (M T) = det M`. -/
theorem det_mulT (M : Mat2) : (M * matT).det = M.det := by
  rw [Matrix.det_mul, det_matT, mul_one]

/-- `det (M T') = det M`. -/
theorem det_mulT' (M : Mat2) : (M * matT').det = M.det := by
  rw [Matrix.det_mul]; simp [matT', Matrix.det_fin_two]

/-- `-(M U⁻²) S⁻¹ = M T`. -/
theorem neg_mul_Uinv2_Sinv (M : Mat2) : -(M * (matUinv * matUinv)) * matSinv = M * matT := by
  rw [matSinv_eq, matUinv_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `-(M U⁻¹) S⁻¹ = M T'`. -/
theorem neg_mul_Uinv_Sinv (M : Mat2) : -(M * matUinv) * matSinv = M * matT' := by
  rw [matSinv_eq, matUinv_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT', Matrix.mul_apply, Fin.sum_univ_two]

/-- Let `n ≥ 1` and let `a : Mat2 → ℚ` be even, with only finitely many second rows among the
matrices of determinant `n` where it is nonzero. If, for every `M` of determinant `n`,
`a(M) + a(M S⁻¹) = 0`, `a(M) + a(M U⁻¹) + a(M U⁻²) = 0`, and `a(M) = 0` when `M 1 0 = 0`, then `a`
vanishes on all matrices of determinant `n`. -/
theorem vanish_of_rel (n : ℕ) (_hn : 1 ≤ n) (a : Mat2 → ℚ)
    (heven : ∀ M, a (-M) = a M)
    (hfin : {r : ℤ × ℤ | ∃ M : Mat2, M.det = n ∧ a M ≠ 0 ∧ M 1 0 = r.1 ∧ M 1 1 = r.2}.Finite)
    (hS : ∀ M : Mat2, M.det = n → a M + a (M * matSinv) = 0)
    (hU : ∀ M : Mat2, M.det = n →
      a M + a (M * matUinv) + a (M * (matUinv * matUinv)) = 0)
    (hup : ∀ M : Mat2, M.det = n → M 1 0 = 0 → a M = 0) :
    ∀ M : Mat2, M.det = n → a M = 0 := by
  have hsplit : ∀ M : Mat2, M.det = n → a M = a (M * matT) + a (M * matT') := by
    intro M hM
    have h1 := hS (-(M * (matUinv * matUinv))) (by rw [det_neg_mat2, det_mul_Uinv2, hM])
    have h2 := hS (-(M * matUinv)) (by rw [det_neg_mat2, det_mul_Uinv, hM])
    rw [neg_mul_Uinv2_Sinv, heven] at h1
    rw [neg_mul_Uinv_Sinv, heven] at h2
    have := hU M hM
    linarith
  obtain ⟨B, hB⟩ := (hfin.image (fun r : ℤ × ℤ => |r.1| + |r.2|)).bddAbove
  have bound : ∀ M : Mat2, M.det = n → a M ≠ 0 → |M 1 0| + |M 1 1| ≤ B := fun M hM h =>
    hB ⟨(M 1 0, M 1 1), ⟨M, hM, h, rfl, rfl⟩, rfl⟩
  have ppos : ∀ m : ℕ, ∀ M : Mat2, M.det = n → 0 < M 1 0 → 0 < M 1 1 →
      B + 1 ≤ M 1 0 + M 1 1 + m → a M = 0 := by
    intro m
    induction m with
    | zero =>
      intro M hM hc hd hB'
      by_contra hne
      have := bound M hM hne
      rw [abs_of_pos hc, abs_of_pos hd] at this
      push_cast at hB'
      omega
    | succ m ih =>
      intro M hM hc hd hB'
      push_cast at hB'
      have z1 : a (M * matT) = 0 := ih _ (by rw [det_mulT, hM]) (by rw [(mulT_row M).1]; exact hc)
        (by rw [(mulT_row M).2]; omega) (by rw [(mulT_row M).1, (mulT_row M).2]; omega)
      have z2 : a (M * matT') = 0 := ih _ (by rw [det_mulT', hM]) (by rw [(mulT'_row M).1]; omega)
        (by rw [(mulT'_row M).2]; exact hd) (by rw [(mulT'_row M).1, (mulT'_row M).2]; omega)
      rw [hsplit M hM, z1, z2]; simp
  have pp : ∀ M : Mat2, M.det = n → 0 < M 1 0 → 0 < M 1 1 → a M = 0 := by
    intro M hM hc hd
    exact ppos (B + 1).toNat M hM hc hd (by omega)
  have cpos : ∀ M : Mat2, M.det = n → 0 < M 1 0 → a M = 0 := by
    intro M hM hc
    rcases lt_trichotomy (M 1 1) 0 with hd | hd | hd
    · have h := hS M hM
      rw [pp (M * matSinv) (by rw [det_mul_Sinv, hM]) (by rw [mulSinv_row]; omega)
        (by rw [mulSinv_row11]; exact hc)] at h
      simpa using h
    · have h := hS M hM
      rw [hup (M * matSinv) (by rw [det_mul_Sinv, hM]) (by rw [mulSinv_row, hd]; simp)] at h
      simpa using h
    · exact pp M hM hc hd
  intro M hM
  rcases lt_trichotomy (M 1 0) 0 with hc | hc | hc
  · rw [← heven]
    exact cpos (-M) (by rw [det_neg_mat2, hM]) (by simp; omega)
  · exact hup M hM hc
  · exact cpos M hM hc


/-- If `ζ` is supported on determinant `n` and `hcFun ζ N ≠ 0`, then `det N = n`. -/
theorem det_of_hcFun_ne {n : ℕ} {ζ : HeckeAlg} (hζ : SupportedDet n ζ) {N : Mat2}
    (h : hcFun ζ N ≠ 0) : N.det = n := by
  unfold hcFun at h
  by_cases h1 : ζ.coeff N = 0
  · rw [h1, zero_add] at h
    have := hζ (-N) (Finsupp.mem_support_iff.2 h)
    rwa [det_neg_mat2] at this
  · exact hζ N (Finsupp.mem_support_iff.2 h1)

/-- If `ζ` is supported on determinant `n ≥ 1`, then `k ↦ hcFun ζ (TᵏM)` has finite support for
every `M`. -/
theorem fsK {n : ℕ} (hn : 1 ≤ n) {ζ : HeckeAlg} (hζ : SupportedDet n ζ) (M : Mat2) :
    (Function.support fun k : ℤ => hcFun ζ (matTpow k * M)).Finite := by
  by_cases hr : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
  · exact fs_orbit (fs_hcFun ζ) hr
  · push Not at hr
    have e : ∀ k, matTpow k * M = M := by
      intro k; rw [matTpow_mul_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hr.1, hr.2]
    have h0 : hcFun ζ M = 0 := by
      by_contra h
      have := det_of_hcFun_ne hζ h
      rw [Matrix.det_fin_two, hr.1, hr.2] at this; omega
    simp [e, h0]

/-- If `g : ℤ → ℚ` has finite support, so does `k ↦ g (k + c)`. -/
theorem fs_shift {g : ℤ → ℚ} (hg : (Function.support g).Finite) (c : ℤ) :
    (Function.support fun k => g (k + c)).Finite :=
  hg.preimage (f := fun k : ℤ => k + c) (by intro a _ b _ h; simpa using h)

/-- The partial orbit sum `∑_{k ≤ 0} f (TᵏM)`. -/
noncomputable def gSum (f : Mat2 → ℚ) (M : Mat2) : ℚ :=
  ∑ᶠ k : ℤ, if k ≤ 0 then f (matTpow k * M) else 0

/-- The partial orbit sum `∑_{k > 0} f (TᵏM)`. -/
noncomputable def gSumPos (f : Mat2 → ℚ) (M : Mat2) : ℚ :=
  ∑ᶠ k : ℤ, if k ≤ 0 then 0 else f (matTpow k * M)

/-- If `k ↦ f (TᵏM)` has finite support, `gSum f M + gSumPos f M = orbitSum f M`. -/
theorem gSum_add (f : Mat2 → ℚ) (M : Mat2)
    (hfs : (Function.support fun k : ℤ => f (matTpow k * M)).Finite) :
    gSum f M + gSumPos f M = orbitSum f M := by
  unfold gSum gSumPos orbitSum
  rw [← finsum_add_distrib]
  · refine finsum_congr fun k => ?_
    split_ifs <;> simp
  · refine hfs.subset fun k hk => ?_
    simp only [Function.mem_support] at hk ⊢
    intro h; apply hk; simp [h]
  · refine hfs.subset fun k hk => ?_
    simp only [Function.mem_support] at hk ⊢
    intro h; apply hk; simp [h]

/-- If `k ↦ f (TᵏM)` has finite support, `gSum f M = gSum f (T⁻¹M) + f M`. -/
theorem gSum_rec (f : Mat2 → ℚ) (M : Mat2)
    (hfs : (Function.support fun k : ℤ => f (matTpow k * M)).Finite) :
    gSum f M = gSum f (matTpow (-1) * M) + f M := by
  set h : ℤ → ℚ := fun k => if k ≤ 0 then f (matTpow k * M) else 0 with hh
  have hhs : (Function.support h).Finite := by
    refine hfs.subset fun k hk => ?_
    simp only [Function.mem_support, hh] at hk ⊢
    intro h0; apply hk; simp [h0]
  have e1 : gSum f M = ∑ᶠ k, h (k + -1) := by
    unfold gSum
    exact (finsum_comp_equiv (Equiv.addRight (-1 : ℤ)) (f := h)).symm
  have e2 : ∀ k : ℤ, h (k + -1) =
      (if k ≤ 0 then f (matTpow k * (matTpow (-1) * M)) else 0) + (if k = 1 then f M else 0) := by
    intro k
    simp only [hh, ← mul_assoc, matTpow_mul_matTpow]
    by_cases hk : k = 1
    · subst hk; simp [matTpow_zero]
    · by_cases hk0 : k ≤ 0
      · simp [hk, hk0]; omega
      · have : ¬ (k + -1 ≤ 0) := by omega
        simp [hk, hk0, this]
  have hB : (Function.support fun k : ℤ => if k = 1 then f M else 0).Finite :=
    (Set.finite_singleton (1 : ℤ)).subset fun k hk => by
      simp only [Function.mem_support] at hk
      by_contra hne; exact hk (by simp [Set.mem_singleton_iff.not.1 hne])
  have hA : (Function.support fun k : ℤ =>
      if k ≤ 0 then f (matTpow k * (matTpow (-1) * M)) else 0).Finite := by
    have : (fun k : ℤ => if k ≤ 0 then f (matTpow k * (matTpow (-1) * M)) else 0) =
        fun k => h (k + -1) - (if k = 1 then f M else 0) := by
      funext k; rw [e2]; ring
    rw [this]
    exact ((fs_shift hhs (-1)).union hB).subset (Function.support_sub _ _)
  rw [e1]
  simp only [e2]
  rw [finsum_add_distrib hA hB]
  congr 1
  rw [finsum_eq_single _ 1 (by intro k hk; simp [hk])]
  simp


/-- For `f` with `f (-N) = f N`, `gSum f (-M) = gSum f M`. -/
theorem gSum_neg (f : Mat2 → ℚ) (hf : ∀ N, f (-N) = f N) (M : Mat2) :
    gSum f (-M) = gSum f M := by
  unfold gSum
  refine finsum_congr fun k => ?_
  rw [Matrix.mul_neg, hf]

/-- If the second row of `N` is nonzero, `Tᵈ N = Tᵈ' N` implies `d = d'`. -/
theorem tpow_inj {N : Mat2} (hN : N 1 0 ≠ 0 ∨ N 1 1 ≠ 0) {d d' : ℤ}
    (h : matTpow d * N = matTpow d' * N) : d = d' := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp only [matTpow_mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h0 h1
  rcases hN with hN | hN
  · exact mul_right_cancel₀ hN (by linarith)
  · exact mul_right_cancel₀ hN (by linarith)

/-- If `ζ` is supported on determinant `n ≥ 1` and all `T`-orbit sums of `hcFun ζ` vanish, then the
partial orbit sum `gSum (hcFun ζ)` has finite support. -/
theorem eta_support_finite {n : ℕ} (hn : 1 ≤ n) {ζ : HeckeAlg} (hζ : SupportedDet n ζ)
    (h : ∀ M, orbitSum (hcFun ζ) M = 0) : {M : Mat2 | gSum (hcFun ζ) M ≠ 0}.Finite := by
  set S' : Set Mat2 := Function.support (hcFun ζ) with hS'
  have hS'f : S'.Finite := fs_hcFun ζ
  have hrow : ∀ N ∈ S', N 1 0 ≠ 0 ∨ N 1 1 ≠ 0 := fun N hN =>
    row_ne_of_det hn (det_of_hcFun_ne hζ hN)
  have hD : {d : ℤ | ∃ N ∈ S', ∃ N' ∈ S', N' = matTpow d * N}.Finite := by
    have : {d : ℤ | ∃ N ∈ S', ∃ N' ∈ S', N' = matTpow d * N} ⊆
        ⋃ N ∈ S', ⋃ N' ∈ S', {d : ℤ | N' = matTpow d * N} := by
      intro d ⟨N, hN, N', hN', e⟩
      simp only [Set.mem_iUnion]
      exact ⟨N, hN, N', hN', e⟩
    refine Set.Finite.subset ?_ this
    refine hS'f.biUnion fun N hN => hS'f.biUnion fun N' _ => ?_
    refine Set.Subsingleton.finite fun d hd d' hd' => ?_
    exact tpow_inj (hrow N hN) (hd.symm.trans hd')
  obtain ⟨J, hJ⟩ := hD.bddAbove
  refine ((hS'f.prod (Set.finite_Icc (0 : ℤ) J)).image
    (fun p : Mat2 × ℤ => matTpow p.2 * p.1)).subset ?_
  intro M hM
  simp only [Set.mem_ofPred_eq] at hM
  have hfs := fsK hn hζ M
  have hsum := gSum_add (hcFun ζ) M hfs
  rw [h M] at hsum
  have hpos : gSumPos (hcFun ζ) M ≠ 0 := by
    intro h0; rw [h0, add_zero] at hsum; exact hM hsum
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℤ, k ≤ 0 ∧ hcFun ζ (matTpow k * M) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hM
    unfold gSum
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : k ≤ 0
    · simp [hk, hcon k hk]
    · simp [hk]
  obtain ⟨k', hk'0, hk'⟩ : ∃ k : ℤ, 0 < k ∧ hcFun ζ (matTpow k * M) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hpos
    unfold gSumPos
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : k ≤ 0
    · simp [hk]
    · simp [hk, hcon k (by omega)]
  have hd : k' - k ≤ J := hJ ⟨matTpow k * M, hk, matTpow k' * M, hk', by
    rw [← mul_assoc, matTpow_mul_matTpow]; congr 2; ring⟩
  refine ⟨(matTpow k * M, -k), ⟨hk, ⟨by omega, by omega⟩⟩, ?_⟩
  simp only
  rw [← mul_assoc, matTpow_mul_matTpow]
  simp [matTpow_zero]


/-- `adj T = T⁻¹`. -/
theorem adjugate_matT : matT.adjugate = matTpow (-1) := by
  simp [matT, matTpow, Matrix.adjugate_fin_two]

/-- If `ζ` is supported on determinant `n ≥ 1` and all `T`-orbit sums of `hcFun ζ` vanish, then
`ζ ≡ (1 - T) η` modulo `±1` for some `η`. -/
theorem exists_eta_of_orbitSum_zero (n : ℕ) (hn : 1 ≤ n) (ζ : HeckeAlg)
    (hζ : SupportedDet n ζ) (h : ∀ M, orbitSum (hcFun ζ) M = 0) :
    ∃ η : HeckeAlg, PMEq ζ ((1 - hk matT) * η) := by
  have hfin : (Function.support fun M : Mat2 => (1 / 2 : ℚ) * gSum (hcFun ζ) M).Finite := by
    refine (eta_support_finite hn hζ h).subset fun M hM => ?_
    simp only [Function.mem_support] at hM ⊢
    intro h0; apply hM; rw [h0, mul_zero]
  set η : HeckeAlg := MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ hfin) with hη
  have hco : ∀ M, η.coeff M = (1 / 2 : ℚ) * gSum (hcFun ζ) M := by
    intro M; rw [hη, MonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]
  have hhc : ∀ M, hcFun η M = gSum (hcFun ζ) M := by
    intro M
    rw [show hcFun η M = η.coeff M + η.coeff (-M) from rfl, hco, hco,
      gSum_neg _ (fun N => hcFun_neg _ _)]
    ring
  refine ⟨η, ?_⟩
  rw [pmEq_iff]
  intro M
  have e : hcFun ((1 - hk matT) * η) M = hcFun η M - hcFun η (matT.adjugate * M) := by
    rw [sub_mul, one_mul, hcFun_sub, hcFun_hk_mul _ det_matT]
  rw [e, hhc, hhc, adjugate_matT, gSum_rec _ M (fsK hn hζ M)]
  ring


/-- If `∑ₖ (ξ̂(TᵏN) - ξ̂(S⁻¹TᵏN)) = 1` for every `N = [[a, b], [0, d]]` with `a, d > 0` and
`ad = n` (`hup`, with `ξ̂ = hcFun ξ`), then `a(M) = 0` for every `M` of determinant `n ≥ 1` with
`M 1 0 = 0` and `M 0 0 > 0`. -/
theorem aFun_upper_pos (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg)
    (hup : ∀ a d b : ℤ, 0 < a → 0 < d → a * d = n →
      orbitSum (fun N => hcFun ξ N - hcFun ξ (matSinv * N)) !![a, b; 0, d] = 1)
    (M : Mat2) (hM : M.det = n) (hc : M 1 0 = 0) (ha : 0 < M 0 0) : aFun n ξ M = 0 := by
  have hdet : M 0 0 * M 1 1 = n := by rw [Matrix.det_fin_two, hc] at hM; linarith
  have hd : 0 < M 1 1 := by
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
  have hMeq : (!![M 0 0, M 0 1; 0, M 1 1] : Mat2) = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc]
  have h1 := hup (M 0 0) (M 1 1) (M 0 1) ha hd hdet
  rw [hMeq] at h1
  rw [aFun_eq n hn ξ M hM, h1, ite_eq_left hc, ite_eq_right (by omega)]
  norm_num

/-- If `∑ₖ (ξ̂(TᵏN) - ξ̂(S⁻¹TᵏN)) = 1` for every `N = [[a, b], [0, d]]` with `a, d > 0` and
`ad = n` (`hup`, with `ξ̂ = hcFun ξ`), then `a(M) = 0` for every `M` of determinant `n ≥ 1` with
`M 1 0 = 0`. -/
theorem aFun_upper (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (_hξ : SupportedDet n ξ)
    (hup : ∀ a d b : ℤ, 0 < a → 0 < d → a * d = n →
      orbitSum (fun N => hcFun ξ N - hcFun ξ (matSinv * N)) !![a, b; 0, d] = 1)
    (M : Mat2) (hM : M.det = n) (hc : M 1 0 = 0) : aFun n ξ M = 0 := by
  have hdet : M 0 0 * M 1 1 = n := by rw [Matrix.det_fin_two, hc] at hM; linarith
  have ha : M 0 0 ≠ 0 := by rintro h; rw [h] at hdet; omega
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · rw [← aFun_even]
    exact aFun_upper_pos n hn ξ hup (-M) (by rw [det_neg_mat2, hM]) (by simpa using hc)
      (by simp; omega)
  · exact aFun_upper_pos n hn ξ hup M hM hc hgt

/-- For `n ≥ 1`, if the coefficient of `T_n^∞` at `N` is nonzero, then `det N = n`. -/
theorem det_of_coeff_heckeInfty {n : ℕ} (hn : 1 ≤ n) {N : Mat2}
    (h : (heckeInfty n).coeff N ≠ 0) : N.det = n := by
  rw [coeff_heckeInfty n hn] at h
  split_ifs at h with hc
  · rw [Matrix.det_fin_two, hc.1]; linarith [hc.2.2.2.1]
  · exact absurd rfl h

/-- If `ξ` is supported on determinant `n ≥ 1`, so is `(1 - S) ξ - T_n^∞ (1 - S)`. -/
theorem supportedDet_Z (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hξ : SupportedDet n ξ) :
    SupportedDet n ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS)) := by
  intro M hM
  by_contra hdet
  apply (Finsupp.mem_support_iff.1 hM)
  have e1 : ξ.coeff M = 0 := by
    by_contra h; exact hdet (hξ M (Finsupp.mem_support_iff.2 h))
  have e2 : ξ.coeff (matSinv * M) = 0 := by
    by_contra h
    have := hξ _ (Finsupp.mem_support_iff.2 h)
    rw [Matrix.det_mul, det_matSinv, one_mul] at this
    exact hdet this
  have e3 : (heckeInfty n).coeff M = 0 := by
    by_contra h; exact hdet (det_of_coeff_heckeInfty hn h)
  have e4 : (heckeInfty n).coeff (M * matSinv) = 0 := by
    by_contra h
    have := det_of_coeff_heckeInfty hn h
    rw [det_mul_Sinv] at this
    exact hdet this
  simp only [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, sub_mul, one_mul, mul_sub,
    mul_one]
  rw [coeff_hk_mul _ det_matS, coeff_mul_hk _ det_matS]
  simp [e1, e2, e3, e4]

/-- Property (A) for `ξ` supported on determinant `n ≥ 1`, from the two pointwise identities of
property (B) (`h1`, `h2`) and the value `1` of `∑ₖ (ξ̂(TᵏN) - ξ̂(S⁻¹TᵏN))` at every
`N = [[a, b], [0, d]]` with `a, d > 0` and `ad = n` (`hup`). -/
theorem propA_of_pointwise (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hξ : SupportedDet n ξ)
    (h1 : ∀ N, hcFun ξ (matUinv * N) + hcFun ξ (matUinv * N * matSinv)
      = hcFun ξ N + hcFun ξ (N * matSinv))
    (h2 : ∀ N, hcFun ξ (matSinv * N) + hcFun ξ (matSinv * N * matUinv)
        + hcFun ξ (matSinv * N * (matUinv * matUinv))
      = hcFun ξ N + hcFun ξ (N * matUinv) + hcFun ξ (N * (matUinv * matUinv)))
    (hup : ∀ a d b : ℤ, 0 < a → 0 < d → a * d = n →
      orbitSum (fun N => hcFun ξ N - hcFun ξ (matSinv * N)) !![a, b; 0, d] = 1) :
    PropA n ξ := by
  have hZ := supportedDet_Z n hn ξ hξ
  have hvan := vanish_of_rel n hn (aFun n ξ) (aFun_even n ξ) (aFun_finite_rows n hn ξ hξ)
    (fun M hM => aFun_S_rel n hn ξ hξ h1 M hM) (fun M hM => aFun_U_rel n hn ξ hξ h2 M hM)
    (fun M hM hc => aFun_upper n hn ξ hξ hup M hM hc)
  obtain ⟨η, hη⟩ := exists_eta_of_orbitSum_zero n hn _ hZ (fun M => by
    by_cases hM : M.det = n
    · exact hvan M hM
    · unfold orbitSum
      refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
      by_contra h
      have := det_of_hcFun_ne hZ h
      rw [Matrix.det_mul, det_matTpow, one_mul] at this
      exact hM this)
  exact ⟨η, hη⟩


/-- The Popa–Zagier element `T̃_n = pzElem n hn` satisfies property (A). -/
theorem pzElem_propA (n : ℕ) (hn : 1 ≤ n) : PropA n (pzElem n hn) := by
  refine propA_of_pointwise n hn _ (pzElem_supported n hn) (fun N => ?_) (fun N => ?_)
    (fun a d b ha hd had => ?_)
  · have d1 : (matUinv * N).det = N.det := by rw [Matrix.det_mul, det_matUinv, one_mul]
    have d2 : (matUinv * N * matSinv).det = N.det := by
      rw [Matrix.det_mul, Matrix.det_mul, det_matUinv, det_matSinv, one_mul, mul_one]
    have d3 : (N * matSinv).det = N.det := det_mul_Sinv N
    simp only [hcFun_pzElem, d1, d2, d3]
    by_cases hN : N.det = n
    · simp only [hN, ite_true]
      exact pzFun_B1 N
    · simp [hN]
  · have d1 : (matSinv * N).det = N.det := by rw [Matrix.det_mul, det_matSinv, one_mul]
    have d2 : (matSinv * N * matUinv).det = N.det := by
      rw [Matrix.det_mul, Matrix.det_mul, det_matUinv, det_matSinv, one_mul, mul_one]
    have d3 : (matSinv * N * (matUinv * matUinv)).det = N.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_matUinv, det_matSinv, one_mul,
        mul_one, mul_one]
    have d4 : (N * matUinv).det = N.det := det_mul_Uinv N
    have d5 : (N * (matUinv * matUinv)).det = N.det := det_mul_Uinv2 N
    simp only [hcFun_pzElem, d1, d2, d3, d4, d5]
    by_cases hN : N.det = n
    · simp only [hN, ite_true]
      exact pzFun_B2 N
    · simp [hN]
  · have hT : ∀ k : ℤ, matTpow k * !![a, b; 0, d] = !![a, b + k * d; 0, d] := by
      intro k
      rw [matTpow_mul_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdet : ∀ k : ℤ, (!![a, b + k * d; 0, d] : Mat2).det = n := by
      intro k; simp [Matrix.det_fin_two, had]
    unfold orbitSum
    simp only [hT]
    have key : ∀ k : ℤ, hcFun (pzElem n hn) !![a, b + k * d; 0, d]
        - hcFun (pzElem n hn) (matSinv * !![a, b + k * d; 0, d])
        = pzHat pzFun !![a, b + k * d; 0, d] - pzHat pzFun (matSinv * !![a, b + k * d; 0, d]) := by
      intro k
      have h' : (matSinv * !![a, b + k * d; 0, d]).det = n := by
        rw [Matrix.det_mul, det_matSinv, one_mul, hdet]
      rw [hcFun_pzElem, hcFun_pzElem, ite_eq_left (hdet k), ite_eq_left h']
    simp only [key]
    exact pzHat_upper_sum a d b ha hd

end RamanujanPetersson
