module

public import Mathlib

/-!
# Primitive matrices of determinant `N` and their Hermite normal forms

`primCosetReps N` is the finite set of triples `(a, b, d)` of natural numbers with `a d = N`,
`b < d` and `gcd(a, b, d) = 1`: the Hermite normal forms `[[a, b], [0, d]]` of the primitive
integer matrices of determinant `N`. Every primitive integer matrix `M` of determinant `N > 0` is
`γ · [[a, b], [0, d]]` for a unique `(a, b, d) ∈ primCosetReps N` and some `γ ∈ SL(2, ℤ)`.
`cosetMap x τ = (a τ + b) / d` is the corresponding Möbius map on `ℍ` (via Mathlib's action of
`GL (Fin 2) ℝ` on `ℍ`, `UpperHalfPlane.glAction`).

## Main definitions

* `primCosetReps`: the Hermite normal forms of the primitive integer matrices of determinant `N`.
* `cosetMap`: the Möbius map `τ ↦ (a τ + b) / d` of a triple `(a, b, d)`.
* `IsPrimMat`: primitivity of an integer matrix.

## Main results

* `exists_hermInt`, `eq_of_mul_hermInt_eq`: existence and uniqueness of the Hermite normal form.
* `exists_equiv_cosetMap_smul`: right multiplication by `γ ∈ SL(2, ℤ)` permutes the cosets: there
  is a permutation `σ` of `primCosetReps N` with
  `cosetMap x (γ • τ) ∈ SL(2, ℤ) • cosetMap (σ x) τ`.
* `exists_cosetMap_eq_smul_of_fixed`: if `τ` is a fixed point of a primitive integer matrix of
  determinant `N`, then `cosetMap x τ ∈ SL(2, ℤ) • τ` for some `x ∈ primCosetReps N`.
-/

@[expose] public noncomputable section

open UpperHalfPlane Matrix

open scoped MatrixGroups

namespace RamanujanPetersson.Kronecker

/-- Hermite normal forms `(a, b, d)` of the primitive integer matrices of determinant `N`. -/
def primCosetReps (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1))).filter
    fun x ↦ x.1 * x.2.2 = N ∧ x.2.1 < x.2.2 ∧ Nat.gcd (Nat.gcd x.1 x.2.1) x.2.2 = 1

/-- The real matrix `[[a, b], [0, d]]` of a triple. -/
def cosetMatrix (x : ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(x.1 : ℝ), x.2.1; 0, x.2.2]

/-- The Möbius map `τ ↦ (a τ + b) / d` (the identity if `a d = 0`). -/
def cosetMap (x : ℕ × ℕ × ℕ) (τ : ℍ) : ℍ :=
  if h : (cosetMatrix x).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x) h • τ
  else τ

/-- The integer matrix `[[a, b], [0, d]]` of a triple. -/
def hermInt (x : ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1 : ℤ), x.2.1; 0, x.2.2]

/-- A matrix over `ℤ` is primitive if its entries have no common non-unit divisor. -/
def IsPrimMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ k : ℤ, (∀ i j, k ∣ M i j) → IsUnit k

/-- `cosetMatrix x` is the image of `hermInt x` under `ℤ → ℝ`. -/
theorem cosetMatrix_eq (x : ℕ × ℕ × ℕ) : cosetMatrix x = (hermInt x).map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cosetMatrix, hermInt]

/-- `det [[a, b], [0, d]] = a d`. -/
theorem det_cosetMatrix (x : ℕ × ℕ × ℕ) : (cosetMatrix x).det = (x.1 : ℝ) * x.2.2 := by
  simp [cosetMatrix, Matrix.det_fin_two_of]

/-- If `det (cosetMatrix x) ≠ 0`, then `cosetMap x τ` is the action of `cosetMatrix x` on `τ`. -/
theorem cosetMap_eq {x : ℕ × ℕ × ℕ} (h : (cosetMatrix x).det ≠ 0) (τ : ℍ) :
    cosetMap x τ = GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x) h • τ := by
  simp [cosetMap, h]

/-- For `a, d > 0`, `cosetMap (a, b, d) τ = (a τ + b) / d` in `ℂ`. -/
theorem coe_cosetMap {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2) (τ : ℍ) :
    (cosetMap x τ : ℂ) = ((x.1 : ℂ) * τ + x.2.1) / x.2.2 := by
  have h : (cosetMatrix x).det ≠ 0 := by
    rw [det_cosetMatrix]; positivity
  rw [cosetMap_eq h, coe_smul_of_det_pos]
  · simp [num, denom, cosetMatrix]
  · simp only [GeneralLinearGroup.det, coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv',
      MonoidHom.coe_mk, OneHom.coe_mk, GeneralLinearGroup.val_mkOfDetNeZero, det_cosetMatrix,
      _root_.mul_inv_rev]
    positivity

/-- For `N ≠ 0`, `(a, b, d) ∈ primCosetReps N` iff `a d = N`, `b < d` and `gcd(gcd(a, b), d) = 1`.
-/
theorem mem_primCosetReps_iff {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} :
    x ∈ primCosetReps N ↔
      x.1 * x.2.2 = N ∧ x.2.1 < x.2.2 ∧ Nat.gcd (Nat.gcd x.1 x.2.1) x.2.2 = 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [primCosetReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    have ha : x.1 ≤ N := Nat.le_of_dvd hN ⟨_, h1.symm⟩
    have hd : x.2.2 ≤ N := Nat.le_of_dvd hN ⟨x.1, by rw [← h1, mul_comm]⟩
    exact ⟨⟨by omega, by omega, by omega⟩, h1, h2, h3⟩

/-- For `N ≠ 0` and `(a, b, d) ∈ primCosetReps N`, `a > 0` and `d > 0`. -/
theorem pos_of_mem_primCosetReps {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N) :
    0 < x.1 ∧ 0 < x.2.2 := by
  rw [mem_primCosetReps_iff] at hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  constructor <;> (apply Nat.pos_of_ne_zero; rintro h; rw [h] at hx; simp at hx <;> omega)

/-- `det (hermInt (a, b, d)) = a d`. -/
theorem det_hermInt (x : ℕ × ℕ × ℕ) : (hermInt x).det = (x.1 : ℤ) * x.2.2 := by
  simp [hermInt, Matrix.det_fin_two_of]

/-- For `x ∈ primCosetReps N`, the matrix `hermInt x` is primitive. -/
theorem isPrimMat_hermInt {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N) :
    IsPrimMat (hermInt x) := by
  rw [mem_primCosetReps_iff] at hx
  intro k hk
  have h1 := hk 0 0
  have h2 := hk 0 1
  have h3 := hk 1 1
  simp only [hermInt, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one] at h1 h2 h3
  rw [Int.isUnit_iff_natAbs_eq]
  have : k.natAbs ∣ 1 := by
    rw [← hx.2.2]
    exact Nat.dvd_gcd (Nat.dvd_gcd (by simpa using Int.natAbs_dvd_natAbs.2 h1)
      (by simpa using Int.natAbs_dvd_natAbs.2 h2)) (by simpa using Int.natAbs_dvd_natAbs.2 h3)
  exact Nat.dvd_one.1 this

/-- If `k` divides every entry of `B`, it divides every entry of `A * B`. -/
theorem dvd_entries_mul_left {k : ℤ} (A B : Matrix (Fin 2) (Fin 2) ℤ) (h : ∀ i j, k ∣ B i j) :
    ∀ i j, k ∣ (A * B) i j := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (Dvd.dvd.mul_left (h _ _) _) (Dvd.dvd.mul_left (h _ _) _)

/-- If `k` divides every entry of `A`, it divides every entry of `A * B`. -/
theorem dvd_entries_mul_right {k : ℤ} (A B : Matrix (Fin 2) (Fin 2) ℤ) (h : ∀ i j, k ∣ A i j) :
    ∀ i j, k ∣ (A * B) i j := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (Dvd.dvd.mul_right (h _ _) _) (Dvd.dvd.mul_right (h _ _) _)

/-- `γ⁻¹ γ = 1` as integer matrices, for `γ ∈ SL(2, ℤ)`. -/
theorem coe_inv_mul (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * γ = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

/-- `γ γ⁻¹ = 1` as integer matrices, for `γ ∈ SL(2, ℤ)`. -/
theorem coe_mul_inv (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

/-- Left multiplication by `γ ∈ SL(2, ℤ)` preserves primitivity. -/
theorem IsPrimMat.mul_left {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsPrimMat M) (γ : SL(2, ℤ)) :
    IsPrimMat ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) := by
  intro k hk
  apply hM k
  have hM' : M =
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) := by
    rw [← Matrix.mul_assoc, coe_inv_mul, Matrix.one_mul]
  rw [hM']
  exact dvd_entries_mul_left _ _ hk

/-- Right multiplication by `γ ∈ SL(2, ℤ)` preserves primitivity. -/
theorem IsPrimMat.mul_right {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsPrimMat M) (γ : SL(2, ℤ)) :
    IsPrimMat (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) := by
  intro k hk
  apply hM k
  have hM' : M =
      (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.mul_assoc, coe_mul_inv, Matrix.mul_one]
  rw [hM']
  exact dvd_entries_mul_right _ _ hk

/-- **Hermite normal form, uniqueness.** If `x, y ∈ primCosetReps N` and
`γ · hermInt x = δ · hermInt y` with `γ, δ ∈ SL(2, ℤ)`, then `x = y`. -/
theorem eq_of_mul_hermInt_eq {N : ℕ} [NeZero N] {x y : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (hy : y ∈ primCosetReps N) {γ δ : SL(2, ℤ)}
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x = (δ : Matrix (Fin 2) (Fin 2) ℤ) * hermInt y) :
    x = y := by
  have hx' := pos_of_mem_primCosetReps hx
  have hy' := pos_of_mem_primCosetReps hy
  rw [mem_primCosetReps_iff] at hx hy
  set ε : SL(2, ℤ) := δ⁻¹ * γ with hε
  have h2 : (ε : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x = hermInt y := by
    have := congrArg (fun A => ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * A) h
    simp only [← Matrix.mul_assoc, coe_inv_mul, Matrix.one_mul] at this
    rw [hε, Matrix.SpecialLinearGroup.coe_mul]
    exact this
  have hdet := ε.2
  rw [Matrix.det_fin_two] at hdet
  have e00 : ε 0 0 * x.1 = y.1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hermInt] using congrFun (congrFun h2 0) 0
  have e01 : ε 0 0 * x.2.1 + ε 0 1 * x.2.2 = y.2.1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hermInt] using congrFun (congrFun h2 0) 1
  have e10 : ε 1 0 = 0 ∨ x.1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hermInt] using congrFun (congrFun h2 1) 0
  have e11 : ε 1 0 * x.2.1 + ε 1 1 * x.2.2 = y.2.2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hermInt] using congrFun (congrFun h2 1) 1
  have ha : (0 : ℤ) < x.1 := by exact_mod_cast hx'.1
  have hd : (0 : ℤ) < x.2.2 := by exact_mod_cast hx'.2
  have ha' : (0 : ℤ) < y.1 := by exact_mod_cast hy'.1
  have hr : ε 1 0 = 0 := by
    rcases e10 with h | h
    · exact h
    · omega
  rw [hr] at hdet
  have hp : ε 0 0 = 1 := by
    have h1 : ε 0 0 * ε 1 1 = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
    · exact h
    · rw [h] at e00; omega
  have hs : ε 1 1 = 1 := by
    have h1 : ε 0 0 * ε 1 1 = 1 := by linarith
    rw [hp] at h1; linarith
  rw [hr, hs] at e11
  rw [hp] at e00 e01
  have hb : (y.2.1 : ℤ) = x.2.1 + ε 0 1 * x.2.2 := by linarith
  have hdd : (y.2.2 : ℤ) = x.2.2 := by linarith
  have hxb : (x.2.1 : ℤ) < x.2.2 := by exact_mod_cast hx.2.1
  have hyb : (y.2.1 : ℤ) < y.2.2 := by exact_mod_cast hy.2.1
  have hyb0 : (0 : ℤ) ≤ y.2.1 := by positivity
  have hxb0 : (0 : ℤ) ≤ x.2.1 := by positivity
  have hq : ε 0 1 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith
    · nlinarith
  rw [hq] at hb
  have h1 : x.1 = y.1 := by omega
  have h2 : x.2.1 = y.2.1 := by omega
  have h3 : x.2.2 = y.2.2 := by omega
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- If `hermInt (a, b, d)` is primitive, then `gcd(gcd(a, b), d) = 1`. -/
theorem gcd_eq_one_of_isPrimMat_hermInt {x : ℕ × ℕ × ℕ} (h : IsPrimMat (hermInt x)) :
    Nat.gcd (Nat.gcd x.1 x.2.1) x.2.2 = 1 := by
  have := h ((Nat.gcd (Nat.gcd x.1 x.2.1) x.2.2 : ℕ) : ℤ) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [hermInt, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, dvd_zero]
    · exact_mod_cast (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact_mod_cast (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact_mod_cast Nat.gcd_dvd_right _ _)
  simpa [Int.isUnit_iff_natAbs_eq] using this

/-- **Hermite normal form, existence.** Every primitive integer matrix of determinant `N > 0` is
`γ * [[a, b], [0, d]]` with `γ ∈ SL(2, ℤ)` and `(a, b, d) ∈ primCosetReps N`. -/
theorem exists_hermInt (N : ℕ) [NeZero N] (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = N)
    (hprim : IsPrimMat M) :
    ∃ x ∈ primCosetReps N, ∃ γ : SL(2, ℤ), M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x := by
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨c', hc⟩ : ((Int.gcd (M 0 0) (M 1 0) : ℕ) : ℤ) ∣ M 0 0 := Int.gcd_dvd_left _ _
  obtain ⟨e', he⟩ : ((Int.gcd (M 0 0) (M 1 0) : ℕ) : ℤ) ∣ M 1 0 := Int.gcd_dvd_right _ _
  have hbez := Int.gcd_eq_gcd_ab (M 0 0) (M 1 0)
  set g : ℕ := Int.gcd (M 0 0) (M 1 0) with hg
  set u := Int.gcdA (M 0 0) (M 1 0)
  set v := Int.gcdB (M 0 0) (M 1 0)
  have hgpos : (0 : ℤ) < g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · exfalso
      rw [h0] at hc he
      simp only [Nat.cast_zero, zero_mul] at hc he
      rw [Matrix.det_fin_two, hc, he] at hdet
      simp at hdet
      omega
    · exact_mod_cast h0
  have hu : u * c' + v * e' = 1 := by
    apply mul_left_cancel₀ hgpos.ne'
    calc (g : ℤ) * (u * c' + v * e') = u * (g * c') + v * (g * e') := by ring
      _ = u * M 0 0 + v * M 1 0 := by rw [← hc, ← he]
      _ = g * 1 := by linarith
  set b0 := u * M 0 1 + v * M 1 1 with hb0
  set d0 := -e' * M 0 1 + c' * M 1 1 with hd0
  set k := b0 / d0 with hk
  let A : SL(2, ℤ) := ⟨!![u + k * e', v - k * c'; -e', c'], by
    rw [Matrix.det_fin_two_of]; linear_combination hu⟩
  have hAM : (A : Matrix (Fin 2) (Fin 2) ℤ) * M = !![(g : ℤ), b0 - d0 * k; 0, d0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_two,
      cons_val_one, hb0, hd0, neg_mul, A]
    all_goals (try rw [hc, he])
    all_goals first | ring1 | linear_combination (g : ℤ) * hu
  have hdetH : (g : ℤ) * d0 = N := by
    have := congrArg Matrix.det hAM
    rw [Matrix.det_mul, A.2, one_mul, hdet, Matrix.det_fin_two_of] at this
    linarith
  have hd0pos : 0 < d0 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hbnn : 0 ≤ b0 - d0 * k := by
    rw [hk, ← Int.emod_def]; exact Int.emod_nonneg _ hd0pos.ne'
  have hblt : b0 - d0 * k < d0 := by
    rw [hk, ← Int.emod_def]; exact Int.emod_lt_of_pos _ hd0pos
  have hH : hermInt (g, (b0 - d0 * k).toNat, d0.toNat) = !![(g : ℤ), b0 - d0 * k; 0, d0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermInt, Int.toNat_of_nonneg hbnn,
      Int.toNat_of_nonneg hd0pos.le]
  have hprimH : IsPrimMat (hermInt (g, (b0 - d0 * k).toNat, d0.toNat)) := by
    rw [hH, ← hAM]; exact hprim.mul_left A
  refine ⟨(g, (b0 - d0 * k).toNat, d0.toNat), ?_, A⁻¹, ?_⟩
  · rw [mem_primCosetReps_iff]
    refine ⟨?_, ?_, gcd_eq_one_of_isPrimMat_hermInt hprimH⟩
    · have : ((g * d0.toNat : ℕ) : ℤ) = N := by
        push_cast; rw [Int.toNat_of_nonneg hd0pos.le]; exact hdetH
      exact_mod_cast this
    · simp only; omega
  · rw [hH, ← hAM, ← Matrix.mul_assoc, coe_inv_mul, Matrix.one_mul]

/-- For `x ∈ primCosetReps N`, `det (cosetMatrix x) ≠ 0`. -/
theorem det_cosetMatrix_ne_zero {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N) :
    (cosetMatrix x).det ≠ 0 := by
  have := pos_of_mem_primCosetReps hx
  rw [det_cosetMatrix]; have : (0 : ℝ) < x.1 := by exact_mod_cast this.1
  have : (0 : ℝ) < x.2.2 := by exact_mod_cast (pos_of_mem_primCosetReps hx).2
  positivity

/-- The image of `γ ∈ SL(2, ℤ)` in `GL (Fin 2) ℝ` has as underlying matrix the image of `γ` under
`ℤ → ℝ`. -/
theorem coe_toGL_map (γ : SL(2, ℤ)) :
    (((γ : GL (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp

/-- The underlying matrix of `GeneralLinearGroup.mkOfDetNeZero A h` is `A`. -/
theorem coe_mkOfDetNeZero {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det ≠ 0) :
    ((GeneralLinearGroup.mkOfDetNeZero A h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = A := rfl

/-- The underlying real matrix of the product of `γ ∈ SL(2, ℤ)` and `cosetMatrix x` in
`GL (Fin 2) ℝ` is the image of the integer matrix `γ * hermInt x`. -/
theorem coe_mul_cosetGL {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (γ : SL(2, ℤ)) :
    (((γ : GL (Fin 2) ℝ) * GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x)
        (det_cosetMatrix_ne_zero hx) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x).map (Int.cast : ℤ → ℝ) := by
  rw [Units.val_mul, coe_toGL_map, coe_mkOfDetNeZero, cosetMatrix_eq]
  exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm

/-- The underlying real matrix of the product of `cosetMatrix x` and `γ ∈ SL(2, ℤ)` in
`GL (Fin 2) ℝ` is the image of the integer matrix `hermInt x * γ`. -/
theorem coe_cosetGL_mul {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (γ : SL(2, ℤ)) :
    ((GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x) (det_cosetMatrix_ne_zero hx) *
        (γ : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (hermInt x * (γ : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ) := by
  rw [Units.val_mul, coe_toGL_map, coe_mkOfDetNeZero, cosetMatrix_eq]
  exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm

/-- If `hermInt x * γ = γ' * hermInt y`, then `cosetMap x (γ • τ) = γ' • cosetMap y τ`. -/
theorem cosetMap_smul_eq {N : ℕ} [NeZero N] {x y : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (hy : y ∈ primCosetReps N) {γ γ' : SL(2, ℤ)}
    (h : hermInt x * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * hermInt y)
    (τ : ℍ) : cosetMap x (γ • τ) = γ' • cosetMap y τ := by
  rw [cosetMap_eq (det_cosetMatrix_ne_zero hx), cosetMap_eq (det_cosetMatrix_ne_zero hy),
    ModularGroup.sl_moeb, ModularGroup.sl_moeb, ← mul_smul, ← mul_smul]
  congr 1
  apply Units.ext
  rw [coe_cosetGL_mul hx, coe_mul_cosetGL hy, h]

/-- For `x ∈ primCosetReps N` and `γ ∈ SL(2, ℤ)`, the normal form of `hermInt x * γ`:
`hermInt x * γ = γ' * hermInt y` for some `y ∈ primCosetReps N` and `γ' ∈ SL(2, ℤ)`. -/
theorem exists_step {N : ℕ} [NeZero N] {x : ℕ × ℕ × ℕ} (hx : x ∈ primCosetReps N)
    (γ : SL(2, ℤ)) :
    ∃ y ∈ primCosetReps N, ∃ γ' : SL(2, ℤ),
      hermInt x * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ' : Matrix (Fin 2) (Fin 2) ℤ) * hermInt y := by
  have hdet : (hermInt x * (γ : Matrix (Fin 2) (Fin 2) ℤ)).det = N := by
    rw [Matrix.det_mul, det_hermInt, γ.2, mul_one]
    exact_mod_cast (mem_primCosetReps_iff.1 hx).1
  obtain ⟨y, hy, γ', h⟩ := exists_hermInt N _ hdet ((isPrimMat_hermInt hx).mul_right γ)
  exact ⟨y, hy, γ', h⟩

/-- Right multiplication by `γ ∈ SL(2, ℤ)` permutes the cosets: there is a permutation `σ` of
`primCosetReps N` such that `cosetMap x (γ • τ) = γ' • cosetMap (σ x) τ` for some `γ' ∈ SL(2, ℤ)`,
for every `x` and `τ`. -/
theorem exists_equiv_cosetMap_smul (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    ∃ σ : primCosetReps N ≃ primCosetReps N, ∀ (x : primCosetReps N) (τ : ℍ),
      ∃ γ' : SL(2, ℤ), cosetMap x (γ • τ) = γ' • cosetMap (σ x) τ := by
  choose y hy γ' h using fun x : primCosetReps N => exists_step x.2 γ
  let f : primCosetReps N → primCosetReps N := fun x => ⟨y x, hy x⟩
  have hinj : Function.Injective f := by
    intro x1 x2 hf
    have hy12 : y x1 = y x2 := congrArg Subtype.val hf
    have h1 := h x1
    have h2 := h x2
    rw [hy12] at h1
    have h3 : ((γ' x1 * (γ' x2)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x2.1 *
        (γ : Matrix (Fin 2) (Fin 2) ℤ) = hermInt x1.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [h1, Matrix.mul_assoc, h2, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((γ' x2)⁻¹ : SL(2, ℤ)).1, coe_inv_mul, Matrix.one_mul]
    have h4 := congrArg (· * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h3
    simp only [Matrix.mul_assoc, coe_mul_inv, Matrix.mul_one] at h4
    have h5 : ((γ' x1 * (γ' x2)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x2.1 =
        ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * hermInt x1.1 := by
      rw [h4, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    exact (Subtype.ext (eq_of_mul_hermInt_eq x2.2 x1.2 h5)).symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun x τ => ?_⟩
  exact ⟨γ' x, cosetMap_smul_eq x.2 (hy x) (h x) τ⟩

/-- A fixed point `τ` of a primitive integer matrix `M` of determinant `N` is `SL(2, ℤ)`-equivalent
to `cosetMap x τ` for some `x ∈ primCosetReps N`. -/
theorem exists_cosetMap_eq_smul_of_fixed {N : ℕ} [NeZero N] (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = N) (hprim : ∀ k : ℤ, (∀ i j, k ∣ M i j) → IsUnit k) (τ : ℍ)
    (hfix : (M 0 0 : ℂ) * τ + M 0 1 = τ * ((M 1 0 : ℂ) * τ + M 1 1)) :
    ∃ x ∈ primCosetReps N, ∃ γ : SL(2, ℤ), cosetMap x τ = γ • τ := by
  obtain ⟨x, hx, γ, hM⟩ := exists_hermInt N M hdet hprim
  refine ⟨x, hx, γ⁻¹, ?_⟩
  rw [eq_inv_smul_iff, cosetMap_eq (det_cosetMatrix_ne_zero hx), ModularGroup.sl_moeb, ← mul_smul]
  set P : GL (Fin 2) ℝ := (γ : GL (Fin 2) ℝ) * GeneralLinearGroup.mkOfDetNeZero (cosetMatrix x)
      (det_cosetMatrix_ne_zero hx) with hPdef
  have hP : (P : Matrix (Fin 2) (Fin 2) ℝ) = M.map (Int.cast : ℤ → ℝ) := by
    rw [hPdef, coe_mul_cosetGL hx, ← hM]
  have hpos : 0 < P.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hP]
    have : (M.map (Int.cast : ℤ → ℝ)).det = (N : ℝ) := by
      have := RingHom.map_det (Int.castRingHom ℝ) M
      simp only [eq_intCast, RingHom.mapMatrix_apply, Int.coe_castRingHom, hdet] at this
      rw [← this]; simp
    rw [this]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  ext
  rw [coe_smul_of_det_pos hpos, num, denom, hP, div_eq_iff]
  · simpa [mul_comm] using hfix
  · have := denom_ne_zero P τ
    simpa [denom, hP] using this

end RamanujanPetersson.Kronecker
