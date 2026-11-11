module

public import RamanujanPetersson.Modular.ES.PZ.Region
public import RamanujanPetersson.Modular.ES.FormStab

/-!
# Conjugacy up to sign, and finite sums over sets of matrices

Conjugation `cj γ M = γ⁻¹ M γ` of integer `2 × 2` matrices by `γ ∈ SL₂(ℤ)`, the basic properties of
the relation `PMConj` (conjugacy up to sign), finiteness of supports on sets of matrices of fixed
determinant, and additivity of finite sums `∑ᶠ N ∈ s, f N`.

## Main definitions

* `cj`: conjugation `γ⁻¹ M γ` by `γ ∈ SL₂(ℤ)`.

## Main results

* `pmConj_symm`, `pmConj_trans`: `PMConj` is symmetric and transitive.
* `pmConj_scalar`: a scalar matrix is related by `PMConj` only to itself and its negative.
* `supp_fin_hat`: if `g` vanishes at every matrix of determinant `n` with an entry of absolute
  value greater than `n`, then `pzHat g` has finite support on every set of matrices of determinant
  `n`.
* `finsum_class_neg`: sums over a `PMConj`-class are invariant under `N ↦ -N`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-! ### `PMConj` basics -/


/-- Conjugation `γ⁻¹ M γ` by `γ ∈ SL₂(ℤ)`. -/
def cj (γ : SL2Z) (M : Mat2) : Mat2 := (γ⁻¹ : SL2Z).1 * M * γ.1

/-- `det (γ⁻¹ M γ) = det M`. -/
theorem cj_det (γ : SL2Z) (M : Mat2) : (cj γ M).det = M.det := by
  rw [cj, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe]; simp

/-- `tr (γ⁻¹ M γ) = tr M`. -/
theorem cj_trace (γ : SL2Z) (M : Mat2) : (cj γ M).trace = M.trace := by
  unfold cj
  rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
  simp

/-- `cj γ (-M) = -cj γ M`. -/
theorem cj_neg (γ : SL2Z) (M : Mat2) : cj γ (-M) = -cj γ M := by
  simp [cj]

/-- `cj γ (-M) = -cj γ M`. -/
theorem cj_neg_arg (γ : SL2Z) (M : Mat2) : cj γ (-M) = -cj γ M := cj_neg γ M

/-- `cj δ (cj γ M) = cj (γ * δ) M`. -/
theorem cj_mul (γ δ : SL2Z) (M : Mat2) : cj δ (cj γ M) = cj (γ * δ) M := by
  simp [cj, mul_assoc]

/-- `cj 1 M = M`. -/
theorem cj_one (M : Mat2) : cj 1 M = M := by simp [cj]

/-- `PMConj M N` iff `N = cj γ M` or `N = -cj γ M` for some `γ ∈ SL₂(ℤ)`. -/
theorem pmConj_iff {M N : Mat2} : PMConj M N ↔ ∃ γ : SL2Z, N = cj γ M ∨ N = -cj γ M := Iff.rfl

/-- `PMConj` is reflexive. -/
theorem pmConj_refl (M : Mat2) : PMConj M M := ⟨1, Or.inl (cj_one M).symm⟩

/-- `cj γ⁻¹ (cj γ M) = M`. -/
theorem cj_cj_inv (γ : SL2Z) (M : Mat2) : cj γ⁻¹ (cj γ M) = M := by
  rw [cj_mul]; simp [cj_one]

/-- `cj γ (cj γ⁻¹ M) = M`. -/
theorem cj_inv_cj (γ : SL2Z) (M : Mat2) : cj γ (cj γ⁻¹ M) = M := by
  rw [cj_mul]; simp [cj_one]

/-- Matrices related by `PMConj` have the same determinant. -/
theorem pmConj_det {M N : Mat2} (h : PMConj M N) : N.det = M.det := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact cj_det γ M
  · rw [Matrix.det_neg]; simpa using cj_det γ M

/-- Matrices related by `PMConj` have the same squared trace. -/
theorem pmConj_trace_sq {M N : Mat2} (h : PMConj M N) : N.trace ^ 2 = M.trace ^ 2 := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · rw [cj_trace]
  · rw [Matrix.trace_neg, neg_sq, cj_trace]

/-- `PMConj M (-N) ↔ PMConj M N`. -/
theorem pmConj_neg {M N : Mat2} : PMConj M (-N) ↔ PMConj M N := by
  simp only [pmConj_iff]
  constructor
  · rintro ⟨γ, h | h⟩
    · exact ⟨γ, Or.inr (neg_eq_iff_eq_neg.mp h)⟩
    · exact ⟨γ, Or.inl (neg_inj.mp h)⟩
  · rintro ⟨γ, h | h⟩
    · exact ⟨γ, Or.inr (by rw [h])⟩
    · exact ⟨γ, Or.inl (by rw [h, neg_neg])⟩

/-- `PMConj` is symmetric. -/
theorem pmConj_symm {M N : Mat2} (h : PMConj M N) : PMConj N M := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact pmConj_iff.mpr ⟨γ⁻¹, Or.inl (by rw [cj_cj_inv])⟩
  · refine pmConj_iff.mpr ⟨γ⁻¹, Or.inr ?_⟩
    rw [cj_neg, cj_cj_inv]; simp

/-- `PMConj` is transitive. -/
theorem pmConj_trans {M N P : Mat2} (h : PMConj M N) (h' : PMConj N P) : PMConj M P := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h <;> obtain ⟨δ, rfl | rfl⟩ := pmConj_iff.mp h' <;>
    refine pmConj_iff.mpr ⟨γ * δ, ?_⟩
  · exact Or.inl (by rw [cj_mul])
  · exact Or.inr (by rw [cj_mul])
  · exact Or.inr (by rw [cj_neg, cj_mul])
  · exact Or.inl (by rw [cj_neg, cj_mul]; simp)

/-- `PMConj (-M) N ↔ PMConj M N`. -/
theorem pmConj_neg_left {M N : Mat2} : PMConj (-M) N ↔ PMConj M N := by
  simp only [pmConj_iff, cj_neg_arg]
  constructor <;> rintro ⟨γ, h⟩ <;> exact ⟨γ, by rcases h with h | h <;> simp [h]⟩

/-- A scalar matrix `M` (`M 0 1 = M 1 0 = 0`, `M 0 0 = M 1 1`) is fixed by every conjugation. -/
theorem cj_scalar {M : Mat2} (hM : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) (γ : SL2Z) :
    cj γ M = M := by
  obtain ⟨h1, h2, h3⟩ := hM
  have : M = M 0 0 • (1 : Mat2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  rw [this]
  simp only [cj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp

/-- If `M` is a scalar matrix and `PMConj M N`, then `N = M` or `N = -M`. -/
theorem pmConj_scalar {M N : Mat2} (hM : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) (h : PMConj M N) :
    N = M ∨ N = -M := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact Or.inl (cj_scalar hM γ)
  · exact Or.inr (by rw [cj_scalar hM γ])

/-- If `PMConj M N`, then `PMConj M (γ⁻¹ N γ)` for every `γ ∈ SL₂(ℤ)`. -/
theorem pmConj_conj {M N : Mat2} (h : PMConj M N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    PMConj M ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1) := by
  obtain ⟨δ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact pmConj_iff.mpr ⟨δ * γ, Or.inl (by rw [← cj_mul]; rfl)⟩
  · exact pmConj_iff.mpr ⟨δ * γ, Or.inr (by rw [← cj_mul]; exact cj_neg γ (cj δ M))⟩

/-! ### Finite sums over sets of matrices of fixed determinant -/

/-- The set of `N : Mat2` whose entries all have absolute value at most `n` is finite. -/
theorem finite_bdd (n : ℕ) : {N : Mat2 | ∀ i j, |N i j| ≤ n}.Finite := by
  have : {N : Mat2 | ∀ i j, |N i j| ≤ n} =
      Set.pi Set.univ
        (fun _ : Fin 2 => Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(n : ℤ)) n)) := by
    ext N
    simp only [Set.mem_ofPred_eq, abs_le]
    exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
  rw [this]
  exact Set.Finite.pi (fun i => Set.Finite.pi (fun j => Set.finite_Icc _ _))

/-- If every `M` of determinant `n` with `g M ≠ 0` has entries of absolute value at most `n`, then
`g` has finite support on every set `s` of matrices of determinant `n`. -/
theorem supp_fin (g : Mat2 → ℚ) (n : ℕ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (s : Set Mat2) (hs : ∀ N ∈ s, N.det = n) : (s ∩ Function.support g).Finite :=
  (finite_bdd n).subset (fun N ⟨h1, h2⟩ => hg N (hs N h1) h2)

/-- If every `M` of determinant `n` with `g M ≠ 0` has entries of absolute value at most `n`, then
`N ↦ g (-N)` has finite support on every set `s` of matrices of determinant `n`. -/
theorem supp_fin_neg (g : Mat2 → ℚ) (n : ℕ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (s : Set Mat2) (hs : ∀ N ∈ s, N.det = n) :
    (s ∩ Function.support (fun N => g (-N))).Finite :=
  (finite_bdd n).subset (fun N ⟨h1, h2⟩ i j => by
    have := hg (-N) (by simp [Matrix.det_neg, hs N h1]) h2 i j
    simpa using this)

/-- If every `M` of determinant `n` with `g M ≠ 0` has entries of absolute value at most `n`, then
`pzHat g` has finite support on every set `s` of matrices of determinant `n`. -/
theorem supp_fin_hat (g : Mat2 → ℚ) (n : ℕ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (s : Set Mat2) (hs : ∀ N ∈ s, N.det = n) : (s ∩ Function.support (pzHat g)).Finite := by
  refine ((supp_fin g n hg s hs).union (supp_fin_neg g n hg s hs)).subset ?_
  rintro N ⟨h1, h2⟩
  by_cases h : g N = 0
  · right; refine ⟨h1, ?_⟩
    intro h'; apply h2; simp [pzHat, h, h']
  · exact Or.inl ⟨h1, h⟩

/-- `pzHat g (-N) = pzHat g N`. -/
theorem pzHat_neg (g : Mat2 → ℚ) (N : Mat2) : pzHat g (-N) = pzHat g N := by
  simp [pzHat, add_comm]

/-- The sum of `g (-N)` over the `PMConj`-class of `M₀` equals the sum of `g N` over it. -/
theorem finsum_class_neg (M₀ : Mat2) (g : Mat2 → ℚ) :
    ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, g (-N) = ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, g N := by
  refine finsum_mem_eq_of_bijOn (fun N => -N) ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
  · intro N hN; exact pmConj_neg.mpr hN
  · intro a _ b _ h; exact neg_injective h
  · intro N hN; exact ⟨-N, pmConj_neg.mpr hN, neg_neg N⟩

/-- Every matrix in the `PMConj`-class of a matrix `M₀` of determinant `n` has determinant `n`. -/
theorem class_det {M₀ : Mat2} {n : ℕ} (hM₀ : M₀.det = n) :
    ∀ N ∈ {N : Mat2 | PMConj M₀ N}, N.det = n := fun _ h => (pmConj_det h).trans hM₀

/-- `∑ᶠ i ∈ s, (f i + g i) = ∑ᶠ i ∈ s, f i + ∑ᶠ i ∈ s, g i` if `f` and `g` have finite support on
`s`. -/
theorem fm_add {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    ∑ᶠ i ∈ s, (f i + g i) = ∑ᶠ i ∈ s, f i + ∑ᶠ i ∈ s, g i := by
  simp only [finsum_mem_def]
  have h1 : (Function.support (s.indicator f)).Finite := by
    rw [Set.support_indicator]; exact hf
  have h2 : (Function.support (s.indicator g)).Finite := by
    rw [Set.support_indicator]; exact hg
  rw [← finsum_add_distrib h1 h2]
  congr 1; ext i
  by_cases hi : i ∈ s <;> simp [hi]

/-- `∑ᶠ i ∈ s, (f i - g i) = ∑ᶠ i ∈ s, f i - ∑ᶠ i ∈ s, g i` if `f` and `g` have finite support on
`s`. -/
theorem fm_sub {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    ∑ᶠ i ∈ s, (f i - g i) = ∑ᶠ i ∈ s, f i - ∑ᶠ i ∈ s, g i := by
  have : ∑ᶠ i ∈ s, (f i - g i) = ∑ᶠ i ∈ s, (f i + (-g i)) :=
    finsum_mem_congr rfl (fun i _ => sub_eq_add_neg _ _)
  rw [this, fm_add hf (by simpa [Function.support_neg] using hg)]
  have : ∑ᶠ i ∈ s, -g i = - ∑ᶠ i ∈ s, g i := by
    simp only [finsum_mem_def]
    rw [← finsum_neg_distrib]; congr 1; ext i
    by_cases hi : i ∈ s <;> simp [hi]
  rw [this, sub_eq_add_neg]

/-- If `s` and `t` meet the support of `f` in the same set, then `∑ᶠ i ∈ s, f i = ∑ᶠ i ∈ t, f i`.
-/
theorem fm_congr_supp {α : Type*} {s t : Set α} {f : α → ℚ}
    (h : s ∩ Function.support f = t ∩ Function.support f) :
    ∑ᶠ i ∈ s, f i = ∑ᶠ i ∈ t, f i := by
  simp only [finsum_mem_def]
  congr 1; ext i
  by_cases hf : f i = 0
  · simp [Set.indicator, hf]
  · have : i ∈ s ↔ i ∈ t := by
      have := Set.ext_iff.mp h i
      simpa [hf] using this
    by_cases hi : i ∈ s
    · simp [hi, this.mp hi]
    · simp [hi, show i ∉ t from fun h' => hi (this.mpr h')]

/-- If `f` and `g` have finite support on `s`, so does `i ↦ f i + g i`. -/
theorem FS_add {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    (s ∩ Function.support (fun i => f i + g i)).Finite :=
  (hf.union hg).subset (fun i ⟨hs, h⟩ => by
    by_cases h' : f i = 0
    · right; exact ⟨hs, fun h'' => h (by simp [h', h''])⟩
    · exact Or.inl ⟨hs, h'⟩)

/-- If `f` and `g` have finite support on `s`, so does `i ↦ f i - g i`. -/
theorem FS_sub {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    (s ∩ Function.support (fun i => f i - g i)).Finite :=
  (hf.union hg).subset (fun i ⟨hs, h⟩ => by
    by_cases h' : f i = 0
    · right; exact ⟨hs, fun h'' => h (by simp [h', h''])⟩
    · exact Or.inl ⟨hs, h'⟩)

/-- `∑ᶠ i ∈ s, -f i = -∑ᶠ i ∈ s, f i`. -/
theorem fm_neg {α : Type*} {s : Set α} (f : α → ℚ) :
    ∑ᶠ i ∈ s, -f i = -∑ᶠ i ∈ s, f i := by
  simp only [finsum_mem_def]
  rw [← finsum_neg_distrib]; congr 1; ext i
  by_cases hi : i ∈ s <;> simp [hi]

end RamanujanPetersson
