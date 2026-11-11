module

public import RamanujanPetersson.Modular.Basic
public import RamanujanPetersson.Modular.Hecke.Cosets

/-!
# `T_m` as a sum of slash operators, and its `SL₂(ℤ)`-invariance

`T_m f = ∑_{ad = m, 0 ≤ b < d} f ∣₁₂ [[a, b], [0, d]]`, a sum over the set `R_m` of upper
triangular representatives of `SL₂(ℤ) \ {M ∈ M₂(ℤ) : det M = m}`. Right multiplication by
`γ ∈ SL₂(ℤ)` permutes these cosets, so the sum is `SL₂(ℤ)`-invariant when `f` is; it is holomorphic
when `f` is, and vanishes at `i∞` when `f` does.

## Main definitions

* `upper`: the matrix `[[a, b], [0, d]]` in `GL₂(ℝ)`.
* `hset`: the index set of `R_m`.

## Main results

* `hecke_expr_eq_sum_slash`: `T_m f` as a sum of slash operators.
* `sum_upper_slash_invariant`: the sum over `R_m` of the slashes of an `SL₂(ℤ)`-invariant function
  is `SL₂(ℤ)`-invariant.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold

/-- The matrix `[[a, b], [0, d]]` in `GL₂(ℝ)` (the identity if `a d = 0`). -/
def upper (a b d : ℕ) : GL (Fin 2) ℝ :=
  if h : a ≠ 0 ∧ d ≠ 0 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), b; 0, d]
      (by simp [Matrix.det_fin_two_of, h.1, h.2])
  else 1

/-- For `a, d ≠ 0`, `upper a b d` is the matrix `[[a, b], [0, d]]`. -/
theorem upper_val {a b d : ℕ} (ha : a ≠ 0) (hd : d ≠ 0) :
    ((upper a b d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; 0, d] := by
  simp [upper, ha, hd]

/-- For `a, d ≠ 0`, `upper a b d` is the image in `M₂(ℝ)` of the integer matrix `[[a, b], [0, d]]`.
-/
theorem upper_val_int {a b d : ℕ} (ha : a ≠ 0) (hd : d ≠ 0) :
    ((upper a b d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Int.castRingHom ℝ).mapMatrix !![(a : ℤ), b; 0, d] := by
  rw [upper_val ha hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The pairs `(a, b)` with `a ∣ m` and `0 ≤ b < m/a`: the index set of the representatives
`[[a, b], [0, m/a]]` of `SL₂(ℤ) \ {M ∈ M₂(ℤ) : det M = m}`. -/
def hset (m : ℕ) : Finset (Σ _ : ℕ, ℕ) := m.divisors.sigma fun a => Finset.range (m / a)

/-- `(a, b) ∈ hset m` iff `a ∣ m`, `m ≠ 0` and `b < m/a`. -/
theorem mem_hset {m : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ hset m ↔ (x.1 ∣ m ∧ m ≠ 0) ∧ x.2 < m / x.1 := by
  simp [hset, Finset.mem_sigma]

/-- For `a, d ≠ 0`, `(f ∣₁₂ [[a, b], [0, d]])(z) = (ad)¹¹ d⁻¹² f((az + b)/d)`. -/
theorem slash_upper (a b d : ℕ) (ha : a ≠ 0) (hd : d ≠ 0) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(12 : ℤ)] upper a b d) z =
      ((a : ℂ) * d) ^ 11 * (d : ℂ) ^ (-12 : ℤ) *
        f (ofComplex (((a : ℂ) * (z : ℂ) + b) / d)) := by
  have hdet : (upper a b d).det.val = (a : ℝ) * d := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, upper_val ha hd]
    simp [Matrix.det_fin_two_of]
  have hpos : 0 < (upper a b d).det.val := by
    rw [hdet]; positivity
  rw [ModularForm.slash_apply]
  have hden : denom (upper a b d) z = d := by
    simp [denom, upper_val ha hd]
  have hsm : ((upper a b d • z : ℍ) : ℂ) = ((a : ℂ) * (z : ℂ) + b) / d := by
    rw [coe_smul_of_det_pos hpos]
    simp [num, denom, upper_val ha hd]
  have : (upper a b d • z) = ofComplex (((a : ℂ) * (z : ℂ) + b) / d) := by
    rw [← hsm, ofComplex_apply]
  rw [this, hden, hdet, σ, ite_eq_left hpos]
  simp only [ContinuousAlgEquiv.refl_apply]
  rw [abs_of_pos (by positivity)]
  push_cast
  norm_num
  ring

/-- For `m ≥ 1`, the function `heckeFun m f`, written out, is the sum over `(a, b) ∈ hset m` of
`f ∣₁₂ [[a, b], [0, m/a]]`. -/
theorem hecke_expr_eq_sum_slash (m : ℕ) (hm : 1 ≤ m) (f : ℍ → ℂ) :
    (fun z : ℍ => (m : ℂ) ^ 11 * ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
      ((m / a : ℕ) : ℂ) ^ (-12 : ℤ) *
        f (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / a : ℕ) : ℂ)))) =
      ∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1) := by
  ext z
  rw [Finset.sum_apply, hset, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hadiv : a ∣ m := Nat.dvd_of_mem_divisors ha
  have ha0 : a ≠ 0 := (Nat.pos_of_mem_divisors ha).ne'
  have hd0 : m / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hadiv)
    (Nat.pos_of_ne_zero ha0)).ne'
  rw [slash_upper a b _ ha0 hd0]
  have : (a : ℂ) * ((m / a : ℕ) : ℂ) = m := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hadiv]
  rw [this]
  ring

/-- The image of `γ ∈ SL₂(ℤ)` in `GL₂(ℝ)` has as underlying matrix the image of `γ` under `ℤ → ℝ`.
-/
theorem mapGL_val (γ : SL(2, ℤ)) :
    ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Int.castRingHom ℝ).mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; simp

/-- Right multiplication by `γ ∈ SL₂(ℤ)` permutes the cosets `SL₂(ℤ) \ M_m`: for `(a, b) ∈ hset m`,
`[[a, b], [0, m/a]] γ = δ [[a', b'], [0, m/a']]` for some `(a', b') ∈ hset m` and `δ ∈ SL₂(ℤ)`. -/
theorem upper_mul_exists (m : ℕ) (hm : 1 ≤ m) (x : Σ _ : ℕ, ℕ) (hx : x ∈ hset m) (γ : SL(2, ℤ)) :
    ∃ (y : Σ _ : ℕ, ℕ) (δ : SL(2, ℤ)), y ∈ hset m ∧
      upper x.1 x.2 (m / x.1) * mapGL ℝ γ = mapGL ℝ δ * upper y.1 y.2 (m / y.1) := by
  obtain ⟨⟨hxa, hm0⟩, hxb⟩ := mem_hset.mp hx
  have ha0 : x.1 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hxa; exact hm0 hxa
  have hd0 : m / x.1 ≠ 0 := by omega
  set N : Matrix (Fin 2) (Fin 2) ℤ :=
    !![(x.1 : ℤ), x.2; 0, ((m / x.1 : ℕ) : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) with hN
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = m := by
    have h1 : N.det = m := by
      rw [hN, Matrix.det_mul, γ.det_coe, mul_one, Matrix.det_fin_two_of]
      have : ((x.1 : ℤ)) * ((m / x.1 : ℕ) : ℤ) = m := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hxa]
      linarith
    rw [Matrix.det_fin_two] at h1
    exact h1
  obtain ⟨ε, a, b, hadiv, hb, hε⟩ := exists_hnf m hm _ _ _ _ hdet
  have hε' : (ε : Matrix (Fin 2) (Fin 2) ℤ) * N = !![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)] := by
    rw [Matrix.eta_fin_two N]; exact hε
  refine ⟨⟨a, b⟩, ε⁻¹, mem_hset.mpr ⟨⟨hadiv, hm0⟩, hb⟩, ?_⟩
  have ha0' : a ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hadiv; exact hm0 hadiv
  have hd0' : m / a ≠ 0 := by omega
  have hint : N = ((ε⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      !![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)] := by
    rw [← hε', ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, mapGL_val, mapGL_val, upper_val_int ha0 hd0,
    upper_val_int ha0' hd0', ← map_mul, ← map_mul, ← hint]

/-- Uniqueness: two members of `R_m` in the same left `SL₂(ℤ)`-coset coincide. -/
theorem upper_unique (m : ℕ) (x y : Σ _ : ℕ, ℕ) (hx : x ∈ hset m) (hy : y ∈ hset m)
    (δ : SL(2, ℤ))
    (h : upper x.1 x.2 (m / x.1) = mapGL ℝ δ * upper y.1 y.2 (m / y.1)) : x = y := by
  obtain ⟨⟨hxa, hm0⟩, hxb⟩ := mem_hset.mp hx
  obtain ⟨⟨hya, -⟩, hyb⟩ := mem_hset.mp hy
  have ha0 : x.1 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hxa; exact hm0 hxa
  have hb0 : y.1 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hya; exact hm0 hya
  have hd0 : m / x.1 ≠ 0 := by omega
  have hd0' : m / y.1 ≠ 0 := by omega
  have h2 := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ)) h
  simp only [Units.val_mul, mapGL_val, upper_val_int ha0 hd0, upper_val_int hb0 hd0',
    ← map_mul] at h2
  have h3 : (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![(y.1 : ℤ), y.2; 0, ((m / y.1 : ℕ) : ℤ)] =
      !![(x.1 : ℤ), x.2; 0, ((m / x.1 : ℕ) : ℤ)] := by
    ext i j
    have := congrFun (congrFun h2 i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    exact Int.cast_injective (α := ℝ) (by simpa using this.symm)
  have := hnf_unique _ _ _ _ _ _ (by positivity : (0 : ℤ) < y.1) (by positivity : (0 : ℤ) < x.1)
    (by exact_mod_cast Nat.pos_of_ne_zero hd0') (by exact_mod_cast Nat.pos_of_ne_zero hd0)
    (by positivity) (by exact_mod_cast hyb) (by positivity) (by exact_mod_cast hxb) δ h3
  obtain ⟨h1, h2, -⟩ := this
  exact Sigma.ext (by exact_mod_cast h1.symm) (heq_of_eq (by exact_mod_cast h2.symm))

/-- The sum over `R_m` of slashes of an `SL₂(ℤ)`-invariant function is `SL₂(ℤ)`-invariant. -/
theorem sum_upper_slash_invariant (m : ℕ) (hm : 1 ≤ m) (f : ℍ → ℂ)
    (hf : ∀ γ : SL(2, ℤ), f ∣[(12 : ℤ)] γ = f) (γ : SL(2, ℤ)) :
    (∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1)) ∣[(12 : ℤ)] γ =
      ∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1) := by
  rw [← Finset.sum_coe_sort (hset m), SlashAction.sum_slash]
  have key : ∀ x : hset m, ∃ (y : hset m) (δ : SL(2, ℤ)),
      upper x.1.1 x.1.2 (m / x.1.1) * mapGL ℝ γ = mapGL ℝ δ * upper y.1.1 y.1.2 (m / y.1.1) :=
    fun x => by
      obtain ⟨y, δ, hy, h⟩ := upper_mul_exists m hm x.1 x.2 γ
      exact ⟨⟨y, hy⟩, δ, h⟩
  choose σ δ hσ using key
  have hinj : Function.Injective σ := by
    intro x x' hxx
    have h1 := hσ x
    have h2 := hσ x'
    rw [hxx] at h1
    have hR : upper x.1.1 x.1.2 (m / x.1.1) =
        mapGL ℝ (δ x * (δ x')⁻¹) * upper x'.1.1 x'.1.2 (m / x'.1.1) := by
      have e1 := eq_mul_inv_of_mul_eq h1
      have e2 : upper (σ x').1.1 (σ x').1.2 (m / (σ x').1.1) =
          (mapGL ℝ (δ x'))⁻¹ * (upper x'.1.1 x'.1.2 (m / x'.1.1) * mapGL ℝ γ) :=
        eq_inv_mul_of_mul_eq h2.symm
      rw [e1, e2]
      simp [mul_assoc]
    exact Subtype.ext (upper_unique m _ _ x.2 x'.2 _ hR)
  have hbij := Finite.injective_iff_bijective.mp hinj
  rw [← Equiv.sum_comp (Equiv.ofBijective σ hbij)
    (fun y : hset m => f ∣[(12 : ℤ)] upper y.1.1 y.1.2 (m / y.1.1))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = f ∣[(12 : ℤ)] upper (σ x).1.1 (σ x).1.2 (m / (σ x).1.1)
  have hs : ∀ (g : ℍ → ℂ) (A : GL (Fin 2) ℝ), g ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ) = g ∣[(12 : ℤ)] γ :=
    fun _ _ => rfl
  rw [show ((f ∣[(12 : ℤ)] upper x.1.1 x.1.2 (m / x.1.1)) ∣[(12 : ℤ)] γ) =
      (f ∣[(12 : ℤ)] upper x.1.1 x.1.2 (m / x.1.1)) ∣[(12 : ℤ)] (mapGL ℝ γ) from rfl,
    ← SlashAction.slash_mul, hσ x, SlashAction.slash_mul]
  have := hf (δ x)
  rw [show f ∣[(12 : ℤ)] (δ x) = f ∣[(12 : ℤ)] (mapGL ℝ (δ x)) from rfl] at this
  rw [this]

/-- The sum over `R_m` of the weight-12 slashes of a holomorphic function is holomorphic. -/
theorem sum_upper_mdifferentiable (m : ℕ) (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1)) := by
  refine Finset.sum_induction _ (fun g => MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (fun g h hg hh => hg.add hh) mdifferentiable_const fun x _ => ?_
  exact hf.slash 12 _

/-- For `m ≥ 1`, the sum over `R_m` of the weight-12 slashes of a function vanishing at `i∞`
vanishes at `i∞`. -/
theorem sum_upper_isZeroAtImInfty (m : ℕ) (_hm : 1 ≤ m) (f : ℍ → ℂ) (hf : IsZeroAtImInfty f) :
    IsZeroAtImInfty (∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1)) := by
  refine Finset.sum_induction _ (fun g => IsZeroAtImInfty g)
    (fun g h hg hh => hg.add hh) (Filter.zero_zeroAtFilter _) fun x hx => ?_
  obtain ⟨⟨hxa, hm0⟩, hxb⟩ := mem_hset.mp hx
  have ha0 : x.1 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hxa; exact hm0 hxa
  have hd0 : m / x.1 ≠ 0 := by omega
  refine IsZeroAtImInfty.slash 12 ?_ hf
  simp [upper_val ha0 hd0]

end RamanujanPetersson
