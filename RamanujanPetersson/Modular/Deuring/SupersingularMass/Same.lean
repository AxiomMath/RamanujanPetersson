module

public import RamanujanPetersson.Modular.Deuring.SupersingularMass.Inj

/-!
# Two curves with trace `2s`, `s² = q`, and the same `j` are `F`-isomorphic

Over a finite field `F` of characteristic `≠ 2` with `q = s²` elements, two nonsingular curves
`y² = x³ + a x + b` and `y² = x³ + a' x + b'` with trace of Frobenius `2s` and `a³ b'² = a'³ b²`
satisfy `(a', b') = (μ⁴ a, μ⁶ b)` for some `μ ∈ Fˣ`. Over the algebraic closure they are related by
a scaling `l`; since Frobenius acts on both curves as multiplication by `s`, `l ^ (q - 1) = 1`, so
`l ∈ F`.

## Main results

* `exists_scaling`: over an algebraically closed field, nonsingular short curves with
  `a³ b'² = a'³ b²` are related by a scaling.
* `exists_scaleAB_of_same_j`: over `F`, the scaling can be chosen in `Fˣ`.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open WeierstrassCurve WeierstrassCurve.Affine

/-- If `#F = s²` and `traceFrob W = 2s`, then over every field extension `K` of `F`, multiplication
by `s` sends each affine point `(x, y)` of `W` to `(x ^ #F, y ^ #F)`. -/
theorem frob_coords {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] (s : ℤ) (hq : (Fintype.card F : ℤ) = s ^ 2) (ht : traceFrob W = 2 * s)
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (x y : K)
    (h : (W.map (algebraMap F K)).toAffine.Nonsingular x y) :
    ∃ h', s • (Point.some x y h : (W.map (algebraMap F K)).toAffine.Point) =
      Point.some (x ^ Fintype.card F) (y ^ Fintype.card F) h' := by
  classical
  have := frob_pt_eq W s hq ht (K := K) (Point.some x y h)
  exact ⟨_, this.symm⟩

open Polynomial in
/-- An element of an extension `K` of a finite field `F` with `l ^ #F = l` comes from `F`. -/
theorem mem_range_algebraMap_of_pow_card {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (l : K) (hl : l ^ Fintype.card F = l) :
    l ∈ Set.range (algebraMap F K) := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  set f : K[X] := X ^ Fintype.card F - X with hf
  have hf0 : f ≠ 0 := X_pow_sub_X_ne_zero hq
  have hdeg : f.natDegree = Fintype.card F := by
    rw [hf, natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  let S : Finset K := Finset.univ.image (algebraMap F K)
  have hSc : S.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
  have hSsub : S ⊆ f.roots.toFinset := by
    intro z hz
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot, hf]
    simp [← map_pow, FiniteField.pow_card]
  have hle : f.roots.toFinset.card ≤ Fintype.card F :=
    (Multiset.toFinset_card_le _).trans (hdeg ▸ card_roots' f)
  have heq : S = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [hSc]; exact hle)
  have : l ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot, hf]
    simp [hl]
  rw [← heq] at this
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 this
  exact ⟨c, hc⟩

/-- Over an algebraically closed field, if `4a³ + 27b² ≠ 0`, `4a'³ + 27b'² ≠ 0` and
`a³ b'² = a'³ b²`, then `(a', b') = (l⁴ a, l⁶ b)` for some `l ≠ 0`. -/
theorem exists_scaling {K : Type*} [Field K] [IsAlgClosed K] (a b a' b' : K)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0)
    (hj : a ^ 3 * b' ^ 2 = a' ^ 3 * b ^ 2) :
    ∃ l : K, l ≠ 0 ∧ a' = l ^ 4 * a ∧ b' = l ^ 6 * b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by rintro rfl; simp at h
    have ha' : a' = 0 := by
      have : a' ^ 3 * b ^ 2 = 0 := by rw [← hj]; simp
      simpa [hb] using this
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (b' / b) (by norm_num : 0 < 6)
    have hb' : b' ≠ 0 := by rintro rfl; simp [ha'] at h'
    have hl0 : l ≠ 0 := by
      rintro rfl
      simp [eq_comm, div_eq_zero_iff, hb, hb'] at hl
    exact ⟨l, hl0, by simp [ha'], by rw [hl]; field_simp⟩
  by_cases hb : b = 0
  · subst hb
    have ha0 : a ≠ 0 := ha
    have hb' : b' = 0 := by
      have : a ^ 3 * b' ^ 2 = 0 := by rw [hj]; simp
      simpa [ha0] using this
    have ha' : a' ≠ 0 := by rintro rfl; simp [hb'] at h'
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (a' / a) (by norm_num : 0 < 4)
    have hl0 : l ≠ 0 := by
      rintro rfl
      simp [eq_comm, div_eq_zero_iff, ha0, ha'] at hl
    exact ⟨l, hl0, by rw [hl]; field_simp, by simp [hb']⟩
  · have ha' : a' ≠ 0 := by
      rintro rfl
      have : a ^ 3 * b' ^ 2 = 0 := by rw [hj]; simp
      have hb'0 : b' = 0 := by simpa [ha] using this
      simp [hb'0] at h'
    have hb' : b' ≠ 0 := by
      rintro rfl
      have : a' ^ 3 * b ^ 2 = 0 := by rw [← hj]; simp
      simp [ha', hb] at this
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (b' * a / (b * a')) (by norm_num : 0 < 2)
    have hl0 : l ≠ 0 := by
      rintro rfl
      simp [eq_comm, div_eq_zero_iff, ha, ha', hb, hb'] at hl
    have h4 : l ^ 4 = a' / a := by
      have : l ^ 4 = (l ^ 2) ^ 2 := by ring
      rw [this, hl]
      field_simp
      linear_combination hj
    refine ⟨l, hl0, ?_, ?_⟩
    · rw [h4]; field_simp
    · have h6 : l ^ 6 = b' / b := by
        have : l ^ 6 = l ^ 4 * l ^ 2 := by ring
        rw [this, h4, hl]
        field_simp
      rw [h6]; field_simp

open Polynomial in
/-- A nonsingular short curve over an algebraically closed field of characteristic `≠ 2` has a
point with both coordinates nonzero. -/
theorem exists_point_ne_zero {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (a b : K)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ (x y : K) (_hxy : (shortW a b).toAffine.Nonsingular x y), x ≠ 0 ∧ y ≠ 0 := by
  have : (shortW a b).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have h16 : (16 : K) ≠ 0 := by
      have : (16 : K) = 2 ^ 4 := by norm_num
      rw [this]; exact pow_ne_zero 4 h2
    rw [hΔ]
    exact mul_ne_zero (neg_ne_zero.mpr h16) h
  set g : K[X] := X * (X ^ 3 + C a * X + C b) with hg
  have hg0 : g ≠ 0 := by
    rw [hg]
    refine mul_ne_zero X_ne_zero ?_
    intro h0
    have := congrArg (fun p => p.coeff 3) h0
    simp [] at this
  have : ∃ x0, g.eval x0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg0 (Polynomial.funext fun x => by simpa using hcon x)
  obtain ⟨x0, hx0⟩ := this
  have hx : x0 ≠ 0 := by rintro rfl; simp [hg] at hx0
  have hf : x0 ^ 3 + a * x0 + b ≠ 0 := by
    intro h0; apply hx0; simp [hg, h0]
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (x0 ^ 3 + a * x0 + b) (by norm_num : 0 < 2)
  have hy : y0 ≠ 0 := by rintro rfl; simp at hy0; exact hf hy0.symm
  have heq : (shortW a b).toAffine.Equation x0 y0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [shortW]
    linear_combination hy0
  exact ⟨x0, y0, (WeierstrassCurve.Affine.equation_iff_nonsingular).1 heq, hx, hy⟩

/-- Let `F` be a finite field with `2 ≠ 0` and `#F = s²`. If the nonsingular curves
`shortW x.1 x.2` and `shortW y.1 y.2` both have trace of Frobenius `2s` and
`x.1³ y.2² = y.1³ x.2²`, then `scaleAB μ x = y` for some `μ ∈ Fˣ`. -/
theorem exists_scaleAB_of_same_j {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (s : ℤ) (hq : (Fintype.card F : ℤ) = s ^ 2)
    (x y : F × F) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    (tx : traceFrob (shortW x.1 x.2) = 2 * s) (ty : traceFrob (shortW y.1 y.2) = 2 * s)
    (hj : x.1 ^ 3 * y.2 ^ 2 = y.1 ^ 3 * x.2 ^ 2) : ∃ μ : Fˣ, scaleAB μ x = y := by
  classical
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  simp only at hx hy tx ty hj
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have hfi : Function.Injective f := f.injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h2
    rwa [map_ofNat f 2] at this
  have : (shortW a b).IsElliptic := shortW_isElliptic h2 a b hx
  have : (shortW a' b').IsElliptic := shortW_isElliptic h2 a' b' hy
  have hxK : 4 * f a ^ 3 + 27 * f b ^ 2 ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 hx
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
  have hyK : 4 * f a' ^ 3 + 27 * f b' ^ 2 ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 hy
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
  have hjK : f a ^ 3 * f b' ^ 2 = f a' ^ 3 * f b ^ 2 := by
    simpa using congrArg f hj
  obtain ⟨l, hl0, hl4, hl6⟩ := exists_scaling _ _ _ _ hxK hyK hjK
  set u : Kˣ := (Units.mk0 l hl0)⁻¹ with hu
  set C : VariableChange K := ⟨u, 0, 0, 0⟩ with hC
  set W : WeierstrassCurve K := (shortW a b).map (algebraMap F K) with hW
  set V : WeierstrassCurve K := (shortW a' b').map (algebraMap F K) with hV
  have hCV : C • W = V := by
    ext <;> simp only [hC, hu, hW, hV, shortW, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆, inv_inv, Units.val_mk0, map_a₁,
      map_a₂, map_a₃, map_a₄, map_a₆, map_zero, mul_zero, zero_mul, add_zero, sub_zero, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] <;>
      first | exact hl4.symm | exact hl6.symm
  have hVs : V = shortW (f a') (f b') := by
    ext <;> simp [hV, shortW, f]
  have hWf := frob_coords (shortW a b) s hq tx (K := K)
  have hVf : ∀ x y (h : (C • W).toAffine.Nonsingular x y),
      ∃ h', s • (Point.some x y h : (C • W).toAffine.Point) =
        Point.some (x ^ Fintype.card F) (y ^ Fintype.card F) h' := by
    rw [hCV]
    exact frob_coords (shortW a' b') s hq ty
  obtain ⟨x0, y0, hxy, hx0, hy0⟩ := exists_point_ne_zero h2K (f a') (f b') hyK
  have hxy' : (C • W).toAffine.Nonsingular x0 y0 := by rw [hCV, hVs]; exact hxy
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  have hupow := unit_pow_sub_one_eq_one W u s (Fintype.card F) hq0 hWf hVf x0 y0 hxy' hx0 hy0
  have hlq : l ^ Fintype.card F = l := by
    have hu' : ((u : Kˣ) : K) = l⁻¹ := by simp [hu]
    rw [hu', inv_pow] at hupow
    have : l ^ (Fintype.card F - 1) = 1 := by simpa using hupow
    obtain ⟨q', hq'⟩ : ∃ q', Fintype.card F = q' + 1 := ⟨Fintype.card F - 1, by omega⟩
    rw [hq', pow_succ]
    rw [hq'] at this
    simp only [Nat.add_sub_cancel] at this
    rw [this, one_mul]
  obtain ⟨m, hm⟩ := mem_range_algebraMap_of_pow_card l hlq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hl0 hm.symm
  refine ⟨Units.mk0 m hm0, ?_⟩
  simp only [scaleAB, Units.val_mk0, Prod.mk.injEq]
  constructor
  · apply hfi
    simp only [map_mul, map_pow, f, hm]
    exact hl4.symm
  · apply hfi
    simp only [map_mul, map_pow, f, hm]
    exact hl6.symm

end RamanujanPetersson.SS3
