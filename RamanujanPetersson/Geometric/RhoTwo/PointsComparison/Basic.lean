module

public import RamanujanPetersson.EllipticSums
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassCubicCharts
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassCubicPoints
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamily
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount

/-!
# The `K`-points of the plane cubic `projOf W`

For a Weierstrass curve `W` over a field `K`, an affine solution `(x, y)` gives a `K`-point of
`projOf W` in the chart `D₊(z)`, and there is the point at infinity. When `Δ ≠ 0`, these give a
bijection `toPts W` from Mathlib's `W.toAffine.Point` onto the `K`-points of `projOf W` over `K`.

## Main definitions

* `evalAffine W x y h`: evaluation `K[x, y]/(f) → K` at an affine solution `(x, y)`.
* `ptSome W x y h`, `ptZero W`: the `K`-point of an affine solution, and the point at infinity.
* `toPts W`: the map `W.toAffine.Point → (projOf W)(K)`.

## Main results

* `toPts_bijective`: for `Δ ≠ 0`, `toPts W` is bijective.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
  Stacks.EtaleCohomology CategoryTheory

namespace RamanujanPetersson.PtsCmp

variable {K : Type} [Field K] (W : WeierstrassCurve K)

/-- The `K`-algebra map `K[x,y]/(f) → K` evaluating at an affine solution. -/
def evalAffine (x y : K) (h : W.toAffine.Equation x y) : W.toAffine.CoordinateRing →+* K :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (RingHom.id K) x) y (by
    rw [WeierstrassCurve.Affine.equation_iff] at h
    simp only [WeierstrassCurve.Affine.polynomial, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom, RingHom.id_apply]
    linear_combination h)

/-- `evalAffine W x y h` is the identity on `K`. -/
lemma evalAffine_algebraMap (x y : K) (h : W.toAffine.Equation x y) (a : K) :
    evalAffine W x y h (algebraMap K W.toAffine.CoordinateRing a) = a := by
  rw [algebraMap_coordinateRing]
  simp [evalAffine]

/-- `evalAffine W x y h` sends the class of `x` to `x`. -/
lemma evalAffine_x (x y : K) (h : W.toAffine.Equation x y) :
    evalAffine W x y h (AdjoinRoot.mk _ (Polynomial.C Polynomial.X)) = x := by
  simp [evalAffine]

/-- `evalAffine W x y h` sends the class of `y` to `y`. -/
lemma evalAffine_y (x y : K) (h : W.toAffine.Equation x y) :
    evalAffine W x y h (AdjoinRoot.mk _ Polynomial.X) = y := by
  simp [evalAffine]

/-- `Spec` of `algebraMap K K` is the identity. -/
lemma specMap_algebraMap_self :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := by
  rw [Algebra.algebraMap_self]; simp

/-- The `K`-point of `projOf W` attached to an affine solution. -/
def ptSome (x y : K) (h : W.toAffine.Equation x y) : fieldValuedPoints (projectionOf W) K :=
  ⟨Spec.map (CommRingCat.ofHom (evalAffine W x y h)) ≫ chartZ W, by
    rw [Category.assoc, chartZ_projectionOf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext (evalAffine_algebraMap W x y h)⟩

/-- The point at infinity. -/
def ptZero : fieldValuedPoints (projectionOf W) K :=
  ⟨zeroOf W, by rw [zeroOf_projectionOf, specMap_algebraMap_self]⟩

/-- The map `W.toAffine.Point → (projOf W)(K)`, sending `0` to the point at infinity and an affine
point `(x, y)` to `ptSome W x y h`. -/
def toPts : W.toAffine.Point → fieldValuedPoints (projectionOf W) K
  | .zero => ptZero W
  | .some x y h => ptSome W x y h.1

/-- `ptSome W x y h = ptSome W x' y' h'` implies `x = x'` and `y = y'`. -/
lemma ptSome_inj {x y x' y' : K} {h : W.toAffine.Equation x y} {h' : W.toAffine.Equation x' y'}
    (e : ptSome W x y h = ptSome W x' y' h') : x = x' ∧ y = y' := by
  have e1 := congrArg Subtype.val e
  simp only [ptSome] at e1
  have e2 := cancel_mono (chartZ W) |>.mp e1
  have e3 := Spec.map_injective e2
  have e4 : evalAffine W x y h = evalAffine W x' y' h' := congrArg (fun f => f.hom) e3
  refine ⟨?_, ?_⟩
  · rw [← evalAffine_x W x y h, ← evalAffine_x W x' y' h', e4]
  · rw [← evalAffine_y W x y h, ← evalAffine_y W x' y' h', e4]

/-- The point at infinity is not of the form `ptSome W x y h`. -/
lemma ptZero_ne_ptSome {x y : K} {h : W.toAffine.Equation x y} : ptZero W ≠ ptSome W x y h := by
  intro e
  have e1 := congrArg Subtype.val e
  simp only [ptZero, ptSome] at e1
  let s0 : Spec (CommRingCat.of K) := (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
  have h1 : zeroOf W s0 ∈ Set.range (zeroOf W) := ⟨s0, rfl⟩
  have h2 : zeroOf W s0 ∈ Set.range (chartZ W) := by
    rw [e1]; exact ⟨_, rfl⟩
  rw [range_zeroOf] at h1
  rw [← Scheme.Hom.coe_opensRange, opensRange_chartZ] at h2
  exact h1 h2

/-- A morphism `Spec K ⟶ Spec A` over `K` is `Spec` of a ring map `A → K` that is a section of
`algebraMap K A`. -/
lemma exists_ringHom_of_comp {A : Type} [CommRing A] [Algebra K A]
    (h : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    (hc : h ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = 𝟙 _) :
    ∃ ψ : A →+* K, h = Spec.map (CommRingCat.ofHom ψ) ∧ ∀ a : K, ψ (algebraMap K A a) = a := by
  refine ⟨(Spec.preimage h).hom, ?_, fun a => ?_⟩
  · rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  · have := congrArg Spec.preimage hc
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at this
    exact congrArg (fun f => f.hom a) this

/-- A `K`-point inside the chart `D₊(z)` comes from an affine solution. -/
lemma exists_ptSome_of_range (g : fieldValuedPoints (projectionOf W) K)
    (hr : Set.range g.1 ⊆ Set.range (chartZ W)) :
    ∃ (x y : K) (h : W.toAffine.Equation x y), ptSome W x y h = g := by
  set h := IsOpenImmersion.lift (chartZ W) g.1 hr with hh
  have hfac : h ≫ chartZ W = g.1 := IsOpenImmersion.lift_fac _ _ hr
  have hc : h ≫ Spec.map (CommRingCat.ofHom (algebraMap K W.toAffine.CoordinateRing)) = 𝟙 _ := by
    rw [← chartZ_projectionOf, ← Category.assoc, hfac, g.2, specMap_algebraMap_self]
  obtain ⟨ψ, hψ, hψc⟩ := exists_ringHom_of_comp h hc
  have ha : ∀ a : K, ψ (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = a := by
    intro a
    have := hψc a
    rwa [algebraMap_coordinateRing, AdjoinRoot.mk_C] at this
  have heq : W.toAffine.Equation (ψ (AdjoinRoot.of W.toAffine.polynomial Polynomial.X))
      (ψ (AdjoinRoot.root W.toAffine.polynomial)) := by
    have h : (Polynomial.X ^ 2 + Polynomial.C (Polynomial.C W.a₁ * Polynomial.X +
        Polynomial.C W.a₃) * Polynomial.X - Polynomial.C (Polynomial.X ^ 3 +
        Polynomial.C W.a₂ * Polynomial.X ^ 2 + Polynomial.C W.a₄ * Polynomial.X +
        Polynomial.C W.a₆)).eval₂ (AdjoinRoot.of W.toAffine.polynomial)
        (AdjoinRoot.root W.toAffine.polynomial) = 0 :=
      AdjoinRoot.eval₂_root _
    have h0 := congrArg ψ h
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_add, map_sub, map_mul, map_pow, ha, map_zero] at h0
    linear_combination h0
  refine ⟨_, _, heq, ?_⟩
  apply Subtype.ext
  have hψ' : ψ = evalAffine W _ _ heq := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
    · simp [evalAffine, ha]
    · simp [evalAffine]
    · simp [evalAffine]
  simp only [ptSome]
  rw [← hψ', ← hfac, hψ]

/-- A `K`-point inside the chart `D₊(y)` and outside `D₊(z)` is the point at infinity. -/
lemma eq_ptZero_of_range (g : fieldValuedPoints (projectionOf W) K)
    (hr : Set.range g.1 ⊆ Set.range (chartY W))
    (hz : ∀ s, g.1 s ∉ basicOpenOf W (coordOf W 2)) : ptZero W = g := by
  set h := IsOpenImmersion.lift (chartY W) g.1 hr with hh
  have hfac : h ≫ chartY W = g.1 := IsOpenImmersion.lift_fac _ _ hr
  have hc : h ≫ Spec.map (CommRingCat.ofHom (algebraMap K (ChartYRing W))) = 𝟙 _ := by
    rw [← chartY_projectionOf, ← Category.assoc, hfac, g.2, specMap_algebraMap_self]
  obtain ⟨ψ, hψ, hψc⟩ := exists_ringHom_of_comp h hc
  have ha : ∀ a : K, ψ (AdjoinRoot.of (chartYPolynomial W) (Polynomial.C a)) = a := by
    intro a
    have := hψc a
    rwa [algebraMap_chartYRing] at this
  have hκ : (HomogeneousIdeal.irrelevant (gradingOf W)).toIdeal.map (ψ.comp (chartYHom W)) = ⊤ :=
    map_irrelevant_eq_top_of_isUnit W _ 1 (by simp [chartYHom_coordOf_one])
  have hg : g.1 = specPoint W (ψ.comp (chartYHom W)) hκ := by
    rw [← hfac, hψ, chartY, SpecMap_specPoint]
  let s0 : Spec (CommRingCat.of K) := (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
  have hZ : ψ (chartYZ W) = 0 := by
    have h1 := hz s0
    have h2 : s0 ∈ g.1 ⁻¹ᵁ basicOpenOf W (coordOf W 2) ↔ g.1 s0 ∈ basicOpenOf W (coordOf W 2) :=
      Iff.rfl
    rw [← h2, hg, specPoint_preimage_basicOpenOf W _ _ one_pos (coordOf_mem W 2)] at h1
    by_contra hne
    apply h1
    show ((ψ.comp (chartYHom W)) (coordOf W 2)) ∉ (⊥ : Ideal K)
    simpa [chartYHom_coordOf_two] using hne
  have hX : ψ (chartYX W) = 0 := by
    have h0 := congrArg ψ (chartY_equation W)
    simp only [map_add, map_sub, map_mul, map_pow, hψc, hZ, map_zero] at h0
    have : ψ (chartYX W) ^ 3 = 0 := by linear_combination -h0
    exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp this
  have hψ' : ψ = chartYEvalZero W := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
    · simp only [RingHom.comp_apply]
      rw [ha]
      have := chartYEvalZero_algebraMap W a
      rw [algebraMap_chartYRing] at this
      exact this.symm
    · exact hZ.trans (chartYEvalZero_chartYZ W).symm
    · exact hX.trans (chartYEvalZero_chartYX W).symm
  apply Subtype.ext
  simp only [ptZero]
  rw [zeroOf_eq_chartY, ← hfac, hψ, hψ']

/-- For `Δ ≠ 0`, `toPts W` is a bijection from `W.toAffine.Point` onto the `K`-points of `projOf W`
over `K`. -/
lemma toPts_bijective (hΔ : W.Δ ≠ 0) : Function.Bijective (toPts (K := K) W) := by
  constructor
  · intro P Q e
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h => exact absurd e (ptZero_ne_ptSome W)
    | some x y h =>
      cases Q with
      | zero => exact absurd e.symm (ptZero_ne_ptSome W)
      | some x' y' h' =>
        obtain ⟨rfl, rfl⟩ := ptSome_inj W e
        rfl
  · intro g
    let s0 : Spec (CommRingCat.of K) := (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
    have hall : ∀ s : Spec (CommRingCat.of K), s = s0 := fun s => Subsingleton.elim _ _
    by_cases hz : g.1 s0 ∈ basicOpenOf W (coordOf W 2)
    · have hr : Set.range g.1 ⊆ Set.range (chartZ W) := by
        rintro _ ⟨s, rfl⟩
        rw [hall s, ← Scheme.Hom.coe_opensRange, opensRange_chartZ]
        exact hz
      obtain ⟨x, y, h, hg⟩ := exists_ptSome_of_range W g hr
      exact ⟨.some x y ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp h), hg⟩
    · have hz' : ∀ s, g.1 s ∉ basicOpenOf W (coordOf W 2) := fun s => by rw [hall s]; exact hz
      have hr : Set.range g.1 ⊆ Set.range (chartY W) := by
        rintro _ ⟨s, rfl⟩
        have hu := range_chartZ_union_range_chartY W
        have hs : g.1 s ∈ Set.range (chartZ W) ∪ Set.range (chartY W) := by rw [hu]; trivial
        rcases hs with hs | hs
        · rw [← Scheme.Hom.coe_opensRange, opensRange_chartZ] at hs
          exact absurd hs (hz' s)
        · exact hs
      exact ⟨.zero, eq_ptZero_of_range W g hr hz'⟩

end RamanujanPetersson.PtsCmp
