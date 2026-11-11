module

public import RamanujanPetersson.EllipticCurve.RationalHom
public import RamanujanPetersson.EllipticCurve.Reduction.Normalize
public import RamanujanPetersson.Modular.Deuring.Exists.CM.Bridge.Good
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction

/-!
# Reduction of rational endomorphisms at good reduction

Let `v` be a valuation on a field `K` whose valuation ring `O` is Henselian with algebraically
closed residue field `κ`, and let `W / K` have good reduction (an integral model with unit
discriminant). Every rational endomorphism `μ` of `W(K)` (`IsRationalHom`) reduces: there is a
rational endomorphism `ν` of the reduced curve with `ν ∘ red = red ∘ μ`, where `red` is the
reduction homomorphism `WeierstrassCurve.Affine.Point.reductionHom v`.

Off a finite set of `x`-coordinates, `μ` is given projectively by three polynomials in `O[X][Y]` of
`Y`-degree `≤ 1`, not all zero modulo the maximal ideal (reduction data); off a finite set, `ν` is
given by the reductions of these polynomials.

## Main definitions

* `WeierstrassCurve.Affine.IsRationalHom.redCurve`: the reduced curve.
* `WeierstrassCurve.Affine.IsRationalHom.redVec`: the values of the reductions of three integral
  polynomials.
* `WeierstrassCurve.Affine.IsRationalHom.IsRedData`: reduction data for an endomorphism of `W(K)`.

## Main results

* `WeierstrassCurve.Affine.IsRationalHom.exists_reduction`: a rational endomorphism of `W(K)`
  reduces to a rational endomorphism of the reduced curve.
-/

@[expose] public noncomputable section

open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson.CM Polynomial
open scoped Polynomial.Bivariate


namespace WeierstrassCurve.Affine

/-- A ring homomorphism commutes with evaluation of bivariate polynomials. -/
theorem map_evalEval {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : R[X][Y])
    (x y : R) : f (p.evalEval x y) = (p.map (mapRingHom f)).evalEval (f x) (f y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalEval_add, Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, Polynomial.map_add, evalEval_add, ha, hb]
    | monomial m c =>
      simp [Polynomial.evalEval, eval_monomial, Polynomial.map_monomial]

section ProjectivePoints

variable {k : Type*} [Field k] {W : Affine k}

/-- If the projective class of a point is that of `(A : B : C)` with `C ≠ 0`, the point is the
affine point `(A / C, B / C)`. -/
theorem exists_eq_some_of_toProjective_point_eq (R : W.Point) {A B C : k} (hC : C ≠ 0)
    (h : R.toProjective.point = ⟦![A, B, C]⟧) :
    ∃ h' : W.Nonsingular (A / C) (B / C), R = .some (A / C) (B / C) h' := by
  rcases R with _ | ⟨x, y, hxy⟩
  · exfalso
    simp only [Point.toProjective, ← Point.zero_def, Projective.Point.fromAffine_zero,
      Projective.Point.zero_point] at h
    exact hC ((Projective.Z_eq_zero_of_equiv (Quotient.exact h)).mp (by simp))
  · simp only [Point.toProjective, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    have e := Quotient.exact h
    have hX := Projective.X_eq_of_equiv e
    have hY := Projective.Y_eq_of_equiv e
    have hx : A / C = x := by
      rw [div_eq_iff hC]; simpa using hX.symm
    have hy : B / C = y := by
      rw [div_eq_iff hC]; simpa using hY.symm
    rw [hx, hy]
    exact ⟨hxy, rfl⟩

/-- If the projective class of a point is that of `(A : B : 0)`, the point is at infinity. -/
theorem eq_zero_of_toProjective_point_eq (R : W.Point) {A B : k}
    (h : R.toProjective.point = ⟦![A, B, 0]⟧) : R = 0 := by
  rcases R with _ | ⟨x, y, hxy⟩
  · rfl
  · exfalso
    simp only [Point.toProjective, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    exact one_ne_zero ((Projective.Z_eq_zero_of_equiv (Quotient.exact h)).mpr (by simp))

/-- A point is determined by its projective class. -/
theorem toProjective_point_injective {R₁ R₂ : W.Point}
    (h : R₁.toProjective.point = R₂.toProjective.point) : R₁ = R₂ := by
  rcases R₁ with _ | ⟨x, y, hxy⟩ <;> rcases R₂ with _ | ⟨x', y', hxy'⟩
  · rfl
  · exfalso
    simp only [Point.toProjective, ← Point.zero_def, Projective.Point.fromAffine_zero,
      Projective.Point.zero_point, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    have := (Projective.Z_eq_zero_of_equiv (Quotient.exact h)).mp (by simp)
    simp at this
  · exfalso
    simp only [Point.toProjective, ← Point.zero_def, Projective.Point.fromAffine_zero,
      Projective.Point.zero_point, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    exact one_ne_zero ((Projective.Z_eq_zero_of_equiv (Quotient.exact h)).mpr (by simp))
  · simp only [Point.toProjective, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    have e := Quotient.exact h
    have hX := Projective.X_eq_of_equiv e
    have hY := Projective.Y_eq_of_equiv e
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, mul_one,
      Matrix.cons_val_one] at hX hY
    subst hX hY
    rfl

end ProjectivePoints

end WeierstrassCurve.Affine

namespace AddMonoidHom

/-- If `f : G →+ H` is surjective and `g : G →+ L` vanishes on the kernel of `f`, then `g = ν ∘ f`
for some `ν : H →+ L`. -/
theorem exists_comp_eq_of_ker_le {G H L : Type*} [AddGroup G] [AddGroup H] [AddGroup L]
    (f : G →+ H) (hf : Function.Surjective f) (g : G →+ L) (hg : ∀ P, f P = 0 → g P = 0) :
    ∃ ν : H →+ L, ∀ P, ν (f P) = g P :=
  ⟨AddMonoidHom.liftOfSurjective f hf ⟨g, fun P hP ↦ hg P hP⟩, fun P ↦ by simp⟩

end AddMonoidHom

namespace WeierstrassCurve.Affine.IsRationalHom

variable {K Γ₀ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]
  [HenselianLocalRing v.valuationSubring] [IsAlgClosed (ResidueField v.valuationSubring)]
  {W : Affine K} [WeierstrassCurve.IsIntegral v.valuationSubring W]
  [(integralModel v.valuationSubring W).IsElliptic]

variable (W) in
/-- The reduced curve: the integral model of `W` over the valuation ring, reduced to the residue
field. -/
abbrev redCurve : Affine (ResidueField v.valuationSubring) :=
  ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine

/-- The vector `(Ḡ₀(a, b), Ḡ₁(a, b), Ḡ₂(a, b))` of values of the reductions of three integral
bivariate polynomials. -/
def redVec (G : Fin 3 → v.valuationSubring[X][Y]) (a b : ResidueField v.valuationSubring) :
    Fin 3 → ResidueField v.valuationSubring :=
  fun i ↦ ((G i).map (mapRingHom (residue v.valuationSubring))).evalEval a b

/-- *Reduction data* for a rational endomorphism `μ`: three integral polynomials `G` of `Y`-degree
`≤ 1`, not all zero modulo the maximal ideal, such that away from the finite set `B`,
`μ (x, y) = (x', y')` and `(G₀ : G₁ : G₂)(x, y) = (x' : y' : 1)` up to the common factor `G₂` (for
every integral representative `(a, b)` of `(x, y)`). -/
def IsRedData (μ : W.Point →+ W.Point) (G : Fin 3 → v.valuationSubring[X][Y]) (B : Set K) :
    Prop :=
  B.Finite ∧ (∀ i, (G i).natDegree ≤ 1) ∧
    (∃ i, (G i).map (mapRingHom (residue v.valuationSubring)) ≠ 0) ∧
    ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B → ∃ (x' y' : K) (h' : W.Nonsingular x' y'),
      μ (.some x y h) = .some x' y' h' ∧
        ∀ a b : v.valuationSubring, (a : K) = x → (b : K) = y →
          (((G 0).evalEval a b : v.valuationSubring) : K) =
            x' * (((G 2).evalEval a b : v.valuationSubring) : K) ∧
          (((G 1).evalEval a b : v.valuationSubring) : K) =
            y' * (((G 2).evalEval a b : v.valuationSubring) : K)

omit [DecidableEq (ResidueField v.valuationSubring)] [HenselianLocalRing v.valuationSubring]
  [IsAlgClosed (ResidueField v.valuationSubring)]
  [WeierstrassCurve.IsIntegral v.valuationSubring W]
  [(integralModel v.valuationSubring W).IsElliptic] in
/-- If `B` is finite, `μ` sends each nonsingular point `(x, y)` with `x ∉ B` to
`(nX(x, y) / dX(x, y), nY(x, y) / dY(x, y))`, and some nonsingular point has `x ∉ B`, then `μ` has
reduction data off `B`. -/
theorem exists_isRedData {μ : W.Point →+ W.Point} {nX dX nY dY : K[X][Y]} {B : Set K}
    (hB : B.Finite) (hex : ∃ (x y : K), ∃ _ : W.Nonsingular x y, x ∉ B)
    (h : ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
      dX.evalEval x y ≠ 0 ∧ dY.evalEval x y ≠ 0 ∧
        ∃ h' : W.Nonsingular (nX.evalEval x y / dX.evalEval x y)
            (nY.evalEval x y / dY.evalEval x y), μ (.some x y h) = .some _ _ h') :
    ∃ G, IsRedData v μ G B := by
  classical
  obtain ⟨x₀, y₀, h₀, hx₀⟩ := hex
  obtain ⟨F', hF'ev, hF'deg, hne⟩ : ∃ F' : Fin 3 → K[X][Y],
      (∀ i x y, W.Equation x y →
        (F' i).evalEval x y = (![nX * dY, nY * dX, dX * dY] i).evalEval x y) ∧
      (∀ i, (F' i).natDegree ≤ 1) ∧ ∃ i, F' i ≠ 0 := by
    refine ⟨fun i ↦ ![nX * dY, nY * dX, dX * dY] i %ₘ W.polynomial,
      fun i x y hxy ↦ evalEval_modByMonic_polynomial W _ hxy,
      fun i ↦ natDegree_modByMonic_polynomial_le W _, 2, fun h0 ↦ ?_⟩
    have e := evalEval_modByMonic_polynomial W (![nX * dY, nY * dX, dX * dY] 2) h₀.left
    simp only at h0
    rw [h0] at e
    obtain ⟨hdX, hdY, -⟩ := h x₀ y₀ h₀ hx₀
    refine mul_ne_zero hdX hdY ?_
    simpa [evalEval_mul] using e.symm
  obtain ⟨c, G, hc, hG, i₀, hi₀⟩ :=
    ValuationSubring.exists_integral_scaling v.valuationSubring F' hne
  have hinj : Function.Injective (mapRingHom v.valuationSubring.subtype) :=
    Polynomial.map_injective _ Subtype.val_injective
  refine ⟨G, hB, fun i ↦ ?_, ⟨i₀, hi₀⟩, fun x y hxy hx ↦ ?_⟩
  · calc (G i).natDegree
        = ((G i).map (mapRingHom v.valuationSubring.subtype)).natDegree :=
          (natDegree_map_eq_of_injective hinj _).symm
      _ = (C (C c) * F' i).natDegree := by rw [hG i]
      _ ≤ (F' i).natDegree := natDegree_C_mul_le _ _
      _ ≤ 1 := hF'deg i
  · obtain ⟨hdX, hdY, h', hμ⟩ := h x y hxy hx
    refine ⟨_, _, h', hμ, fun a b ha hb ↦ ?_⟩
    have ev : ∀ i, (((G i).evalEval a b : v.valuationSubring) : K) =
        c * (![nX * dY, nY * dX, dX * dY] i).evalEval x y := by
      intro i
      calc (((G i).evalEval a b : v.valuationSubring) : K)
          = v.valuationSubring.subtype ((G i).evalEval a b) := rfl
        _ = (C (C c) * F' i).evalEval (v.valuationSubring.subtype a)
              (v.valuationSubring.subtype b) := by
          rw [← hG i]; exact map_evalEval _ _ _ _
        _ = c * (![nX * dY, nY * dX, dX * dY] i).evalEval x y := by
          rw [show v.valuationSubring.subtype a = x from ha,
            show v.valuationSubring.subtype b = y from hb, evalEval_mul, evalEval_C,
            hF'ev i x y hxy.left]
          simp
    rw [ev 0, ev 1, ev 2]
    have e0 : ![nX * dY, nY * dX, dX * dY] 0 = nX * dY := rfl
    have e1 : ![nX * dY, nY * dX, dX * dY] 1 = nY * dX := rfl
    have e2 : ![nX * dY, nY * dX, dX * dY] 2 = dX * dY := rfl
    rw [e0, e1, e2]
    simp only [evalEval_mul]
    constructor <;> field_simp

omit [HenselianLocalRing v.valuationSubring] [IsAlgClosed (ResidueField v.valuationSubring)] in
/-- Given reduction data `G` for `μ`, there is a finite set `Bκ` such that whenever a point `P`
reduces to an affine point `(a, b)` with `a ∉ Bκ`, the reduction of `μ P` has projective class
`(Ḡ₀(a, b) : Ḡ₁(a, b) : Ḡ₂(a, b))`. -/
theorem exists_bad_set {μ : W.Point →+ W.Point} {G : Fin 3 → v.valuationSubring[X][Y]}
    {B : Set K} (hG : IsRedData v μ G B) :
    ∃ Bκ : Set (ResidueField v.valuationSubring), Bκ.Finite ∧
      ∀ (P : W.Point) (a b : ResidueField v.valuationSubring)
        (hab : (redCurve v W).Nonsingular a b),
        Point.reductionHom v P = .some a b hab → a ∉ Bκ →
          (Point.reductionHom v (μ P)).toProjective.point = ⟦redVec v G a b⟧ := by
  classical
  obtain ⟨hBfin, hdeg, ⟨i₀, hi₀⟩, hrat⟩ := hG
  have hp : ((G i₀).map (mapRingHom (residue v.valuationSubring))).natDegree ≤ 1 :=
    natDegree_map_le.trans (hdeg i₀)
  have h0 := finite_setOf_evalEval_eq_zero (redCurve v W) hi₀ hp
  have hSfin : {P : W.Point | P = 0 ∨ Point.xCoord P ∈ B}.Finite :=
    ((finite_points_xCoord_mem W hBfin).insert 0).subset fun P hP ↦ by
      by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, hP.resolve_left h0⟩
  refine ⟨{x | ∃ y, (redCurve v W).Equation x y ∧
      ((G i₀).map (mapRingHom (residue v.valuationSubring))).evalEval x y = 0} ∪
    Point.xCoord '' (Point.reductionHom v '' {P : W.Point | P = 0 ∨ Point.xCoord P ∈ B}),
    h0.union ((hSfin.image _).image _), ?_⟩
  intro P a b hab hP ha
  simp only [Set.mem_union, not_or] at ha
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, map_zero] at hP
    exact absurd hP nofun
  by_cases hx : v x ≤ 1
  swap
  · rw [Point.reductionHom_some_of_one_lt v h (not_le.mp hx)] at hP
    exact absurd hP nofun
  have hxB : x ∉ B := fun hxB ↦ ha.2
    ⟨Point.reductionHom v (Point.some x y h),
      ⟨Point.some x y h, Or.inr (by rw [Point.xCoord_some]; exact hxB), rfl⟩,
      by rw [hP, Point.xCoord_some]⟩
  obtain ⟨x', y', h', hμP, hXY⟩ := hrat x y h hxB
  have hns := (some_mem_nonsingularReduction_iff v h hx).mp (by simp)
  rw [Point.reductionHom_some_of_valuation_le_one v h hx hns] at hP
  obtain ⟨rfl, rfl⟩ := Point.some.inj hP
  have hne0 := fun h0 ↦ ha.1 ⟨_, hab.left, h0⟩
  set a₀ : v.valuationSubring := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩ with ha₀
  set b₀ : v.valuationSubring := ⟨y, (v.mem_valuationSubring_iff y).mpr
    (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩ with hb₀
  have hunit : IsUnit ((G i₀).evalEval a₀ b₀) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_evalEval (residue v.valuationSubring)]
    exact hne0
  have hu : IsUnit ((G 0).evalEval a₀ b₀) ∨ IsUnit ((G 1).evalEval a₀ b₀) ∨
      IsUnit ((G 2).evalEval a₀ b₀) := by
    have : ∀ i : Fin 3, IsUnit ((G i).evalEval a₀ b₀) → IsUnit ((G 0).evalEval a₀ b₀) ∨
        IsUnit ((G 1).evalEval a₀ b₀) ∨ IsUnit ((G 2).evalEval a₀ b₀) := by
      intro i hi
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    exact this i₀ hunit
  obtain ⟨hX, hY⟩ := hXY a₀ b₀ rfl rfl
  rw [hμP, Point.reductionHom_toProjective_point,
    Point.reduction_some_eq_mk v h' hX hY hu]
  congr 1
  funext i
  fin_cases i
  · exact map_evalEval (residue v.valuationSubring) (G 0) a₀ b₀
  · exact map_evalEval (residue v.valuationSubring) (G 1) a₀ b₀
  · exact map_evalEval (residue v.valuationSubring) (G 2) a₀ b₀

omit [DecidableEq K] [DecidableEq (ResidueField v.valuationSubring)]
  [HenselianLocalRing v.valuationSubring] in
/-- A point of the reduced curve with `x`-coordinate outside a finite set. -/
theorem exists_point_xCoord_notMem {Bκ : Set (ResidueField v.valuationSubring)} (hB : Bκ.Finite) :
    ∃ (a b : ResidueField v.valuationSubring) (_hab : (redCurve v W).Nonsingular a b), a ∉ Bκ := by
  classical
  have := infinite_point (redCurve v W)
  obtain ⟨Q, hQ⟩ := (finite_compl_good (redCurve v W) hB).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, not_not] at hQ
  obtain ⟨a, b, h, -, ha⟩ := hQ
  exact ⟨a, b, h, ha⟩

/-- If `μ` has reduction data, then `μ` maps the kernel of reduction into itself. -/
theorem reductionHom_map_eq_zero {μ : W.Point →+ W.Point} {G : Fin 3 → v.valuationSubring[X][Y]}
    {B : Set K} (hG : IsRedData v μ G B) (P : W.Point) (hP : Point.reductionHom v P = 0) :
    Point.reductionHom v (μ P) = 0 := by
  obtain ⟨Bκ, hBκ, hcompat⟩ := exists_bad_set v hG
  obtain ⟨a, b, hab, ha⟩ := exists_point_xCoord_notMem v (W := W) hBκ
  obtain ⟨Q, hQ⟩ := Point.reductionHom_surjective v (Point.some a b hab)
  have hPQ : Point.reductionHom v (P + Q) = .some a b hab := by
    rw [map_add, hP, zero_add, hQ]
  have h1 := hcompat Q a b hab hQ ha
  have h2 := hcompat (P + Q) a b hab hPQ ha
  have h3 : Point.reductionHom v (μ (P + Q)) = Point.reductionHom v (μ Q) :=
    toProjective_point_injective (h2.trans h1.symm)
  rw [map_add, map_add] at h3
  simpa using h3

/-- If `μ` has reduction data and `ν (red P) = red (μ P)` for all `P`, then `ν` is rational. -/
theorem isRationalHom_of_isRedData {μ : W.Point →+ W.Point} {G : Fin 3 → v.valuationSubring[X][Y]}
    {B : Set K} (hG : IsRedData v μ G B)
    (ν : (redCurve v W).Point →+ (redCurve v W).Point)
    (hν : ∀ P, ν (Point.reductionHom v P) = Point.reductionHom v (μ P)) : IsRationalHom ν := by
  obtain ⟨Bκ, hBκ, hcompat⟩ := exists_bad_set v hG
  obtain ⟨-, hdeg, -, -⟩ := hG
  have key : ∀ a b (hab : (redCurve v W).Nonsingular a b), a ∉ Bκ →
      (ν (.some a b hab)).toProjective.point = ⟦redVec v G a b⟧ := by
    intro a b hab ha
    obtain ⟨P, hP⟩ := Point.reductionHom_surjective v (Point.some a b hab)
    rw [← hP, hν]
    exact hcompat P a b hab hP ha
  have hvec : ∀ a b, redVec v G a b = ![redVec v G a b 0, redVec v G a b 1, redVec v G a b 2] := by
    intro a b
    funext i
    fin_cases i <;> rfl
  by_cases hA : ∀ a b, (redCurve v W).Equation a b → redVec v G a b 2 = 0
  · have hν0 : ν = 0 := by
      refine addMonoidHom_ext_of_good (redCurve v W) hBκ ν 0 fun Q hQ ↦ ?_
      obtain ⟨a, b, hab, rfl, ha⟩ := hQ
      have e := key a b hab ha
      rw [hvec a b, hA a b hab.left] at e
      exact eq_zero_of_toProjective_point_eq _ e
    rw [hν0]
    exact isRationalHom_zero
  · push Not at hA
    obtain ⟨a₁, b₁, h₁, hne⟩ := hA
    have hG2 : (G 2).map (mapRingHom (residue v.valuationSubring)) ≠ 0 := fun h0 ↦
      hne (by simp [redVec, h0])
    have hp2 : ((G 2).map (mapRingHom (residue v.valuationSubring))).natDegree ≤ 1 :=
      natDegree_map_le.trans (hdeg 2)
    have h02 := finite_setOf_evalEval_eq_zero (redCurve v W) hG2 hp2
    refine of_ratFunOn (B := Bκ ∪ {x | ∃ y, (redCurve v W).Equation x y ∧
      ((G 2).map (mapRingHom (residue v.valuationSubring))).evalEval x y = 0})
      (hBκ.union h02)
      (fX := fun x y ↦ redVec v G x y 0 / redVec v G x y 2)
      (fY := fun x y ↦ redVec v G x y 1 / redVec v G x y 2)
      ⟨_, _, fun x y hxy hx ↦ ⟨fun h0 ↦ hx (Or.inr ⟨y, hxy.left, h0⟩), rfl⟩⟩
      ⟨_, _, fun x y hxy hx ↦ ⟨fun h0 ↦ hx (Or.inr ⟨y, hxy.left, h0⟩), rfl⟩⟩ ?_
    intro x y hxy hx
    have hx2 : redVec v G x y 2 ≠ 0 := fun h0 ↦ hx (Or.inr ⟨y, hxy.left, h0⟩)
    have e := key x y hxy (fun h0 ↦ hx (Or.inl h0))
    rw [hvec x y] at e
    exact exists_eq_some_of_toProjective_point_eq _ hx2 e

/-- Every rational endomorphism `μ` of `W(K)` reduces: there is a rational endomorphism `ν` of the
reduced curve with `ν (red P) = red (μ P)` for all `P`. -/
theorem exists_reduction {μ : W.Point →+ W.Point} (hμ : IsRationalHom μ) :
    ∃ ν : ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.Point →+
        ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.Point,
      IsRationalHom ν ∧ ∀ P, ν (Point.reductionHom v P) = Point.reductionHom v (μ P) := by
  rcases hμ with rfl | ⟨nX, dX, nY, dY, B, hB, h⟩
  · exact ⟨0, isRationalHom_zero, fun P ↦ by simp⟩
  have hex : ∃ (x y : K), ∃ _ : W.Nonsingular x y, x ∉ B := by
    have : Infinite (redCurve v W).Point := infinite_point _
    have : Infinite W.Point := Infinite.of_surjective _ (Point.reductionHom_surjective v)
    obtain ⟨P, hP⟩ := ((finite_points_xCoord_mem W hB).insert 0).infinite_compl.nonempty
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd (Set.mem_insert _ _) hP
    · exact ⟨x, y, hxy, fun hx ↦ hP (Set.mem_insert_of_mem _ ⟨nofun, by rwa [Point.xCoord_some]⟩)⟩
  obtain ⟨G, hG⟩ := exists_isRedData v hB hex h
  obtain ⟨ν, hν⟩ := AddMonoidHom.exists_comp_eq_of_ker_le (Point.reductionHom v)
    (Point.reductionHom_surjective v) ((Point.reductionHom v).comp μ)
    (fun P hP ↦ reductionHom_map_eq_zero v hG P hP)
  exact ⟨ν, isRationalHom_of_isRedData v hG ν hν, hν⟩

end WeierstrassCurve.Affine.IsRationalHom
