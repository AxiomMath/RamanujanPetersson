module

public import RamanujanPetersson.Geometric.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.ConstantSystem
public import RamanujanPetersson.Geometric.RhoTwo.CurveCharpolyAlg
public import RamanujanPetersson.Weil.AlgebraicGeometry.EtaleCohomology.Trace.WeilRiemannHypothesisForm
public import RamanujanPetersson.Weil.AlgebraicGeometry.EtaleCohomology.Trace.DeligneFunctionalEquation
public import RamanujanPetersson.Weil.AlgebraicGeometry.EtaleCohomology.Trace.ZetaRationality
public import RamanujanPetersson.Weil.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityConstantSystem
public import RamanujanPetersson.Weil.Defs.AlgebraicGeometry.EtaleCohomology.Trace.RationalCohomologyFrobenius

/-!
# Frobenius on `H¹` of a curve with `b₁ = 2`

Let `X` be proper, smooth of relative dimension one and geometrically irreducible over a finite
field `k` with `q` elements, let `ℓ ≠ char k`, and suppose `dim H¹(X_k̄, ℚ_ℓ) = 2`. Then for every
finite extension `E / k` of degree `m`, the Frobenius `F₁` on `H¹` satisfies
`charpoly(F₁^m) = X² - (1 + q^m - #X(E)) X + q^m`.

Here `F₀ = 1` on `H⁰`, `F₂ = q` on `H²`, `H^ν = 0` for `ν > 2`, and `det F₁ = q` by Poincaré
duality: the roots `{α, β}` of `charpoly F₁` equal `{q/α, q/β}`, and `α² = β² = q` with `α ≠ β` is
excluded by the even multiplicity of the square roots of `q`. The trace formula for powers,
`#X(E) = Σ_ν (-1)^ν tr(F_ν^m)`, then determines `tr(F₁^m)`.

## Main results

* `charpoly_pow_frobenius_one_of_curve`: the characteristic polynomial of `F₁^m`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

/-- Let `f : X → Spec k` be proper, smooth of relative dimension one and geometrically irreducible,
with `k` finite of cardinality `q = p^e`, `ℓ ≠ char k`, and `dim H¹_c(X_k̄, ℚ_ℓ) = 2`. For every
finite extension `E / k` of degree `m`, the characteristic polynomial of the `m`-th power of the
Frobenius on `H¹_c(X_k̄, ℚ_ℓ)` is `X² - (1 + q^m - #X(E)) X + q^m`. -/
theorem charpoly_pow_frobenius_one_of_curve (B : BigEtaleSite.{0}) (X : B.Scheme)
    [IsNoetherian X.1] [CompactSpace X.obj] [QuasiSeparatedSpace X.obj]
    {k : Type} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar k) (p e : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ e)
    [FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f
      (CompactificationOf.ofProper f) (AlgebraicClosure k) (LAdicSheaf.constantSystem B X ℓ) 1)]
    (h2 : Module.finrank ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f
      (CompactificationOf.ofProper f) (AlgebraicClosure k) (LAdicSheaf.constantSystem B X ℓ) 1) = 2)
    (E : Type) [Field E] [Algebra k E] [FiniteDimensional k E] :
    ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f
        (CompactificationOf.ofProper f) (AlgebraicClosure k) p e hcard
        (LAdicSheaf.constantSystem B X ℓ) 1).hom ^ Module.finrank k E).charpoly =
      Polynomial.X ^ 2 -
        C (((1 + Fintype.card k ^ Module.finrank k E : ℕ) : ℚ_[ℓ]) -
          (Nat.card (fieldValuedPoints f E) : ℚ_[ℓ])) * Polynomial.X +
        C ((Fintype.card k : ℚ_[ℓ]) ^ Module.finrank k E) := by
  classical
  haveI : Fact (ℓ ≠ ringChar k) := ⟨hℓ⟩
  haveI hconn := Weil.connectedSpace_fieldBaseChange_of_geometricallyIrreducible f (AlgebraicClosure k)
  haveI : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hS : Nonempty X.1 := by
    have : Surjective f := inferInstance
    obtain ⟨x, -⟩ := f.surjective (Classical.arbitrary _)
    exact ⟨x⟩
  have hdim := (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 f).le
  have hF0 : Weil.rationalFrobeniusCharpolyReverse B X f ℓ 0 = 1 - Polynomial.X := by
    rw [Weil.rationalFrobeniusCharpolyReverse,
      ← Weil.rationalGeometricCompactlySupportedFrobenius_eq_rationalFrobenius B X f ℓ p e hcard 0]
    exact Weil.LAdicSheaf.charpoly_reverse_rationalGeometricCompactlySupportedFrobenius_constant_zero
      B X ℓ f (AlgebraicClosure k) p e hcard
  have hF2 : Weil.rationalFrobeniusCharpolyReverse B X f ℓ 2 =
      1 - C ((Fintype.card k : ℚ_[ℓ]) ^ 1) * Polynomial.X :=
    Weil.rationalFrobeniusCharpolyReverse_two_mul_eq B X f ℓ 1
  have hF1 : (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f
        (CompactificationOf.ofProper f) (AlgebraicClosure k) p e hcard
        (LAdicSheaf.constantSystem B X ℓ) 1).hom = Weil.rationalFrobenius B X f ℓ 1 :=
    Weil.rationalGeometricCompactlySupportedFrobenius_eq_rationalFrobenius B X f ℓ p e hcard 1
  have hV : Module.finrank ℚ_[ℓ] (Weil.rationalCohomology B X f ℓ 1) = 2 := h2
  haveI : FiniteDimensional ℚ_[ℓ] (Weil.rationalCohomology B X f ℓ 1) :=
    Module.finite_of_finrank_pos (by omega)
  have hdet : LinearMap.det (Weil.rationalFrobenius B X f ℓ 1) = (Fintype.card k : ℚ_[ℓ]) := by
    have hne : LinearMap.det (Weil.rationalFrobenius B X f ℓ 1) ≠ 0 :=
      ((LinearMap.isUnit_iff_isUnit_det _).1 (Weil.isUnit_rationalFrobenius B X f ℓ 1)).ne_zero
    have hdual : Weil.Polynomial.IsCharpolyDual (AlgebraicClosure ℚ_[ℓ])
        ((Fintype.card k : ℚ_[ℓ]) ^ 1) (Weil.rationalFrobenius B X f ℓ 1).charpoly
        (Weil.rationalFrobenius B X f ℓ 1).charpoly :=
      Weil.isCharpolyDual_rationalFrobenius B X f ℓ 1 (by norm_num)
    have heven := (Weil.even_bettiNumber_and_even_rootMultiplicity B X f ℓ 1 odd_one).2
    simpa using det_eq_of_isCharpolyDual hV (Weil.rationalFrobenius B X f ℓ 1) _ hne hdual heven
  have hm : Module.finrank k E ≠ 0 := (Module.finrank_pos (R := k) (M := E)).ne'
  haveI : NeZero (Module.finrank k E) := ⟨hm⟩
  have htr : LinearMap.trace ℚ_[ℓ] _ ((Weil.rationalFrobenius B X f ℓ 1) ^ Module.finrank k E) =
      1 + (Fintype.card k : ℚ_[ℓ]) ^ Module.finrank k E -
        (Nat.card (fieldValuedPoints f E) : ℚ_[ℓ]) := by
    set m := Module.finrank k E with hmdef
    have hG : ∀ ν, PowerSeries.constantCoeff
        ((Weil.rationalFrobeniusCharpolyReverse B X f ℓ ν : ℚ_[ℓ][X]) : PowerSeries ℚ_[ℓ]) = 1 := by
      intro ν
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Weil.rationalFrobeniusCharpolyReverse, coeff_zero_reverse,
        (LinearMap.charpoly_monic _).leadingCoeff]
    have h := Weil.zetaFunction_mul_prod_even_eq_prod_odd B X f ℓ 1 hdim
    rw [Weil.zetaFunction_eq_map_zetaSeries] at h
    have hE : (Finset.range (2 * 1 + 1)).filter Even = {0, 2} := by decide
    have hO : (Finset.range (2 * 1 + 1)).filter (¬ Even ·) = {1} := by decide
    rw [hE, hO, Finset.prod_pair (by norm_num), Finset.prod_singleton] at h
    have hZc : PowerSeries.constantCoeff
        (PowerSeries.map (algebraMap ℚ ℚ_[ℓ]) (zetaSeries f)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_zetaSeries, map_one]
    have hGG : PowerSeries.constantCoeff
        (((Weil.rationalFrobeniusCharpolyReverse B X f ℓ 0 : ℚ_[ℓ][X]) : PowerSeries ℚ_[ℓ]) *
          ((Weil.rationalFrobeniusCharpolyReverse B X f ℓ 2 : ℚ_[ℓ][X]) : PowerSeries ℚ_[ℓ])) =
        1 := by rw [map_mul, hG, hG, one_mul]
    have hL := congrArg (fun u => PowerSeries.coeff m (PowerSeries.logDerivative u)) h
    beta_reduce at hL
    rw [PowerSeries.logDerivative_mul hZc hGG, PowerSeries.logDerivative_mul (hG 0) (hG 2),
      PowerSeries.logDerivative_map _ (constantCoeff_zetaSeries f), logDerivative_zetaSeries,
      map_add, map_add, PowerSeries.coeff_map, coeff_pointCountSeries] at hL
    have h1 : PowerSeries.coeff m (PowerSeries.logDerivative
        ((Weil.rationalFrobeniusCharpolyReverse B X f ℓ 1 : ℚ_[ℓ][X]) : PowerSeries ℚ_[ℓ])) =
        -LinearMap.trace ℚ_[ℓ] _ ((Weil.rationalFrobenius B X f ℓ 1) ^ m) :=
      coeff_logDerivative_charpoly_reverse (Weil.rationalFrobenius B X f ℓ 1) hm
    have hcoe : ∀ a : ℚ_[ℓ], ((1 - C a * Polynomial.X : ℚ_[ℓ][X]) : PowerSeries ℚ_[ℓ]) =
        1 - PowerSeries.C a * PowerSeries.X := fun a => by simp
    have h0 : PowerSeries.coeff m (PowerSeries.logDerivative
        ((Weil.rationalFrobeniusCharpolyReverse B X f ℓ 0 : ℚ_[ℓ][X]) : PowerSeries ℚ_[ℓ])) =
        -1 := by
      rw [hF0]
      have := PowerSeries.coeff_logDerivative_one_sub_C_mul_X (1 : ℚ_[ℓ]) m
      rw [ite_eq_right hm] at this
      have h' : ((1 - Polynomial.X : ℚ_[ℓ][X]) : PowerSeries ℚ_[ℓ]) =
          1 - PowerSeries.C 1 * PowerSeries.X := by simp
      rw [h', this]; simp
    have h2' : PowerSeries.coeff m (PowerSeries.logDerivative
        ((Weil.rationalFrobeniusCharpolyReverse B X f ℓ 2 : ℚ_[ℓ][X]) : PowerSeries ℚ_[ℓ])) =
        -(Fintype.card k : ℚ_[ℓ]) ^ m := by
      rw [hF2, hcoe, PowerSeries.coeff_logDerivative_one_sub_C_mul_X, ite_eq_right hm, pow_one]
    have hpc : AlgebraicGeometry.pointCountOfDegree f m = Nat.card (fieldValuedPoints f E) :=
      AlgebraicGeometry.pointCountOfDegree_eq_pointCount f E rfl
    rw [h1, h0, h2', hpc] at hL
    simp only [eq_ratCast, map_natCast] at hL
    linear_combination hL
  rw [hF1, charpoly_eq_of_finrank_two hV, htr, map_pow, hdet]
  push_cast
  rfl

end RamanujanPetersson
