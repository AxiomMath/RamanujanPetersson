module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# Translation commutes with an arbitrary isogeny

Port of `TauCeti.Isogeny.translation_fieldPullback` (TauCeti `Isogeny/PointHom/Kernel.lean`,
Apache-2.0, same commit as `TauCeti/`) to arbitrary (not nec. separable) isogenies, using
`Hom.pointMap` instead of `toPointHom`.

Over a separably closed field, for an isogeny `φ : W₁ → W₂` and a point `P` of `W₁`,
`τ_P^* ∘ φ^* = φ^* ∘ τ_{φ(P)}^*` on the function field of `W₂`, the function-field form of
`φ(Q + P) = φ(Q) + φ(P)`. Consequently a point killed by `φ` lies in `φ.ker`.

## Main results

* `translation_fieldPullback_ex2`: `τ_P^* ∘ φ^* = φ^* ∘ τ_{φ(P)}^*` for every isogeny `φ`.
* `mem_ker_of_pointMap_eq_zero_ex2`: a point killed by `φ` lies in `φ.ker`.
-/

@[expose] public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)

/-- If `φ` maps `Q` to the affine point `(x', y')` and `z` has valuation `< 1` at the place of
`(x', y')`, then `φ.fieldPullback z` has valuation `< 1` at the place of `Q`. -/
theorem valuation_fieldPullback_lt_one_ex2 {Q : W₁.Point} {x' y' : F}
    {h' : W₂.Nonsingular x' y'} (hQ : (Hom.ofIsogeny φ).pointMap Q = .some x' y' h')
    {z : W₂.FunctionField}
    (hz : (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h'.1)).valuation z < 1) :
    (pointEquivDegreeOnePlace W₁ Q).1.valuation (φ.fieldPullback z) < 1 := by
  have he := Hom.isEquiv_comap_pointMap_ofIsogeny φ Q
  rw [hQ, coe_pointEquivDegreeOnePlace_some] at he
  have := (Valuation.isEquiv_iff_val_lt_one.mp he).mpr hz
  rwa [Valuation.comap_apply, RingHom.coe_coe] at this

/-- If for every affine point of `W₂` some `z - c`, `c : F`, has valuation `< 1` at its place, then
pulling `z` back by `φ` and translating by `P` agrees with translating `z` by `φ(P)` and pulling
back by `φ`. -/
theorem translation_fieldPullback_of_forall_exists_ex2 {P : W₁.Point} {z : W₂.FunctionField}
    (hz : ∀ (x' y' : F) (h' : W₂.Nonsingular x' y'), ∃ c : F,
      (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h'.1)).valuation
        (z - algebraMap F W₂.FunctionField c) < 1) :
    translation W₁ (Point.equivBaseChangeSelf W₁ P) (φ.fieldPullback z) =
      φ.fieldPullback (translation W₂ (Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P)) z) := by
  set σ := translation W₁ (Point.equivBaseChangeSelf W₁ P) with hσ
  set ρ := translation W₂ (Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P)) with hρ
  set g := σ (φ.fieldPullback z) - φ.fieldPullback (ρ z) with hg
  have hzero : ∀ Q : W₁.Point, (Hom.ofIsogeny φ).pointMap Q ≠ 0 → (Hom.ofIsogeny φ).pointMap (Q + P) ≠ 0 →
      (pointEquivDegreeOnePlace W₁ Q).1.valuation g < 1 := by
    intro Q hQ hQP
    obtain ⟨x', y', h', hQP'⟩ : ∃ x' y' h', (Hom.ofIsogeny φ).pointMap (Q + P) = .some x' y' h' := by
      cases h : (Hom.ofIsogeny φ).pointMap (Q + P) with
      | zero => exact (hQP h).elim
      | some x' y' h' => exact ⟨x', y', h', rfl⟩
    obtain ⟨x'', y'', h'', hQ'⟩ : ∃ x' y' h', (Hom.ofIsogeny φ).pointMap Q = .some x' y' h' := by
      cases h : (Hom.ofIsogeny φ).pointMap Q with
      | zero => exact (hQ h).elim
      | some x' y' h' => exact ⟨x', y', h', rfl⟩
    obtain ⟨c, hc⟩ := hz x' y' h'
    have hσval : (pointEquivDegreeOnePlace W₁ Q).1.valuation
        (σ (φ.fieldPullback z) - algebraMap F W₁.FunctionField c) < 1 := by
      have hsmul : σ • (pointEquivDegreeOnePlace W₁ (Q + P)).1 =
          (pointEquivDegreeOnePlace W₁ Q).1 := by
        rw [hσ, translation_smul_pointEquivDegreeOnePlace, add_sub_cancel_right]
      have hval := valuation_fieldPullback_lt_one_ex2 φ hQP' hc
      rw [map_sub, AlgHom.commutes] at hval
      rw [← σ.commutes c, ← map_sub, ← hsmul, Place.valuation_smul_apply]
      exact hval
    have hρval : (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h''.1)).valuation
        (ρ z - algebraMap F W₂.FunctionField c) < 1 := by
      have hsmul : ρ • (pointEquivDegreeOnePlace W₂ ((Hom.ofIsogeny φ).pointMap (Q + P))).1 =
          (pointEquivDegreeOnePlace W₂ ((Hom.ofIsogeny φ).pointMap Q)).1 := by
        rw [hρ, translation_smul_pointEquivDegreeOnePlace, Hom.pointMap_add, add_sub_cancel_right]
      rw [hQP', hQ', coe_pointEquivDegreeOnePlace_some, coe_pointEquivDegreeOnePlace_some]
        at hsmul
      rw [← ρ.commutes c, ← map_sub, ← hsmul, Place.valuation_smul_apply]
      exact hc
    have hval := valuation_fieldPullback_lt_one_ex2 φ hQ' hρval
    rw [map_sub, AlgHom.commutes] at hval
    rw [hg, ← sub_sub_sub_cancel_right _ _ (algebraMap F W₁.FunctionField c)]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hσval hval)
  by_contra hne
  have hg0 : g ≠ 0 := sub_ne_zero.mpr hne
  have hfib : {Q : W₁.Point | (Hom.ofIsogeny φ).pointMap Q = 0 ∨ (Hom.ofIsogeny φ).pointMap (Q + P) = 0}.Finite :=
    (Hom.finite_setOf_pointMap_eq (Hom.ofIsogeny_ne_zero φ) 0).union
      ((Hom.finite_setOf_pointMap_eq (Hom.ofIsogeny_ne_zero φ) 0).preimage (add_left_injective P).injOn)
  have hf : Function.Injective fun Q : W₁.Point ↦ (pointEquivDegreeOnePlace W₁ Q).1 :=
    Subtype.val_injective.comp (pointEquivDegreeOnePlace W₁).injective
  refine ((Set.infinite_image_iff hf.injOn).mpr hfib.infinite_compl).mono ?_
    (Place.finite_setOf_ord_pos W₁.isFunctionField g)
  rintro _ ⟨Q, hQ, rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hQ
  exact (Place.valuation_lt_one_iff_ord_pos _ hg0).mp (hzero Q hQ.1 hQ.2)

/-- **Translation commutes with an isogeny**: `τ_P^* ∘ φ^* = φ^* ∘ τ_{φ(P)}^*` on the function
field of `W₂`, over a separably closed field, for every isogeny `φ`, separable or not. This is the
function-field form of `φ(Q + P) = φ(Q) + φ(P)`. -/
theorem translation_fieldPullback_ex2 (P : W₁.Point) (z : W₂.FunctionField) :
    translation W₁ (Point.equivBaseChangeSelf W₁ P) (φ.fieldPullback z) =
      φ.fieldPullback (translation W₂ (Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P)) z) := by
  set σ := translation W₁ (Point.equivBaseChangeSelf W₁ P)
  set ρ := translation W₂ (Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P))
  have hcoord : (σ.toAlgHom.comp φ.fieldPullback).comp
      (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField) =
      (φ.fieldPullback.comp ρ.toAlgHom).comp
        (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField) := by
    refine CoordinateRing.algHom_ext ?_ ?_
    · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        ← AdjoinRoot.mk_C, ← genericX_def]
      exact translation_fieldPullback_of_forall_exists_ex2 φ fun x' _ h' ↦
        ⟨x', valuation_pointPlace_genericX_sub_lt_one W₂ h'.1⟩
    · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        ← AdjoinRoot.mk_X, ← genericY_def]
      exact translation_fieldPullback_of_forall_exists_ex2 φ fun _ y' h' ↦
        ⟨y', valuation_pointPlace_genericY_sub_lt_one W₂ h'.1⟩
  have hext := IsFractionRing.ringHom_ext (A := W₂.CoordinateRing) (K := W₂.FunctionField)
    (f1 := (σ.toAlgHom.comp φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField))
    (f2 := (φ.fieldPullback.comp ρ.toAlgHom : W₂.FunctionField →+* W₁.FunctionField))
    fun x ↦ AlgHom.congr_fun hcoord x
  exact RingHom.congr_fun hext z

/-- A point `P` with `φ(P) = 0` lies in `φ.ker`, for every isogeny `φ`, separable or not. -/
theorem mem_ker_of_pointMap_eq_zero_ex2 {P : W₁.Point} (hP : (Hom.ofIsogeny φ).pointMap P = 0) :
    Point.equivBaseChangeSelf W₁ P ∈ φ.ker := by
  refine mem_ker_iff.mpr fun _ hz ↦ ?_
  obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.mp hz
  rw [translation_fieldPullback_ex2, hP, map_zero, translation_zero, AlgEquiv.one_apply]

end TauCeti.Isogeny
