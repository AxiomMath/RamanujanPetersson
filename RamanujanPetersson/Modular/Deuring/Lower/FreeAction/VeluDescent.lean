module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Galois descent of the Vélu quotient

Let `K/F` be a Galois extension, `W` an elliptic curve over `F` and `Φ ⊆ W(K)` a finite subgroup
stable under `Gal(K/F)`. Vélu's coordinates `X_Φ, Y_Φ` in the function field of `W_K` are
Galois-fixed, the Vélu curve `W_K/Φ` is the base change of an elliptic curve `V₀` over `F`, and
there is a separable `F`-isogeny `ψ : W → V₀` of degree `#Φ` whose base change to `K` has kernel
`Φ`.

## Main definitions

* `veluSub`: `Φ`, transported to the points of the base change of `W⁄K` to `K`.

## Main results

* `galois_veluX`, `galois_veluY`: Vélu's coordinates are Galois-fixed.
* `exists_veluCurve_baseChange`: the Vélu curve is the base change of a curve over `F`.
* `exists_map_eq_of_fixed_generic`: an isogeny over `K` that pulls the generic coordinates back to
  Galois-fixed functions is the base change of an `F`-isogeny.
* `exists_velu_descent`: the `F`-isogeny `ψ : W → V₀`.
-/

@[expose] public noncomputable section

open TauCeti WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve

namespace RamanujanPetersson

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- The Vélu subgroup, transported to points of the trivial base change of `W⁄K`. -/
def veluSub (Φ : AddSubgroup (W⁄K).toAffine.Point) :
    AddSubgroup (((W⁄K).toAffine⁄K).toAffine.Point) :=
  Φ.map (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).toAddMonoidHom

/-- `veluSub W Φ` is finite when `Φ` is. -/
instance veluSub_finite (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ] :
    Finite (veluSub W Φ) := by
  unfold veluSub
  exact Finite.of_equiv Φ (Φ.equivMapOfInjective _
    (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).injective).toEquiv

attribute [local instance] Fintype.ofFinite in
/-- A sum over the transported subgroup of translations of a Galois-fixed function, minus constants
given by a Galois-equivariant coordinate, is Galois-fixed. -/
theorem galois_sum_translation (σ : K ≃ₐ[F] K) (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ]
    (hΦ : ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ)
    (gen : (W⁄K).toAffine.FunctionField) (hgen : functionFieldGaloisAction W σ gen = gen)
    (c : (W⁄K).toAffine.Point → K)
    (hc : ∀ P, c (Multiplicative.toAdd (W.pointGaloisAction σ) P) = σ (c P)) :
    functionFieldGaloisAction W σ
        (∑ Q : veluSub W Φ, (Affine.translation (W⁄K).toAffine Q.1 gen -
          algebraMap K (W⁄K).toAffine.FunctionField
            (c ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).symm Q.1)))) =
      ∑ Q : veluSub W Φ, (Affine.translation (W⁄K).toAffine Q.1 gen -
          algebraMap K (W⁄K).toAffine.FunctionField
            (c ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).symm Q.1))) := by
  classical
  let ε : Φ ≃ veluSub W Φ :=
    (Φ.equivMapOfInjective ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).toAddMonoidHom)
      (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).injective).toEquiv
  let σp : (W⁄K).toAffine.Point ≃+ (W⁄K).toAffine.Point :=
    Multiplicative.toAdd (W.pointGaloisAction σ)
  have hinj : Function.Injective (fun P : Φ => (⟨σp P, hΦ P P.2⟩ : Φ)) := fun P Q h =>
    Subtype.ext (σp.injective (congrArg Subtype.val h))
  let s : Φ ≃ Φ := Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  rw [← Equiv.sum_comp ε]
  have hε : ∀ P : Φ, (ε P).1 = (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine) P := fun P => rfl
  simp only [hε, AddEquiv.symm_apply_apply]
  rw [map_sum]
  simp only [map_sub, functionFieldGaloisAction_translation, hgen,
    functionFieldGaloisAction_algebraMap, ← hc]
  exact Equiv.sum_comp s (fun P : Φ =>
    Affine.translation (W⁄K).toAffine ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine) P) gen -
      algebraMap K (W⁄K).toAffine.FunctionField (c P))

attribute [local instance] Fintype.ofFinite in
/-- Vélu's `x`-coordinate is Galois-fixed when `Φ` is Galois-stable. -/
theorem galois_veluX (σ : K ≃ₐ[F] K) (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ]
    (hΦ : ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ) :
    functionFieldGaloisAction W σ (Affine.veluX (W⁄K).toAffine (veluSub W Φ)) =
      Affine.veluX (W⁄K).toAffine (veluSub W Φ) := by
  have h := galois_sum_translation W σ Φ hΦ (W⁄K).toAffine.genericX
    (functionFieldGaloisAction_genericX W σ) Affine.Point.xCoord (fun P => by
      rw [pointGaloisAction_apply, Affine.Point.xCoord_map]; rfl)
  have hx : ∀ Q : veluSub W Φ, Affine.Point.xCoord
      ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).symm Q.1) =
      Affine.Point.xCoord Q.1 := fun Q => by
    simp
  simp only [hx, Finset.sum_sub_distrib, ← map_sum] at h
  rw [Affine.veluX_def]
  exact h

attribute [local instance] Fintype.ofFinite in
/-- Vélu's `y`-coordinate is Galois-fixed when `Φ` is Galois-stable. -/
theorem galois_veluY (σ : K ≃ₐ[F] K) (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ]
    (hΦ : ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ) :
    functionFieldGaloisAction W σ (Affine.veluY (W⁄K).toAffine (veluSub W Φ)) =
      Affine.veluY (W⁄K).toAffine (veluSub W Φ) := by
  have h := galois_sum_translation W σ Φ hΦ (W⁄K).toAffine.genericY
    (functionFieldGaloisAction_genericY W σ) Affine.Point.yCoord (fun P => by
      rw [pointGaloisAction_apply, Affine.Point.yCoord_map]; rfl)
  have hx : ∀ Q : veluSub W Φ, Affine.Point.yCoord
      ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).symm Q.1) =
      Affine.Point.yCoord Q.1 := fun Q => by
    simp
  simp only [hx, Finset.sum_sub_distrib, ← map_sum] at h
  rw [Affine.veluY_def]
  exact h

attribute [local instance] Fintype.ofFinite in
/-- The Vélu curve of a Galois-stable subgroup is the base change of an `F`-curve. -/
theorem exists_veluCurve_baseChange [IsGalois F K] (Φ : AddSubgroup (W⁄K).toAffine.Point)
    [Finite Φ]
    (hΦ : ∀ σ : K ≃ₐ[F] K, ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ) :
    ∃ V₀ : WeierstrassCurve F,
      Affine.veluCurve (W⁄K).toAffine (veluSub W Φ) = V₀⁄K := by
  set V := Affine.veluCurve (W⁄K).toAffine (veluSub W Φ) with hV
  have hfix : ∀ σ : K ≃ₐ[F] K, V.map (σ : K →+* K) = V := by
    intro σ
    have h1 := (Affine.equation_baseChange_iff V _ _).mp
      (Affine.equation_veluX_veluY (W⁄K).toAffine (veluSub W Φ))
    have h2 := congrArg (functionFieldGaloisAction W σ) h1
    simp only [map_add, map_mul, map_pow, galois_veluX W σ Φ (hΦ σ),
      galois_veluY W σ Φ (hΦ σ), functionFieldGaloisAction_algebraMap] at h2
    have h3 : (((V.map (σ : K →+* K)).baseChange (W⁄K).toAffine.FunctionField).toAffine).Equation
        (Affine.veluX (W⁄K).toAffine (veluSub W Φ))
        (Affine.veluY (W⁄K).toAffine (veluSub W Φ)) := by
      rw [Affine.equation_baseChange_iff]
      simpa using h2
    exact (Affine.eq_veluCurve_of_equation (W⁄K).toAffine (veluSub W Φ) h3)
  have hmem : ∀ a : K, (∀ σ : K ≃ₐ[F] K, σ a = a) → a ∈ Set.range (algebraMap F K) := fun a ha => by
    exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) a).2 ha
  have c1 := hmem V.a₁ fun σ => by simpa using congrArg WeierstrassCurve.a₁ (hfix σ)
  have c2 := hmem V.a₂ fun σ => by simpa using congrArg WeierstrassCurve.a₂ (hfix σ)
  have c3 := hmem V.a₃ fun σ => by simpa using congrArg WeierstrassCurve.a₃ (hfix σ)
  have c4 := hmem V.a₄ fun σ => by simpa using congrArg WeierstrassCurve.a₄ (hfix σ)
  have c6 := hmem V.a₆ fun σ => by simpa using congrArg WeierstrassCurve.a₆ (hfix σ)
  obtain ⟨b1, hb1⟩ := c1
  obtain ⟨b2, hb2⟩ := c2
  obtain ⟨b3, hb3⟩ := c3
  obtain ⟨b4, hb4⟩ := c4
  obtain ⟨b6, hb6⟩ := c6
  refine ⟨⟨b1, b2, b3, b4, b6⟩, ?_⟩
  ext <;> simp [WeierstrassCurve.baseChange, *]

omit [DecidableEq K] [W.IsElliptic] in
/-- **Descent of an isogeny from its action on the generic point**: an isogeny `χ : W_K → V₀_K`
sending the generic coordinates of `V₀` to Galois-fixed functions of `W_K` descends to an
`F`-isogeny. -/
theorem exists_map_eq_of_fixed_generic [IsGalois F K] (V₀ : WeierstrassCurve F)
    (χ : Isogeny (W⁄K).toAffine (V₀⁄K).toAffine)
    (hX : ∀ σ : K ≃ₐ[F] K, functionFieldGaloisAction W σ
      (χ.fieldPullback (V₀⁄K).toAffine.genericX) = χ.fieldPullback (V₀⁄K).toAffine.genericX)
    (hY : ∀ σ : K ≃ₐ[F] K, functionFieldGaloisAction W σ
      (χ.fieldPullback (V₀⁄K).toAffine.genericY) = χ.fieldPullback (V₀⁄K).toAffine.genericY) :
    ∃ ψ : Isogeny W.toAffine V₀.toAffine, ψ.map (algebraMap F K) = χ := by
  have h := (Isogeny.existsUnique_map_eq_iff_galoisEquivariant (K := K) W V₀ χ).2 (by
    intro σ z
    have key : ((functionFieldGaloisAction W σ).toRingHom.comp
        (χ.fieldPullback : _ →+* _)) =
        ((χ.fieldPullback : _ →+* _).comp (functionFieldGaloisAction V₀ σ).toRingHom) := by
      refine Affine.FunctionField.ringHom_ext (fun a => ?_) ?_ ?_
      · simp [AlgHom.commutes]
      · simp [hX σ]
      · simp [hY σ]
    exact RingHom.congr_fun key z)
  obtain ⟨ψ, hψ, -⟩ := h
  exact ⟨ψ, hψ⟩

attribute [local instance] Fintype.ofFinite in
/-- **Galois descent of the Vélu quotient.** For a finite subgroup `Φ ⊆ W(K)` stable under
`Gal(K/F)` there are an elliptic curve `V₀` over `F` and an `F`-isogeny `ψ : W → V₀` with
`ψ.degree = #Φ` and `ψ.inseparableDegree = 1` whose base change to `K` has kernel `veluSub W Φ`. -/
theorem exists_velu_descent [IsGalois F K] (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ]
    (hΦ : ∀ σ : K ≃ₐ[F] K, ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ) :
    ∃ (V₀ : WeierstrassCurve F) (_ : V₀.IsElliptic) (ψ : Isogeny W.toAffine V₀.toAffine),
      ψ.degree = Nat.card Φ ∧ ψ.inseparableDegree = 1 ∧
        (ψ.map (algebraMap F K)).ker = veluSub W Φ := by
  obtain ⟨V₀, hV⟩ := exists_veluCurve_baseChange W Φ hΦ
  have hS : ∀ Vc : WeierstrassCurve K,
      Affine.veluCurve (W⁄K).toAffine (veluSub W Φ) = Vc →
      ∃ χ : Isogeny (W⁄K).toAffine Vc.toAffine,
        χ.fieldPullback Vc.toAffine.genericX = Affine.veluX (W⁄K).toAffine (veluSub W Φ) ∧
        χ.fieldPullback Vc.toAffine.genericY = Affine.veluY (W⁄K).toAffine (veluSub W Φ) ∧
        χ.ker = veluSub W Φ ∧ χ.degree = Nat.card Φ ∧ Vc.IsElliptic ∧
        Algebra.IsSeparable χ.fieldPullback.fieldRange (W⁄K).toAffine.FunctionField := by
    intro Vc h
    subst h
    refine ⟨Affine.veluIsogeny _ _, Affine.fieldPullback_veluIsogeny_genericX _ _,
      Affine.fieldPullback_veluIsogeny_genericY _ _, Affine.ker_veluIsogeny _ _, ?_,
      inferInstance, inferInstance⟩
    rw [Affine.degree_veluIsogeny]
    exact Nat.card_congr (Φ.equivMapOfInjective _
      (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).injective).toEquiv.symm
  obtain ⟨χ, hX, hY, hker, hdeg, hell, hsep⟩ := hS (V₀⁄K) hV
  obtain ⟨ψ, hψ⟩ := exists_map_eq_of_fixed_generic W V₀ χ
    (fun σ => by rw [hX]; exact galois_veluX W σ Φ (hΦ σ))
    (fun σ => by rw [hY]; exact galois_veluY W σ Φ (hΦ σ))
  have hE : V₀.IsElliptic := by
    have h1 : IsUnit (V₀⁄K).Δ := hell.isUnit
    have h2 : (V₀⁄K).Δ = algebraMap F K V₀.Δ := WeierstrassCurve.map_Δ _ _
    rw [h2] at h1
    refine ⟨isUnit_iff_ne_zero.2 fun h0 => ?_⟩
    rw [h0, map_zero] at h1
    exact not_isUnit_zero h1
  refine ⟨V₀, hE, ψ, ?_, ?_, ?_⟩
  · exact (Isogeny.degree_map ψ (algebraMap F K)).symm.trans
      ((congrArg Isogeny.degree hψ).trans hdeg)
  · rw [Isogeny.inseparableDegree_eq_one_iff_isSeparable]
    have : Algebra.IsSeparable (ψ.map (algebraMap F K)).fieldPullback.fieldRange
        (W.toAffine.map (algebraMap F K)).FunctionField := by
      rw [hψ]; exact hsep
    exact Isogeny.isSeparable_of_map ψ (algebraMap F K)
  · exact (congrArg Isogeny.ker hψ).trans hker

end RamanujanPetersson
