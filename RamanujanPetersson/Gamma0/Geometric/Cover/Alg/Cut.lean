module

public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.Coprime

/-!
# Cutting a finite étale algebra by idempotents

Let `φ ∈ R[X]` be monic and separable (`φ` and `φ'` have no common root in any field receiving
`R`), so that `R[X]/φ` is finite étale, and let `φ = g i * h i` for `i ∈ S`. Then `g i` and `h i`
are comaximal, say `u i g i + v i h i = 1`, the element `∏_{i ∈ S} u i g i` of `R[X]/φ` is
idempotent, and the localization at it is a finite étale `R`-algebra whose points in a field `L`
are the roots of `φ` in `L` at which no `g i` vanishes.

## Main results

* `exists_cutAlgebra`: the finite étale algebra described above.
-/

@[expose] public noncomputable section

open Polynomial

namespace RamanujanPeterssonGeneral

/-- Let `φ ∈ R[X]` be monic, with no common root with `φ'` in any field receiving `R`, and let
`φ = g i * h i` for all `i`. Then for every finite set `S` there is a finite étale `R`-algebra `A`
whose `R`-algebra maps to any field `L` over `R` correspond to the roots `x` of `φ` in `L` with
`g i (x) ≠ 0` for all `i ∈ S`. -/
theorem exists_cutAlgebra {R : Type} [CommRing R] (φ : R[X]) (hφ : φ.Monic)
    (hsep : ∀ (L : Type) [Field L] (ν : R →+* L) (x : L),
      eval₂ ν x φ = 0 → eval₂ ν x (derivative φ) = 0 → False)
    {ι : Type} (S : Finset ι) (g h : ι → R[X]) (hgh : ∀ i, φ = g i * h i) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A), Module.Finite R A ∧ Algebra.Etale R A ∧
      ∀ (L : Type) [Field L] [Algebra R L],
        Nonempty ((A →ₐ[R] L) ≃ {x : L // aeval x φ = 0 ∧ ∀ i ∈ S, aeval x (g i) ≠ 0}) := by
  classical
  obtain ⟨p₁, p₂, hp⟩ : IsCoprime (derivative φ) φ := isCoprime_of_forall_field _ _
    fun L _ ν x h1 h2 => hsep L ν x h2 h1
  let P : StandardEtalePair R := ⟨φ, hφ, 1, p₁, p₂, 0, by rw [pow_zero]; linear_combination hp⟩
  have cop : ∀ i, IsCoprime (g i) (h i) := fun i => isCoprime_of_forall_field _ _ fun L _ ν x h1 h2 =>
    hsep L ν x (by rw [hgh i, eval₂_mul, h1, zero_mul])
      (by rw [hgh i, derivative_mul]; simp [eval₂_add, eval₂_mul, h1, h2])
  choose u v huv using cop
  let e : P.Ring := ∏ i ∈ S, aeval P.X (u i * g i)
  have hφX : aeval P.X φ = 0 := P.hasMap_X.1
  have he1 : ∀ i, IsIdempotentElem (aeval P.X (u i * g i) : P.Ring) := fun i => by
    unfold IsIdempotentElem
    rw [← map_mul]
    have : (u i * g i) * (u i * g i) = u i * g i - u i * v i * φ := by
      rw [hgh i]; linear_combination (u i * g i) * huv i
    rw [this, map_sub]; simp [map_mul, hφX]
  have he : IsIdempotentElem e := by
    unfold IsIdempotentElem e
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => he1 i
  have hval : ∀ (L : Type) [Field L] [Algebra R L] (x : L), aeval x φ = 0 → ∀ i,
      aeval x (u i * g i) = if aeval x (g i) = 0 then 0 else 1 := by
    intro L _ _ x hx i
    have h0 : aeval x (g i) * aeval x (h i) = 0 := by rw [← map_mul, ← hgh i, hx]
    have h1 : aeval x (u i) * aeval x (g i) + aeval x (v i) * aeval x (h i) = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, huv i, map_one]
    split_ifs with hg
    · rw [map_mul, hg, mul_zero]
    · have : aeval x (h i) = 0 := (mul_eq_zero.mp h0).resolve_left hg
      rw [this, mul_zero, add_zero] at h1
      rwa [map_mul]
  have hunit : ∀ (L : Type) [Field L] [Algebra R L] (x : L), aeval x φ = 0 →
      (IsUnit (aeval x (∏ i ∈ S, (u i * g i))) ↔ ∀ i ∈ S, aeval x (g i) ≠ 0) := by
    intro L _ _ x hx
    rw [isUnit_iff_ne_zero, map_prod, Finset.prod_ne_zero_iff]
    refine forall₂_congr fun i _ => ?_
    rw [hval L x hx i]; split_ifs <;> simp_all
  have hee : e = aeval P.X (∏ i ∈ S, (u i * g i)) := by simp [e, map_prod]
  refine ⟨Localization.Away e, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · have hfin : Module.Finite R P.Ring := by
      have : Module.Finite R (AdjoinRoot φ) := (AdjoinRoot.powerBasis' hφ).finite
      have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
        have : P.g = 1 := rfl
        rw [this, map_one]; exact isUnit_one
      have hs : Function.Surjective (algebraMap (AdjoinRoot φ) (Localization.Away (AdjoinRoot.mk P.f P.g))) :=
        (IsLocalization.atUnits (AdjoinRoot φ) (Submonoid.powers (AdjoinRoot.mk P.f P.g))
          (S := Localization.Away (AdjoinRoot.mk P.f P.g)) (by
            rintro _ ⟨n, rfl⟩; exact (hu.pow n))).surjective
      have : Module.Finite R (Localization.Away (AdjoinRoot.mk P.f P.g)) :=
        Module.Finite.of_surjective (IsScalarTower.toAlgHom R (AdjoinRoot φ) _).toLinearMap hs
      exact Module.Finite.equiv P.equivAwayAdjoinRoot.symm.toLinearEquiv
    have hsurj := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem
      (S := Localization.Away e) e he
    exact Module.Finite.of_surjective (IsScalarTower.toAlgHom R P.Ring (Localization.Away e)).toLinearMap hsurj
  · have : Algebra.IsStandardEtale R (Localization.Away e) :=
      Algebra.IsStandardEtale.of_isLocalizationAway (R := R) (S := P.Ring) e
    infer_instance
  · intro L _ _
    let T := Localization.Away e
    have hmap : ∀ (χ : P.Ring →ₐ[R] L), χ e = aeval (χ P.X) (∏ i ∈ S, (u i * g i)) := fun χ => by
      rw [hee, Polynomial.aeval_algHom_apply]
    have hmapφ : ∀ (χ : P.Ring →ₐ[R] L), aeval (χ P.X) φ = 0 := fun χ => by
      rw [Polynomial.aeval_algHom_apply, hφX, map_zero]
    have hfwd : ∀ ψ : T →ₐ[R] L, aeval (ψ (algebraMap P.Ring T P.X)) φ = 0 ∧
        ∀ i ∈ S, aeval (ψ (algebraMap P.Ring T P.X)) (g i) ≠ 0 := fun ψ => by
      let χ : P.Ring →ₐ[R] L := ψ.comp (IsScalarTower.toAlgHom R P.Ring T)
      have h1 : aeval (χ P.X) φ = 0 := hmapφ χ
      refine ⟨h1, (hunit L _ h1).mp ?_⟩
      rw [← hmap χ]
      have : IsUnit (algebraMap P.Ring T e) := IsLocalization.Away.algebraMap_isUnit e
      exact this.map ψ
    have hHas : ∀ y : {x : L // aeval x φ = 0 ∧ ∀ i ∈ S, aeval x (g i) ≠ 0},
        P.HasMap y.1 := fun y => ⟨y.2.1, by simpa [P] using isUnit_one⟩
    have hbwd : ∀ y : {x : L // aeval x φ = 0 ∧ ∀ i ∈ S, aeval x (g i) ≠ 0},
        IsUnit (P.lift y.1 (hHas y) e) := fun y => by
      rw [hmap, P.lift_X]
      exact (hunit L _ y.2.1).mpr y.2.2
    refine ⟨{ toFun := fun ψ => ⟨ψ (algebraMap P.Ring T P.X), hfwd ψ⟩
              invFun := fun y => IsLocalization.Away.liftAlgHom (S := T) (x := e)
                (f := P.lift y.1 (hHas y)) (hbwd y)
              left_inv := fun ψ => ?_
              right_inv := fun y => ?_ }⟩
    · have key : P.lift (ψ (algebraMap P.Ring T P.X)) (hHas ⟨_, hfwd ψ⟩) =
          ψ.comp (IsScalarTower.toAlgHom R P.Ring T) := P.hom_ext (by simp)
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers e)
      apply RingHom.ext
      intro a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom,
        IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      exact congrArg (fun f : P.Ring →ₐ[R] L => f a) key
    · apply Subtype.ext
      show IsLocalization.Away.lift e (hbwd y) (algebraMap P.Ring T P.X) = y.1
      rw [IsLocalization.Away.lift_eq]
      exact P.lift_X y.1 (hHas y)
