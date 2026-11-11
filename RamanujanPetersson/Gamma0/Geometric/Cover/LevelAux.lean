module

public import Mathlib

/-!
# Points of integral algebras and morphisms of affine schemes

## Main definitions

* `specHomEquiv`: morphisms `Spec K ⟶ Spec A` correspond to ring homomorphisms `A →+* K`.
* `specLiftEquiv`: morphisms `Spec K ⟶ Spec A` over `Spec R` correspond to ring homomorphisms
  `A →+* K` over `R`.

## Main results

* `exists_ringHom_lift_of_isIntegral`: a homomorphism `ψ` from `R` to an algebraically closed field
  extends to an integral `R`-algebra `A` when `ker (R → A) ⊆ ker ψ`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace RamanujanPeterssonGeneral

/-- If `A` is an integral `R`-algebra and `ψ : R →+* K` is a homomorphism to an algebraically
closed field whose kernel contains the kernel of `algebraMap R A`, then there is `χ : A →+* K` with
`χ.comp (algebraMap R A) = ψ`. -/
theorem exists_ringHom_lift_of_isIntegral {R A K : Type*} [CommRing R] [CommRing A] [Field K]
    [IsAlgClosed K] [Algebra R A] [Algebra.IsIntegral R A] (ψ : R →+* K)
    (h : RingHom.ker (algebraMap R A) ≤ RingHom.ker ψ) :
    ∃ χ : A →+* K, χ.comp (algebraMap R A) = ψ := by
  have hP : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ψ) (⊥ : Ideal A)
    (by rwa [Ideal.under_def, ← RingHom.ker_eq_comap_bot])
  haveI : Q.LiesOver (RingHom.ker ψ) := ⟨hQP.symm⟩
  letI : Algebra (R ⧸ RingHom.ker ψ) K :=
    (Ideal.Quotient.lift (RingHom.ker ψ) ψ (fun a ha => ha)).toAlgebra
  have hinj : Function.Injective (algebraMap (R ⧸ RingHom.ker ψ) (A ⧸ Q)) :=
    by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : Ideal.Quotient.mk Q (algebraMap R A r) = 0 := hx
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, ← Ideal.under_def, hQP] at hx'
    exact (Ideal.Quotient.eq_zero_iff_mem).2 hx'
  haveI : NoZeroSMulDivisors (R ⧸ RingHom.ker ψ) (A ⧸ Q) :=
    ⟨fun {a b} hab => by
      rw [Algebra.smul_def] at hab
      rcases mul_eq_zero.1 hab with h | h
      · exact Or.inl (hinj (by rw [h, map_zero]))
      · exact Or.inr h⟩
  haveI : Algebra.IsIntegral (R ⧸ RingHom.ker ψ) (A ⧸ Q) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver Q (RingHom.ker ψ)
  have hinjK : Function.Injective (algebraMap (R ⧸ RingHom.ker ψ) K) :=
    RingHom.kerLift_injective ψ
  haveI : NoZeroSMulDivisors (R ⧸ RingHom.ker ψ) K :=
    ⟨fun {a b} hab => by
      rw [Algebra.smul_def] at hab
      rcases mul_eq_zero.1 hab with h | h
      · exact Or.inl (hinjK (by rw [h, map_zero]))
      · exact Or.inr h⟩
  haveI : IsDomain (R ⧸ RingHom.ker ψ) := Ideal.Quotient.isDomain _
  haveI : IsDomain (A ⧸ Q) := Ideal.Quotient.isDomain _
  haveI : Module.IsTorsionFree (R ⧸ RingHom.ker ψ) (A ⧸ Q) :=
    instIsTorsionFreeOfIsDomainOfNoZeroSMulDivisors
  haveI : Module.IsTorsionFree (R ⧸ RingHom.ker ψ) K :=
    instIsTorsionFreeOfIsDomainOfNoZeroSMulDivisors
  haveI : Algebra.IsAlgebraic (R ⧸ RingHom.ker ψ) (A ⧸ Q) := inferInstance
  let g : (A ⧸ Q) →ₐ[R ⧸ RingHom.ker ψ] K := IsAlgClosed.lift
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext r
  have h1 := g.commutes (Ideal.Quotient.mk _ r)
  have h2 : algebraMap (R ⧸ RingHom.ker ψ) (A ⧸ Q) (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk Q (algebraMap R A r) := rfl
  have h3 : algebraMap (R ⧸ RingHom.ker ψ) K (Ideal.Quotient.mk _ r) = ψ r := rfl
  rw [h2, h3] at h1
  simpa using h1

/-- Morphisms `Spec K ⟶ Spec A` correspond to ring homomorphisms `A →+* K` (`Spec` is fully
faithful). -/
def specHomEquiv {A K : Type} [CommRing A] [CommRing K] :
    (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) ≃ (A →+* K) where
  toFun f := (Spec.preimage f).hom
  invFun g := Spec.map (CommRingCat.ofHom g)
  left_inv f := by simp
  right_inv g := by ext; simp

/-- For `α : R →+* A` and `ψ : R →+* K`, the morphisms `f : Spec K ⟶ Spec A` with
`f ≫ Spec.map α = Spec.map ψ` correspond to the ring homomorphisms `φ : A →+* K` with
`φ.comp α = ψ`. -/
def specLiftEquiv {R A K : Type} [CommRing R] [CommRing A] [CommRing K] (α : R →+* A)
    (ψ : R →+* K) :
    {f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A) //
        f ≫ Spec.map (CommRingCat.ofHom α) = Spec.map (CommRingCat.ofHom ψ)} ≃
      {φ : A →+* K // φ.comp α = ψ} :=
  specHomEquiv.subtypeEquiv fun f => by
    have hf : f = Spec.map (CommRingCat.ofHom (specHomEquiv f)) := by
      simp [specHomEquiv]
    constructor
    · intro h
      rw [hf, ← Spec.map_comp] at h
      have := Spec.map_injective h
      exact congrArg CommRingCat.Hom.hom this
    · intro h
      rw [hf, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext h

end RamanujanPeterssonGeneral
