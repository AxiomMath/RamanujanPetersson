module

public import RamanujanPetersson.Geometric.Setup

/-!
# The punctured line `U_g = Spec F_p[T][1/g]`

For a nonzero `g ∈ F_p[T]`: the ring `baseRing g = F_p[T][1/g]`, the curve
`base g = Spec (baseRing g)`, its structure morphism, big étale site, geometric base point, the
points `t ∈ F_{p^n}` with `g(t) ≠ 0` (`BPoint g n`), and the Frobenius element
`baseFrob t ∈ π₁(U_g)`. The curve `U_g` is smooth of relative dimension `1`, separated and
geometrically connected over `F_p`.

## Main definitions

* `baseRing`, `base`, `baseHom`: the ring `F_p[T][1/g]`, the curve `U_g` and its structure morphism
  to `Spec F_p`.
* `basePoint`: a geometric base point of `U_g`.
* `BPoint`: the points `t ∈ F_{p^n}` with `g(t) ≠ 0`.
* `baseClosed`: the closed point of `U_g` below such a `t`.
* `baseFrob`: the Frobenius element of `π₁(U_g)` at such a `t`.

## Main results

* `connectedSpace_base_pullback`: `U_g` is geometrically connected.
* `basePt_mem_closedPoints`: the point of `U_g` below `t ∈ BPoint g n` is closed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology TensorProduct

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime]

/-- `F_p[T][1/g]`. -/
abbrev baseRing (g : (ZMod p)[X]) : Type := Localization.Away g

/-- `U_g = Spec F_p[T][1/g]`. -/
abbrev base (g : (ZMod p)[X]) : Scheme := Spec (.of (baseRing g))

/-- The structure morphism `U_g ⟶ Spec F_p`. -/
abbrev baseHom (g : (ZMod p)[X]) : base g ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (baseRing g)))

/-- The big étale site containing `U_g`. -/
abbrev baseSite (g : (ZMod p)[X]) : BigEtaleSite.{0} := BigEtaleSite.containing (base g)

/-- `U_g` as an object of `baseSite g`. -/
abbrev baseObj (g : (ZMod p)[X]) : (baseSite g).Scheme := ⟨base g, BigEtaleSite.contains_containing _⟩

section Instances

variable (g : (ZMod p)[X]) [hg : Fact (g ≠ 0)]

/-- `F_p[T][1/g]` is a domain. -/
instance isDomain_baseRing : IsDomain (baseRing g) :=
  Stacks.GenericFiniteEtale.isDomain_away (ZMod p) hg.out

/-- `U_g` is connected. -/
instance connectedSpace_base : ConnectedSpace (base g) := inferInstance

/-- `U_g` is Noetherian. -/
instance isNoetherian_base : IsNoetherian (base g) := inferInstance

/-- `U_g → Spec F_p` is smooth of relative dimension `1`. -/
instance smoothOfRelativeDimension_baseHom : SmoothOfRelativeDimension 1 (baseHom g) :=
  Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_away (ZMod p) g

/-- `U_g → Spec F_p` is smooth. -/
instance smooth_baseHom : Smooth (baseHom g) := SmoothOfRelativeDimension.smooth 1 _

/-- `U_g → Spec F_p` is locally of finite type. -/
instance locallyOfFiniteType_baseHom : LocallyOfFiniteType (baseHom g) := inferInstance

/-- `U_g → Spec F_p` is quasi-compact. -/
instance quasiCompact_baseHom : QuasiCompact (baseHom g) := inferInstance

/-- `U_g → Spec F_p` is separated. -/
instance isSeparated_baseHom : IsSeparated (baseHom g) := inferInstance

/-- For a field `K` over `F_p`, `K ⊗_{F_p} F_p[T]` is a domain. -/
instance isDomain_tensor_poly (K : Type) [Field K] [Algebra (ZMod p) K] :
    IsDomain (K ⊗[ZMod p] (ZMod p)[X]) :=
  (polyEquivTensor (ZMod p) K).toRingEquiv.symm.toMulEquiv.isDomain

/-- For a field `K` over `F_p`, `K ⊗_{F_p} F_p[T][1/g]` is a domain. -/
theorem isDomain_tensor_baseRing (K : Type) [Field K] [Algebra (ZMod p) K] :
    IsDomain (K ⊗[ZMod p] baseRing g) := by
  set M : Submonoid (ZMod p)[X] := Submonoid.powers g with hM
  let M' : Submonoid (K ⊗[ZMod p] (ZMod p)[X]) :=
    M.map (Algebra.TensorProduct.includeRight (R := ZMod p) (A := K))
  letI : Algebra (K ⊗[ZMod p] (ZMod p)[X]) (K ⊗[ZMod p] baseRing g) :=
    (Algebra.TensorProduct.map (AlgHom.id (ZMod p) K)
      (IsScalarTower.toAlgHom (ZMod p) (ZMod p)[X] (baseRing g))).toAlgebra
  haveI : IsScalarTower K (K ⊗[ZMod p] (ZMod p)[X]) (K ⊗[ZMod p] baseRing g) :=
    .of_algebraMap_eq <| by intro; simp [RingHom.algebraMap_toAlgebra]
  haveI : IsLocalization M' (K ⊗[ZMod p] baseRing g) :=
    IsLocalization.tensorProduct_tensorProduct_right (ZMod p) K M (baseRing g)
      (by
        apply RingHom.ext; intro x
        simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.map_tmul])
  refine IsLocalization.isDomain_of_le_nonZeroDivisors (M := M') _ ?_
  have hd : (Algebra.TensorProduct.includeRight (R := ZMod p) (A := K) g) ≠ 0 := by
    intro h
    have := Algebra.TensorProduct.includeRight_injective (R := ZMod p) (A := K)
      (B := (ZMod p)[X]) (algebraMap (ZMod p) K).injective
    exact hg.out (this (h.trans (map_zero _).symm))
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  simpa using pow_ne_zero n hd

/-- `U_g` is geometrically connected: its base change to an algebraic closure of `F_p` is
connected. -/
theorem connectedSpace_base_pullback :
    ConnectedSpace ↥(Limits.pullback (baseHom g)
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))) := by
  haveI : IsDomain (baseRing g ⊗[ZMod p] AlgebraicClosure (ZMod p)) :=
    haveI := isDomain_tensor_baseRing g (AlgebraicClosure (ZMod p))
    (Algebra.TensorProduct.comm (ZMod p) (baseRing g) (AlgebraicClosure (ZMod p))).toRingEquiv.toMulEquiv.isDomain _
  haveI : IsDomain ↑(CommRingCat.of (baseRing g ⊗[ZMod p] AlgebraicClosure (ZMod p))) := this
  haveI : ConnectedSpace (Spec (CommRingCat.of (baseRing g ⊗[ZMod p] AlgebraicClosure (ZMod p)))) := by
    set_option synthInstance.maxHeartbeats 200000 in infer_instance
  let e := Scheme.homeoOfIso (pullbackSpecIso (ZMod p) (baseRing g) (AlgebraicClosure (ZMod p)))
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- A geometric base point of `U_g`. -/
def basePoint : GeometricPoint (base g) :=
  (base g).algClosedPoint (Classical.arbitrary _)

/-- `#F_p = p ^ 1`. -/
theorem base_card : Fintype.card (ZMod p) = p ^ 1 := by simp

end Instances

variable {g : (ZMod p)[X]}

/-- The points `t ∈ F_{p^n}` of `U_g`: `g(t) ≠ 0`. -/
abbrev BPoint (g : (ZMod p)[X]) (n : ℕ) : Type :=
  {t : GaloisField p n // g.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t ≠ 0}

/-- For `t ∈ BPoint g n`, `g(t)` is a unit of `F_{p^n}`. -/
theorem isUnit_eval_bPoint {n : ℕ} (t : BPoint g n) :
    IsUnit (g.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t.1) :=
  isUnit_iff_ne_zero.2 t.2

/-- The evaluation `F_p[T][1/g] → F_{p^n}`, `T ↦ t`. -/
def baseEval {n : ℕ} (t : BPoint g n) : baseRing g →+* GaloisField p n :=
  IsLocalization.Away.lift g
    (g := Polynomial.eval₂RingHom (algebraMap (ZMod p) (GaloisField p n)) t.1)
    (isUnit_eval_bPoint t)

/-- The point of `U_g` below `t`. -/
def basePt {n : ℕ} (t : BPoint g n) : base g :=
  ⟨RingHom.ker (baseEval t), RingHom.ker_isPrime _⟩

/-- The point of `U_g` below `t ∈ BPoint g n` is closed. -/
theorem basePt_mem_closedPoints {n : ℕ} (t : BPoint g n) : basePt t ∈ closedPoints (base g) := by
  haveI : Finite (GaloisField p n) := inferInstance
  haveI : (RingHom.ker (baseEval t)).IsPrime := RingHom.ker_isPrime _
  have hmax : (RingHom.ker (baseEval t)).IsMaximal := by
    haveI : IsDomain (baseRing g ⧸ RingHom.ker (baseEval t)) :=
      Ideal.Quotient.isDomain _
    haveI : Finite (baseRing g ⧸ RingHom.ker (baseEval t)) :=
      Finite.of_injective _ (RingHom.kerLift_injective (baseEval t))
    haveI := Fintype.ofFinite (baseRing g ⧸ RingHom.ker (baseEval t))
    exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨_, ‹_›⟩).2 hmax

/-- The closed point below `t`. -/
def baseClosed {n : ℕ} (t : BPoint g n) : closedPoints (base g) :=
  ⟨basePt t, basePt_mem_closedPoints t⟩

variable [Fact (g ≠ 0)]

/-- The Frobenius element of `π₁(U_g)` at `t ∈ U_g(F_{p^n})`: `Fr_y ^ (n / deg y)`. -/
def baseFrob {n : ℕ} (t : BPoint g n) : EtaleFundamentalGroup (base g) (basePoint g) :=
  geometricFrobeniusFamily (baseHom g) (basePoint g) (baseClosed t) ^
    (n / residueDegree (baseHom g) (basePt t))

end RamanujanPeterssonGeneral
